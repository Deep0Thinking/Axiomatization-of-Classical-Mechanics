#!/usr/bin/env python3
"""Check current repository entry points, relative guide links and TeX inputs."""
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit
from paper_validation import EDITIONS

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper'
PUBLIC_MARKDOWN = frozenset({
    'README.md', 'CONTRIBUTING.md', 'LICENSES.md',
    '.github/MAINTAINERS.md', '.github/pull_request_template.md',
    'coverage/README.md', 'website/README.md', 'website/index.md', 'website/paper.md',
    'formalization/docbuild/README.md', 'formalization/verso/README.md',
    'formalization/verso/assets/vendor/marked-LICENSE.md',
    'formalization/verso/assets/vendor/verso-THIRD-PARTY.md',
})


def check_block_references(tex_sources):
    """Reject numbered references to unnumbered blocks and stale block types."""
    sources = {path: re.sub(r'(?<!\\)%[^\n]*', '', text)
               for path, text in tex_sources.items()}
    kinds = {}
    for source in sources.values():
        for kind, body in re.findall(
                r'\\begin\{(definition|proposition|theorem|corollary|example|remark|notation)\}'
                r'(.*?)\\end\{\1\}', source, re.S):
            for label in re.findall(r'\\label\{([^}]+)\}', body):
                kinds[label] = kind
    checked = 0
    for path, source in sources.items():
        for match in re.finditer(r'\\(?:ref|autoref|cref|Cref|eqref)\*?\{([^}]+)\}', source):
            for label in match[1].split(','):
                label = label.strip()
                assert kinds.get(label) not in {'example', 'remark', 'notation'}, (
                    f'Numeric reference to an unnumbered block: {path} -> {label}')
        for match in re.finditer(
                r'(Definition|Proposition|Theorem|Corollary|Example|Remark|Notation)s?'
                r'[~\s]+\\ref\*?\{([^}]+)\}', source):
            kind = kinds.get(match[2])
            assert kind is not None, f'Block reference has no block target: {path} -> {match[2]}'
            assert match[1].lower() == kind, (
                f'Wrong reference type: {path} -> {match[2]} '
                f'is {kind}, not {match[1].lower()}')
            checked += 1
    return checked


def main():
    active = set()

    def visit(path):
        assert path.is_file(), f'Missing TeX input: {path}'
        assert 'archive' not in path.relative_to(PAPER).parts, f'Archived input: {path}'
        if path in active:
            return
        active.add(path)
        source = re.sub(r'(?<!\\)%[^\n]*', '', path.read_text())
        for command, name in re.findall(r'\\(input|include|bibliography)\s*\{([^}]+)\}', source):
            for item in name.split(','):
                child = PAPER / item.strip()
                if not child.suffix:
                    child = child.with_suffix('.bib' if command == 'bibliography' else '.tex')
                if command == 'bibliography':
                    assert child.is_file(), child
                    active.add(child)
                else:
                    visit(child)

    for name in EDITIONS:
        visit(PAPER / (name + '.tex'))
    assert set((PAPER / 'sections').iterdir()) <= active, 'An unused fragment is mixed into active sections/'
    references = check_block_references({p: p.read_text() for p in active if p.suffix == '.tex'})

    links = 0
    for name in sorted(PUBLIC_MARKDOWN):
        path = ROOT / name
        for target in re.findall(r'\[[^\]]*\]\(([^)\s]+)\)', path.read_text()):
            url = urlsplit(target)
            if url.scheme or not url.path:
                continue
            assert (path.parent / unquote(url.path)).exists(), f'Broken guide link: {name} -> {target}'
            links += 1
    print(f'Repository verified: {len(active)} active paper inputs, {links} local guide links, {references} typed block references.')


if __name__ == '__main__':
    main()
