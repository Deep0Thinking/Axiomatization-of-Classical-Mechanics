#!/usr/bin/env python3
"""Generate Verso reading chapters from the unchanged manuscript and reviewed Lean map.

The manuscript owns mathematical text and numbering. Verso Blueprint owns Lean
snapshots, dependency inference, graph rendering, previews, and progress.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / 'formalization/verso'
SOURCE_FILES = ['paper/content.tex', 'paper/sections/technical-support.tex']
HEADER = 'import AOCMVerso.Support\nimport AOCMVerso.Registry\n\nopen Verso.Genre Verso.Genre.Manual Informal AOCMVerso\n\nset_option verso.blueprint.foldCodeBlocks true\nset_option verso.blueprint.foldProofBlocks true\n\n'
MATH = re.compile(r'\\\((.*?)\\\)|\\\[(.*?)\\\]', re.S)
MACROS = dict(re.findall(r'\\newcommand\{\\(\w+)\}\{(.+)\}', (ROOT / 'paper/sections/preamble.tex').read_text()))
# Unicode preserves the joined symbol without the PDF-only ActualText wrapper.
# KaTeX does not implement stmaryrd's Mapsto command.
MACROS.update({'realizes': r'\mathrel{⤇}', 'Mapsto': '⤇'})
FORMAL_ENVS = 'definition|proposition|theorem|corollary|example|remark|notation|proof'
TOKENS = re.compile(
    r'\\section\{(?P<section>[^}]+)\}|'
    r'\\subsection\{(?P<subsection>[^}]+)\}|'
    r'\\subsubsection\{(?P<subsubsection>[^}]+)\}|'
    r'\\paragraph\*?\{(?P<paragraph>[^}]+)\}'
    r'(?P<background>.*?)(?=\\(?:paragraph|section|subsection|subsubsection)\*?\{|'
    r'\\begin\{(?:statementproof|' + FORMAL_ENVS + r')\}|\Z)|'
    r'\\begin\{(?P<kind>' + FORMAL_ENVS + r')\}'
    r'(?:\[(?P<title>[^]]+)\])?(?P<body>.*?)\\end\{(?P=kind)\}',
    re.S,
)
BACKGROUND_LABEL = re.compile(r'\\label\{((?:sec|prereq|conv):[^}]+)\}')


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def plain_latex(value):
    accents = {"'": '\u0301', '`': '\u0300', '"': '\u0308', '^': '\u0302', '~': '\u0303', '=': '\u0304'}
    value = re.sub(r'''\\(['`"^~=])\{?([A-Za-z])\}?''',
                   lambda m: unicodedata.normalize('NFC', m[2] + accents[m[1]]), value)
    return value.replace('{', '').replace('}', '').replace('--', '–').replace('~', ' ')


def anchor(key):
    return 'paper-' + key.replace('.', '-')


def chapter_path(section):
    return 'chapter-' + section.lower()


def group(text, start):
    assert text[start] == '{'
    depth = 1
    for end in range(start + 1, len(text)):
        if text[end] == '{' and text[end - 1] != '\\': depth += 1
        if text[end] == '}' and text[end - 1] != '\\': depth -= 1
        if depth == 0: return text[start + 1:end], end + 1
    raise ValueError('Unclosed LaTeX group: ' + text[start:start + 80])


def bibliography():
    text = (ROOT / 'paper/sections/references.bib').read_text()
    result = {}
    for m in re.finditer(r'@\w+\{([^,]+),', text):
        body, _ = group(text, text.index('{', m.start()))
        fields = {}
        for f in re.finditer(r'\b(\w+)\s*=\s*\{', body):
            value, _ = group(body, f.end() - 1)
            fields[f[1].lower()] = value
        result[m[1]] = fields
    return result


def without_layout(source):
    return re.sub(
        r'\\(?:clearpage|begingroup|endgroup|small)\b|\\Needspace\{[^}]+\}',
        '', source,
    )


def paragraph_anchor(title, body):
    labels = BACKGROUND_LABEL.findall(body)
    if labels:
        return labels[0].replace(':', '-')
    return 'background-' + re.sub(r'[^a-z0-9]+', '-', plain_latex(title).lower()).strip('-')


def render_background(converter, title, body):
    """Use an unnumbered wrapper: background is not a formal paper block."""
    content = converter.text(without_layout(body))
    target = paragraph_anchor(title, body)
    return (f':::aocm_block "" "" "" {quote(target)}\n'
            f'*{plain_latex(title)}*\n\n{content}\n:::')


class Converter:
    def __init__(self, blocks, sections, notation_index=None):
        self.blocks = blocks
        self.labels = {label: b for b in blocks for label in b['labels']}
        self.sections = {s['key']: s for s in sections}
        self.section_labels = {}
        self.background_links = {}
        for name in SOURCE_FILES:
            source = (ROOT / name).read_text()
            for number, part in enumerate(re.split(r'\\section\{[^}]+\}', source)[1:], 1):
                key = str(number) if name == 'paper/content.tex' else chr(64 + number)
                for label in re.findall(r'\\label\{(sec:[^}]+)\}', part):
                    self.section_labels[label] = key
                anchors = set()
                for match in TOKENS.finditer(part):
                    if match['kind'] == 'notation':
                        labels = re.findall(r'\\label\{([^}]+)\}', match['body'])
                        if labels:
                            target = labels[0].replace(':', '-')
                            assert target not in anchors, 'Duplicate notation anchor: ' + target
                            anchors.add(target)
                            for label in labels:
                                self.background_links[label] = f'/{chapter_path(key)}/#{target}'
                    if title := match['paragraph']:
                        target = paragraph_anchor(title, match['background'])
                        assert target not in anchors, 'Duplicate background anchor: ' + target
                        anchors.add(target)
                        for label in BACKGROUND_LABEL.findall(match['background']):
                            self.background_links[label] = f'/{chapter_path(key)}/#{target}'
        self.refs = bibliography()
        self.citations = set()
        self.math_count = 0
        self.notation_index = notation_index

    def block_link(self, b, title=None):
        title = title or (b['id'] if b['type'] != 'Example' else 'the example')
        return f'[{title}](/{chapter_path(b["section"])}/#{anchor(b["id"])})'

    def reference(self, label, title=None):
        if label in self.labels: return self.block_link(self.labels[label], title)
        if label in self.background_links:
            return f'[{title or label}]({self.background_links[label]})'
        if label in self.section_labels:
            key = self.section_labels[label]
            return f'[{title or key}](/{chapter_path(key)}/)'
        if label == 'sec:notation':
            assert self.notation_index, 'Missing complete-manuscript notation-index location'
            return f'[{title or "symbol index"}](/../output/pdf/aocm.pdf#page={self.notation_index["page"]})'
        raise ValueError('Unresolved manuscript reference: ' + label)

    def text(self, source):
        maths = []
        def protect(m):
            expression = m[1] if m[1] is not None else m[2]
            expression = re.sub(r'\\([A-Za-z]+)', lambda n: MACROS.get(n[1], n[0]), expression)
            # KaTeX does not implement TeX's stretchable horizontal glue.
            expression = expression.replace(r'\hfill', r'\qquad')
            expression = re.sub(r'(?<!\\)%[^\n]*', '', expression).strip()
            assert '`' not in expression
            maths.append(('$`' if m[1] is not None else '\n\n$$`') + expression + '`' + ('' if m[1] is not None else '\n\n'))
            return f'ZZMATH{len(maths)-1}ZZ'
        text = MATH.sub(protect, source)
        self.math_count += len(maths)
        text = re.sub(r'(?<!\\)%[^\n]*', '', text)
        text = re.sub(r'\\label\{[^}]+\}|\\phantomsection', '', text)
        text = text.replace(r'\begin{statementproof}', '').replace(r'\end{statementproof}', '')
        text = text.replace('---', '—').replace('--', '–').replace('~', ' ').replace(r'\S', '§')
        # TeX prose quotes must not become Markdown code delimiters. Math is still protected.
        text = re.sub(r"``(.*?)''", lambda m: '“' + m[1] + '”', text, flags=re.S)
        text = re.sub(r'\\hyperref\[([^]]+)\]\{([^}]+)\}', lambda m: self.reference(m[1], m[2]), text)
        text = re.sub(r'\\ref\{([^}]+)\}', lambda m: self.reference(m[1]), text)
        def cite(m):
            keys = [key.strip() for key in m[2].split(',')]
            self.citations.update(keys)
            labels = []
            for key in keys:
                fields = self.refs[key]
                names = fields.get('author', fields.get('title', key)).split(' and ')
                names = [plain_latex(name.split(',')[0]) for name in names]
                name = ' and '.join(names) if len(names) <= 2 else names[0] + ' et al.'
                name = name + ' ' + fields.get('year', '')
                labels.append(f'[{name}](/references/#cite-{key})')
            suffix = ', ' + m[1].replace('~', ' ').replace('--', '–').replace(r'\S', '§') if m[1] else ''
            return '(' + '; '.join(labels) + suffix + ')'
        text = re.sub(r'\\cite(?:\[([^]]+)\])?\{([^}]+)\}', cite, text)
        text = re.sub(r'\\emph\{([^}]+)\}', r'_\1_', text)
        if re.search(r'\\[A-Za-z]', text):
            raise ValueError('Unhandled prose command: ' + re.search(r'.{0,35}\\[A-Za-z].{0,70}', text)[0])
        text = re.sub(r'\n[ \t]+', '\n', text)
        text = re.sub(r'\n{3,}', '\n\n', text).strip()
        for i, math in enumerate(maths): text = text.replace(f'ZZMATH{i}ZZ', math)
        return text


def generate():
    status = json.loads((ROOT / 'formalization/status.json').read_text())
    assert status['edition'] == 'aocm.pdf', 'Regenerate correspondence against the complete manuscript'
    blocks, sections = status['blocks'], status['sections']
    converter = Converter(blocks, sections, status['notationIndex'])
    by_location = {(b['source'], b['line']): b for b in blocks}
    by_decl = defaultdict(list)
    for b in blocks:
        for d in b['declarations']: by_decl[d['name']].append(b)
    outputs = {}
    registry = [
        'import AOCMVerso.Support', 'import AOCM', '',
        '/-! Generated declaration associations; no copied proofs or axioms. -/', '',
    ]
    registry.append('private def mappedDeclarations : Array String := #[\n' + ',\n'.join('  ' + quote(name) for name in sorted(by_decl)) + '\n]')
    registry.append('''
/-- Seed dependency lookup without exporting duplicate placeholder nodes.
Each actual node is owned and exported only by its declaration chapter. -/
elab "#aocm_dependency_labels" : command =>
  Lean.Elab.Command.liftCoreM do
    for name in mappedDeclarations do
      unless (← Lean.getEnv).contains name.toName do
        throwError "Missing mapped declaration: {name}"
    Informal.Environment.modify fun state =>
      let labels := mappedDeclarations.foldl (init := state.leanNameLabels) fun labels name =>
        labels.insert name.toName #[Informal.LabelNameParsing.parse ("lean:" ++ name)]
      { state with leanNameLabels := labels }
''')
    outputs['AOCMVerso/Registry.lean'] = '\n'.join(registry).rstrip() + '\n'
    chapters = []
    observed = []
    proof_count = remark_count = notation_count = 0
    for source_file in SOURCE_FILES:
        source = (ROOT / source_file).read_text()
        current = None
        section_index = 0
        for m in TOKENS.finditer(source):
            section_title, subsection = m['section'], m['subsection']
            kind, title, body = m['kind'], m['title'], m['body']
            if section_title:
                if current: outputs[f'AOCMVerso/Chapters/Chapter{key}.lean'] = '\n\n'.join(current) + '\n'
                section_index += 1
                key = str(section_index) if source_file == 'paper/content.tex' else chr(64 + section_index)
                chapters.append(key)
                current = [HEADER + f'#doc (Manual) {quote(key + ". " + plain_latex(section_title))} =>\n%%%\ntag := {quote(chapter_path(key))}\nfile := {quote(chapter_path(key))}\nhtmlSplit := .never\nnumber := false\n%%%']
            elif subsection:
                current.append(f'# {plain_latex(subsection)}\n%%%\nnumber := false\nhtmlSplit := .never\n%%%')
            elif m['subsubsection']:
                current.append(f'## {plain_latex(m["subsubsection"])}\n%%%\nnumber := false\nhtmlSplit := .never\n%%%')
            elif m['paragraph']:
                current.append(render_background(converter, m['paragraph'], m['background']))
            elif kind == 'proof':
                proof_count += 1
                current.append(':::aocm_proof\n' + converter.text(body) + '\n:::')
            elif kind == 'notation':
                notation_count += 1
                labels = re.findall(r'\\label\{([^}]+)\}', body)
                target = labels[0].replace(':', '-') if labels else ''
                current.append(f':::aocm_block "Notation" "" {quote(plain_latex(title or ""))} {quote(target)}\n' + converter.text(body) + '\n:::')
            elif kind == 'remark':
                remark_count += 1
                current.append(':::aocm_block "Remark" "" "" ""\n' + converter.text(body) + '\n:::')
            else:
                line = source[:m.start()].count('\n') + 1
                b = by_location[(source_file, line)]
                assert b['title'] == title
                observed.append(b['id'])
                number = '' if kind == 'example' else b['id']
                content = converter.text(body)
                links = ' · '.join(f'{{bpref {quote("lean:" + d["name"])}}}[`{d["name"].removeprefix("AOCM.")}`]' for d in b['declarations'])
                current.append(f'::::aocm_block {quote(b["type"])} {quote(number)} {quote(plain_latex(title))} {quote(anchor(b["id"]))}\n{content}\n\n:::aocm_links\n[Paper, p. {b["page"]}](/../output/pdf/aocm.pdf#page={b["page"]}) · {links}\n:::\n::::')
        if current: outputs[f'AOCMVerso/Chapters/Chapter{key}.lean'] = '\n\n'.join(current) + '\n'
    assert observed == [b['id'] for b in blocks], 'Paper block order or inventory changed'
    # Native nodes are declaration-level, avoiding artificial cycles from merging
    # several Lean declarations into a single paper block.
    decl_groups = defaultdict(list)
    for name, refs in by_decl.items(): decl_groups[refs[0]['section']].append((name, refs))
    formal_modules = []
    for key in chapters:
        module = 'Formal' + key
        formal_modules.append(module)
        parts = [HEADER + '#aocm_dependency_labels\n\n' + f'#doc (Manual) {quote(key + ". " + plain_latex(converter.sections[key]["title"]))} =>\n%%%\ntag := {quote("formal-" + key.lower())}\nnumber := false\n%%%']
        parts.append(f':::group {quote("section-" + key)}\n{plain_latex(converter.sections[key]["title"])}\n:::')
        for name, refs in decl_groups[key]:
            declaration = next(d for d in refs[0]['declarations'] if d['name'] == name)
            kind = 'theorem' if declaration['kind'] in ['theorem', 'lemma'] else 'definition'
            links = ', '.join(converter.block_link(b, b['type'] + (' ' + b['id'] if b['type'] != 'Example' else '') + ' (' + plain_latex(b['title']) + ')') for b in refs)
            parts.append(f':::{kind} {quote("lean:" + name)} (lean := {quote(name)}) (autoDeps := true) (parent := {quote("section-" + key)})\n`{name}`\n\nPaper: {links}.\n:::')
        outputs[f'AOCMVerso/Declarations/{module}.lean'] = '\n\n'.join(parts) + '\n'
    refs = [HEADER + '#doc (Manual) "References" =>\n%%%\ntag := "references"\nfile := "references"\nnumber := false\n%%%']
    for key in sorted(converter.citations):
        f = converter.refs[key]
        clean = plain_latex
        title = clean(f['title'])
        url = f.get('url') or ('https://doi.org/' + f['doi'] if 'doi' in f else '')
        title = f'[{title}]({url})' if url else title
        venue = clean(f.get('journal', f.get('publisher', '')))
        text = clean(f.get('author', '')) + '. _' + title + '_. ' + (venue + ', ' if venue else '') + f.get('year', '') + '.'
        refs.append(f':::aocm_block "" "" "" {quote("cite-" + key)}\n{text}\n:::')
    outputs['AOCMVerso/References.lean'] = '\n\n'.join(refs) + '\n'
    imports = [f'import AOCMVerso.Chapters.Chapter{k}' for k in chapters] + [f'import AOCMVerso.Declarations.{m}' for m in formal_modules]
    outputs['AOCMVerso/Blueprint.lean'] = '\n'.join(imports + ['import AOCMVerso.References', 'import VersoBlueprint.Commands.Graph', 'import VersoBlueprint.Commands.Summary']) + '''

open Verso.Genre Verso.Genre.Manual Informal

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#doc (Manual) "AOCM Blueprint" =>
%%%
tag := "aocm-blueprint"
%%%

The manuscript's mathematical development, linked to its Lean formalization.

[Dependency graph](/Dependency-Graph/) · [Progress](/Blueprint-Summary/) · [Coverage](/../coverage.html)

''' + '\n'.join(f'{{include 0 AOCMVerso.Chapters.Chapter{k}}}' for k in chapters) + '''

# Lean declarations
%%%
tag := "formal-declarations"
number := false
%%%

Each graph node represents one Lean declaration. A paper block may link to
several declarations. The graph records direct references between these mapped
declarations; unlisted helper declarations are not expanded. The manuscript's
mathematical statements and the Lean types must still be compared by review.

''' + '\n'.join(f'{{include 2 AOCMVerso.Declarations.{m}}}' for m in formal_modules) + '\n\n{blueprint_graph}\n{blueprint_summary}\n\n{include 0 AOCMVerso.References}\n'
    manifest = {'blocks': len(blocks), 'declarations': len(by_decl), 'proofs': proof_count,
                'remarks': remark_count, 'notations': notation_count, 'mathExpressions': converter.math_count,
                'citations': sorted(converter.citations),
                'sourceHashes': {f: hashlib.sha256((ROOT / f).read_bytes()).hexdigest() for f in SOURCE_FILES + ['paper/sections/preamble.tex', 'paper/sections/references.bib', 'formalization/status.json', 'formalization/paper-map.json']}}
    outputs['source-manifest.json'] = json.dumps(manifest, indent=2) + '\n'
    return outputs, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    outputs, manifest = generate()
    obsolete = [PACKAGE / 'AOCMVerso' / name
                for name in ['Prerequisites.lean', 'Conventions.lean']]
    for directory, prefix in [('Chapters', 'Chapter'), ('Declarations', 'Formal')]:
        for path in sorted((PACKAGE / 'AOCMVerso' / directory).glob(prefix + '*.lean')):
            name = str(path.relative_to(PACKAGE))
            if (re.fullmatch(prefix + r'(?:[1-9][0-9]*|[A-Z]+)\.lean', path.name)
                    and name not in outputs and path.read_text().startswith(HEADER)):
                obsolete.append(path)
    for path in obsolete:
        if args.check:
            assert not path.exists(), 'Remove obsolete Verso source: ' + str(path.relative_to(PACKAGE))
        else:
            path.unlink(missing_ok=True)
    for name, text in outputs.items():
        path = PACKAGE / name
        if args.check:
            assert path.read_text() == text, 'Regenerate Verso source: ' + name
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    print(f"Verso source: {manifest['blocks']} paper blocks, {manifest['proofs']} proofs, {manifest['remarks']} remarks, {manifest['declarations']} Lean declarations.")


if __name__ == '__main__': main()
