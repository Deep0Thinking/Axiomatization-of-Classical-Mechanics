#!/usr/bin/env python3
"""Build the real Verso Blueprint site and save a reproducible website snapshot."""
import gzip
import hashlib
import html
import io
import json
import os
import re
from pathlib import Path
import subprocess
import shutil
import tarfile
from urllib.parse import unquote
from publication_inputs import partition_inputs

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / 'formalization/verso'
OUT = PACKAGE / '_out/site/html-multi'
TARGET = ROOT / 'website/reference'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_link_normalizer(root):
    """Pin cached declaration links to the commit containing their actual sources."""
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()
    remote = subprocess.check_output(['git', 'remote', 'get-url', 'origin'], cwd=root, text=True).strip()
    repository = re.sub(r'^git@github\.com:', 'https://github.com/', remote).removesuffix('.git').rstrip('/')
    assert re.fullmatch(r'https://github\.com/[\w.-]+/[\w.-]+', repository), 'Expected a GitHub source repository'
    pattern = re.compile(re.escape(repository) +
                         r'/blob/[0-9a-f]{40}/(formalization/[A-Za-z0-9_./-]+\.lean)(#L\d+(?:-L\d+)?)?')
    checked = {}

    def normalize(text):
        def replace(match):
            name, fragment = match[1], match[2] or ''
            path = root / name
            assert '..' not in Path(name).parts, f'Unsafe source link: {name}'
            assert name == 'formalization/AOCM.lean' or name.startswith('formalization/AOCM/'), name
            if name not in checked:
                committed = subprocess.check_output(['git', 'show', f'{revision}:{name}'], cwd=root)
                assert path.read_bytes() == committed, f'Commit source changes before exporting Blueprint: {name}'
                checked[name] = len(committed.splitlines())
            if fragment:
                bounds = [int(value) for value in re.findall(r'L(\d+)', fragment)]
                assert 1 <= bounds[0] <= bounds[-1] <= checked[name], f'Invalid source line range: {name}{fragment}'
            return f'{repository}/blob/{revision}/{name}{fragment}'
        return pattern.sub(replace, text)

    return normalize, {'sourceRepository': repository, 'sourceRevision': revision}


def optimize_graph_runtime(output):
    """Keep the native renderer; avoid synchronous layout and animation work."""
    path = output / '-verso-data/Commands/graph.mjs'
    source = path.read_text()
    options = ('{useWorker: true, tweenPaths: false, tweenShapes: false, '
               'growEnteringEdges: false, fade: false, convertEqualSidedPolygons: false}')
    for old, new in [
        ('container.graphviz().fit(true)', f'container.graphviz({options}).fit(true)'),
        ('graphContainer.graphviz()', f'graphContainer.graphviz({options})'),
    ]:
        assert source.count(old) == 1, f'Review graph runtime patch after upstream change: {old}'
        source = source.replace(old, new)
    path.write_text(source)


def configure_graph_page(page):
    if 'class="bp-graph-data"' not in page:
        return page
    # Start with the native group overview. Full and chapter variants remain
    # available, with exactly the same mathematical graph data.
    assert page.count('<option value="group">') == 1
    page = page.replace('<option value="group">', '<option value="group" selected="">')
    # d3-graphviz otherwise silently disables workers. Resolve against Verso's
    # <base> before d3 reads the attribute (it uses document.location instead).
    worker = '''<script type="javascript/worker" src="vendor/graphviz.umd.js" data-aocm-graph-worker=""></script>
<script>
(() => {
  const script = document.querySelector('script[data-aocm-graph-worker]');
  script.src = new URL(script.getAttribute('src'), document.baseURI).href;
})();
</script>
'''
    assert '</head>' in page
    return page.replace('</head>', worker + '</head>', 1)


def configure_reader_style(page):
    """Select the native Modern preset, preserving saved reader preferences."""
    if 'const styleStorageKey = "verso-blueprint-style";' not in page:
        return page
    # This pinned renderer has no default-style option. Change only its two
    # fallbacks (missing/invalid preference and unavailable browser storage).
    # The upstream CSS and all three choices remain unchanged.
    fallback = 'return "blueprint";'
    assert page.count(fallback) == 2, 'Review style defaults after upstream change'
    return page.replace(fallback, 'return "modern";')


def run(*args):
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')
    subprocess.run(args, cwd=PACKAGE, env=env, check=True)


def main():
    subprocess.run(['python3', 'scripts/generate_verso_blueprint.py', '--check'], cwd=ROOT, check=True)
    # A changed page split must not leave obsolete HTML in the published snapshot.
    shutil.rmtree(OUT, ignore_errors=True)
    run('nice', '-n', '10', 'lake', 'exe', 'vbp', 'build')
    run('lake', 'exe', 'vbp', 'check')
    source = json.loads((PACKAGE / 'source-manifest.json').read_text())
    native = json.loads((OUT / '-verso-data/blueprint-manifest.json').read_text())
    assert len(native['graphs']) == 1
    graph = native['graphs'][0]
    status = json.loads((ROOT / 'formalization/status.json').read_text())
    expected = {f'«lean:{d["name"]}»': ('theorem' if d['kind'] in ['theorem', 'lemma'] else 'definition')
                for b in status['blocks'] for d in b['declarations']}
    assert len(graph['nodes']) == len(expected) == source['declarations']
    assert {n['label']: n['kind'] for n in graph['nodes']} == expected
    assert len(graph['groups']) == len(status['sections'])
    for node in graph['nodes']:
        assert node['statementStatus'] == 'formalized'
        assert node['proofStatus'] == 'formalizedWithAncestors'
        assert not any(node['warnings'].values())
    inputs = list((PACKAGE / 'AOCMVerso').rglob('*.lean')) + list((PACKAGE / 'assets').rglob('*'))
    inputs += [PACKAGE / f for f in ['AOCMVerso.lean', 'AOCMVersoMain.lean', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'source-manifest.json']]
    inputs += [ROOT / f for f in source['sourceHashes']]
    inputs += [ROOT / f for f in ['scripts/generate_verso_blueprint.py', 'scripts/build_verso_blueprint.py', 'scripts/publication_inputs.py', 'formalization/validation/last-run.json', 'formalization/lake-manifest.json', 'formalization/lean-toolchain']]
    inputs += list((ROOT / 'formalization/AOCM').rglob('*.lean')) + [ROOT / 'formalization/AOCM.lean']
    hashes = {str(p.relative_to(ROOT)): digest(p) for p in sorted(set(inputs)) if p.is_file()}
    normalize_source_links, source_revision = source_link_normalizer(ROOT)
    # Bundle pinned, licensed runtimes for docstring previews and graph workers.
    shutil.copytree(PACKAGE / 'assets/vendor', OUT / 'vendor', dirs_exist_ok=True)
    optimize_graph_runtime(OUT)
    # Source-location metadata must be portable, including for an isolated
    # documentation package that imports the mathematical library by path.
    for path in OUT.rglob('*'):
        if path.is_file() and path.suffix in {'.html', '.json', '.js', '.mjs'}:
            text = path.read_text()
            portable = normalize_source_links(text.replace(str(ROOT) + '/', ''))
            if path.suffix == '.html':
                portable = configure_reader_style(portable)
                portable = configure_graph_page(portable)
                portable = portable.replace('https://cdn.jsdelivr.net/npm/marked@11.1.1/marked.min.js',
                                            'vendor/marked.min.js')
                # The pinned upstream renderer omits the document language.
                portable = re.sub(r'<html(?=[\s>])([^>]*)>',
                    lambda m: m[0] if re.search(r'\blang\s*=', m[1]) else '<html lang="en"' + m[1] + '>',
                    portable, count=1)
                # Native section links include the root section's fragment, but
                # this revision omits its id on the page's top heading.
                def root_anchor(match):
                    attrs, body = match.groups()
                    tag = re.search(r'href="find/\?domain=Verso.Genre.Manual.section&amp;name=([^"]+)"', body)
                    if not tag or re.search(r'\bid\s*=', attrs): return match[0]
                    identifier = html.escape(unquote(html.unescape(tag[1])), quote=True)
                    if f'id="{identifier}"' in portable: return match[0]
                    return f'<h1{attrs} id="{identifier}">{body}</h1>'
                portable = re.sub(r'<h1([^>]*)>([\s\S]*?)</h1>', root_anchor, portable)
            # Emscripten creates this generic directory in its virtual filesystem;
            # it is not a host path and the vendored bundle must remain intact.
            checked = portable.replace('/home/web_user', '') if path == OUT / 'vendor/graphviz.umd.js' else portable
            assert '/Users/' not in checked and '/home/' not in checked, f'Nonportable path: {path}'
            if text != portable: path.write_text(portable)
    files = {str(p.relative_to(OUT)): digest(p) for p in sorted(OUT.rglob('*')) if p.is_file()}
    assert 'index.html' in files and '-verso-data/blueprint-manifest.json' in files
    archive = io.BytesIO()
    with tarfile.open(fileobj=archive, mode='w', format=tarfile.PAX_FORMAT) as tar:
        for file in files:
            data = (OUT / file).read_bytes()
            info = tarfile.TarInfo(file)
            info.size = len(data)
            info.mode = 0o644
            info.mtime = 0
            tar.addfile(info, io.BytesIO(data))
    TARGET.mkdir(exist_ok=True)
    target = TARGET / 'blueprint.tar.gz'
    target.write_bytes(gzip.compress(archive.getvalue(), compresslevel=9, mtime=0))
    manifest = json.loads((PACKAGE / 'lake-manifest.json').read_text())
    generator = next(p for p in manifest['packages'] if p['name'] == 'VersoBlueprint')
    report = {
        'generator': {'name': 'Verso Blueprint', 'revision': generator['rev']},
        **source_revision,
        'toolchain': (PACKAGE / 'lean-toolchain').read_text().strip(),
        'sha256': digest(target), 'sourceHashes': hashes,
        **partition_inputs(hashes), 'files': files,
        'paperBlocks': source['blocks'], 'declarations': source['declarations'],
        'proofs': source['proofs'], 'remarks': source['remarks'],
        'readerStyle': 'modern',
        'graphEdges': len(graph['edges']), 'graphGroups': len(graph['groups']),
        'graphRuntime': {'defaultView': 'group', 'worker': 'vendor/graphviz.umd.js',
                         'animatedTransitions': False},
    }
    (TARGET / 'blueprint-manifest.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f"Saved genuine Verso Blueprint output: {len(files)} files; {report['paperBlocks']} paper blocks; {report['declarations']} declarations.")


if __name__ == '__main__': main()
