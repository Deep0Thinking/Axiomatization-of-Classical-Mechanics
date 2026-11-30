#!/usr/bin/env python3
"""Check the public source boundary and documentation archives without publishing."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

import yaml

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_PARTS = {'.env', '.DS_Store', '.lake', 'node_modules', 'research',
                   'archive', 'old', 'history', '.venv', 'tmp', 'journal'}
PUBLIC_ROOT_FILES = {
    '.gitattributes', '.gitignore', 'CITATION.cff', 'CONTRIBUTING.md',
    'LICENSE', 'LICENSE-PAPER', 'LICENSES.md',
    'README.md', 'requirements.txt',
}
PUBLIC_DIRECTORIES = {'.github', 'coverage', 'docs', 'formalization',
                      'output', 'paper', 'scripts', 'website'}
PUBLIC_GUIDES = {
    'docs/BUILDING.md', 'docs/SCOPE.md', 'docs/writing-style.md',
}
DOCUMENTATION_ARTIFACTS = {
    'api.tar.gz': 'manifest.json',
    'blueprint.tar.gz': 'blueprint-manifest.json',
}
GENERATED_PATHS = {
    'website/reference/' + name
    for pair in DOCUMENTATION_ARTIFACTS.items() for name in pair
}
PATTERNS = {
    'host-local user path': re.compile(rb'/(?:Users|home)/[A-Za-z0-9_.-]+/'),
    'private key': re.compile(rb'-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----'),
    'credential-shaped token': re.compile(rb'(?:ghp_|github_pat_|sk-proj-)[A-Za-z0-9_]{20,}'),
}


def check_text(data, name):
    # Do not print matched values: a failing check must not leak the content.
    for reason, pattern in PATTERNS.items():
        # Emscripten's fixed virtual directory is not a host user's home.
        checked = data.replace(b'/home/web_user/', b'/virtual/')
        if pattern.search(checked):
            raise ValueError(f'{reason} requires review in {name}')


def check_path(name):
    p = Path(name)
    if p.is_absolute() or '..' in p.parts or any(part in FORBIDDEN_PARTS for part in p.parts):
        raise ValueError(f'Private or unsafe path in release: {name}')
    if ('companion' in p.name.lower() or 'journal' in p.name.lower()
            or p.name.startswith('.env') or p.suffix in {'.log', '.key', '.pem'}):
        raise ValueError(f'Non-public file in release: {name}')


def check_source_path(name):
    """Limit source roots independently of Git ignore rules."""
    check_path(name)
    if name in GENERATED_PATHS:
        raise ValueError(f'Generated documentation belongs outside Git: {name}')
    p = Path(name)
    if p.name in {'content-preview.tex', 'introduction-preview.tex',
                  'content-preview.pdf', 'introduction-preview.pdf'}:
        raise ValueError(f'Partial manuscript in release: {name}')
    if len(p.parts) == 1:
        if name not in PUBLIC_ROOT_FILES:
            raise ValueError(f'Unreviewed root file in release: {name}')
    elif p.parts[0] not in PUBLIC_DIRECTORIES:
        raise ValueError(f'Unreviewed source directory in release: {name}')
    if p.parts[0] == 'docs' and name not in PUBLIC_GUIDES:
        raise ValueError(f'Unreviewed guide in release: {name}')
    if p.parts[0] == 'output' and name != 'output/pdf/aocm.pdf':
        raise ValueError(f'Unreviewed output in release: {name}')


def archive_contents(data, name):
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as archive:
        seen = set()
        for member in archive.getmembers():
            check_path(member.name)
            if member.name in seen:
                raise ValueError(f'Duplicate archive member: {name}: {member.name}')
            seen.add(member.name)
            if not member.isfile():
                raise ValueError(f'Non-regular archive member: {name}: {member.name}')
            yield member.name, archive.extractfile(member).read()


def scan_content(data, name, link_pattern):
    """Inspect native archives and decoded PDF text as well as source bytes."""
    revisions = set()
    entries = archive_contents(data, name) if name.endswith('.tar.gz') else [(name, data)]
    for inner, content in entries:
        check_text(content, inner)
        revisions.update(s.decode() for s in link_pattern.findall(content))
        if inner.endswith('.pdf'):
            from pypdf import PdfReader
            reader = PdfReader(io.BytesIO(content))
            check_text(str(reader.metadata).encode(), inner)
            for page in reader.pages:
                check_text((page.extract_text() or '').encode(), inner)
                for annotation in page.get('/Annots', []):
                    check_text(str(annotation.get_object()).encode(), inner)
    return revisions


def check_snapshot_source_links(root, repository):
    """Published AOCM documentation must not depend on a contributor's fork."""
    pattern = re.compile(
        rb'https://github\.com/[\w.-]+/[\w.-]+/blob/[0-9a-f]{40}/'
        rb'formalization/AOCM(?:/|\.lean)')
    prefix = repository.encode() + b'/blob/'
    for filename in ('api.tar.gz', 'blueprint.tar.gz'):
        path = root / 'website/reference' / filename
        for member, content in archive_contents(path.read_bytes(), filename):
            for match in pattern.finditer(content):
                if not match[0].startswith(prefix):
                    raise ValueError(f'Noncanonical AOCM source link: {filename}: {member}')


def check_documentation(root, repository, link_pattern, *, source_only=False):
    """Validate generated artifacts explicitly; Git ignore rules cannot hide them."""
    if source_only:
        return set()
    directory = root / 'website/reference'
    expected_names = {name for pair in DOCUMENTATION_ARTIFACTS.items() for name in pair}
    if (directory.is_symlink() or not directory.is_dir()
            or {p.name for p in directory.iterdir()} != expected_names):
        raise ValueError('Missing or unexpected documentation artifacts; run both documentation exporters.')
    for name in expected_names:
        path = directory / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f'Non-regular documentation artifact: {name}')
    check_snapshot_source_links(root, repository)
    revisions = set()
    committed_hashes = {}
    for archive_name, manifest_name in DOCUMENTATION_ARTIFACTS.items():
        data = (directory / archive_name).read_bytes()
        manifest_data = (directory / manifest_name).read_bytes()
        check_text(manifest_data, manifest_name)
        manifest = json.loads(manifest_data)
        revision = manifest.get('sourceRevision', manifest.get('revision', ''))
        if not re.fullmatch(r'[0-9a-f]{40}', revision):
            raise ValueError(f'Invalid source revision: {manifest_name}')
        if manifest.get('sourceRepository', repository) != repository:
            raise ValueError(f'Noncanonical source repository: {manifest_name}')
        if hashlib.sha256(data).hexdigest() != manifest.get('sha256'):
            raise ValueError(f'Changed documentation archive: {archive_name}')
        members = {name: hashlib.sha256(content).hexdigest()
                   for name, content in archive_contents(data, archive_name)}
        if not members or members != manifest.get('files'):
            raise ValueError(f'Changed documentation members: {archive_name}')
        source_hashes = manifest.get('sourceHashes')
        if not isinstance(source_hashes, dict) or not source_hashes:
            raise ValueError(f'Missing source hashes: {manifest_name}')
        for name, expected in source_hashes.items():
            check_source_path(name)
            path = root / name
            if (path.is_symlink() or not path.is_file()
                    or hashlib.sha256(path.read_bytes()).hexdigest() != expected):
                raise ValueError(f'Stale documentation source: {name}')
            key = (revision, name)
            if key not in committed_hashes:
                content = subprocess.check_output(
                    ['git', 'show', f'{revision}:{name}'], cwd=root, stderr=subprocess.DEVNULL)
                committed_hashes[key] = hashlib.sha256(content).hexdigest()
            if committed_hashes[key] != expected:
                raise ValueError(f'Documentation revision does not contain its source: {name}')
        links = scan_content(data, archive_name, link_pattern)
        if links != {revision}:
            raise ValueError(f'Documentation links disagree with its source revision: {archive_name}')
        revisions.update(links)
    return revisions


def check_history(root, link_pattern):
    """A deletion or .gitignore entry cannot conceal an earlier committed file."""
    commits = subprocess.check_output(['git', 'rev-list', '--all'], cwd=root,
                                      text=True).splitlines()
    checked_blobs = set()
    revisions = set()
    for commit in commits:
        metadata = subprocess.check_output(['git', 'cat-file', 'commit', commit], cwd=root)
        check_text(metadata, 'commit ' + commit[:12])
        tree = subprocess.check_output(['git', 'ls-tree', '-rz', commit], cwd=root)
        for entry in filter(None, tree.split(b'\0')):
            header, path = entry.split(b'\t', 1)
            mode, kind, oid = header.decode().split()
            name = path.decode()
            check_source_path(name)
            if kind != 'blob' or mode not in {'100644', '100755'}:
                raise ValueError(f'Non-regular source in history: {name}')
            # The same blob under a different extension can require a different decoder.
            key = (oid, tuple(Path(name).suffixes[-2:]))
            if key not in checked_blobs:
                data = subprocess.check_output(['git', 'cat-file', 'blob', oid], cwd=root)
                revisions.update(scan_content(data, name, link_pattern))
                checked_blobs.add(key)
    return len(commits), len(checked_blobs), revisions



def check_deployment_workflow(source, repository):
    """Require a checked, canonical-main artifact and an isolated Pages publisher."""
    workflow = yaml.safe_load(source)
    assert isinstance(workflow, dict), 'Expected a workflow mapping'
    # PyYAML follows YAML 1.1, where an unquoted `on` is parsed as True.
    assert ('on' in workflow) != (True in workflow), 'Ambiguous workflow trigger key'
    events = workflow.get('on', workflow.get(True))
    assert events == {'push': {'branches': ['main']}, 'pull_request': None,
                      'workflow_dispatch': {'inputs': {'prebuilt': {
                          'description': 'Deploy a locally verified site without rebuilding',
                          'type': 'boolean', 'default': False,
                      }}}}, 'Unexpected website workflow triggers'
    assert workflow.get('permissions') == {'contents': 'read'}, 'Default token must be read-only'
    assert workflow.get('concurrency', {}).get('cancel-in-progress') in (
        False, "${{ github.event_name == 'pull_request' }}"), 'Do not cancel active main deployments'
    jobs = workflow.get('jobs', {})
    assert set(jobs) == {'website', 'deploy', 'prebuilt'}, 'Review additional website jobs before publication'
    gate = (f"github.repository == '{repository.removeprefix('https://github.com/')}' && "
            "github.ref == 'refs/heads/main' && "
            "(github.event_name == 'push' || github.event_name == 'workflow_dispatch')")
    build = jobs['website']
    assert build.get('if') == "github.event_name != 'workflow_dispatch' || inputs.prebuilt != true", 'Skip hosted builds for prebuilt deployment'
    assert build.get('permissions', {'contents': 'read'}) == {'contents': 'read'}, 'Build token must be read-only'
    steps = build.get('steps', [])
    uploads = [step for step in steps
               if step.get('uses', '').startswith('actions/upload-pages-artifact@')]
    assert len(uploads) == 1 and uploads[0] is steps[-1], 'Upload only after all build checks'
    upload = uploads[0]
    assert upload.get('if') == gate, 'Artifact upload must be restricted to canonical main'
    assert upload.get('with') == {'path': 'website/dist'}, 'Upload only the verified website/dist directory'
    assert steps[-2].get('run', '').strip().splitlines() == [
        'npm run build --prefix website', 'python3 scripts/check_public_release.py'
    ], 'Run the complete website and public-boundary checks immediately before upload'
    deploy = jobs['deploy']
    assert deploy.get('if') == gate + ' && inputs.prebuilt != true', 'Deployment must be restricted to canonical main; skip hosted deployment for prebuilt sites'
    assert deploy.get('needs') in ('website', ['website']), 'Deployment must depend on the verified website job'
    assert deploy.get('permissions') == {'pages': 'write', 'id-token': 'write'}, 'Limit deployment token permissions'
    assert deploy.get('concurrency') == {'group': 'github-pages', 'cancel-in-progress': False}, 'Serialize Pages deployments'
    assert deploy.get('environment') == {
        'name': 'github-pages', 'url': '${{ steps.deployment.outputs.page_url }}'
    }, 'Use the protected github-pages environment'
    actions = deploy.get('steps', [])
    assert len(actions) == 1 and set(actions[0]) == {'name', 'id', 'uses'}, 'Keep code execution out of the deployment job'
    assert actions[0]['id'] == 'deployment'
    assert actions[0]['uses'] == 'actions/deploy-pages@368f82528645a54fb793d4d04e342629a3f51346', 'Review deployment action updates'

    prebuilt = jobs['prebuilt']
    assert set(prebuilt) == {'if', 'runs-on', 'timeout-minutes', 'permissions',
                            'concurrency', 'environment', 'steps'}, 'Review prebuilt deployment settings'
    private_gate = (f"github.repository == '{repository.removeprefix('https://github.com/')}' && "
                    "github.ref == 'refs/heads/main' && github.event_name == 'workflow_dispatch' && "
                    "inputs.prebuilt == true && github.event.repository.private == true")
    assert prebuilt['if'] == private_gate, 'Prebuilt deployment requires manual dispatch on private canonical main'
    assert prebuilt['runs-on'] == 'aocm-pages', 'Use only the dedicated local Pages runner'
    assert prebuilt['timeout-minutes'] == 15, 'Limit the local Pages runner lifetime'
    assert prebuilt['permissions'] == deploy['permissions'], 'Limit prebuilt token permissions'
    assert prebuilt['concurrency'] == deploy['concurrency'], 'Serialize prebuilt Pages deployments'
    assert prebuilt['environment'] == deploy['environment'], 'Use the protected prebuilt deployment environment'
    staged = prebuilt['steps']
    assert len(staged) == 3, 'Prebuilt deployment only validates, uploads and deploys'
    assert set(staged[0]) == {'name', 'id', 'shell', 'run'}, 'Review staged-site validation'
    assert staged[0]['id'] == 'site' and staged[0]['shell'] == 'bash'
    assert staged[0]['run'].strip().splitlines() == [
        'set -euo pipefail',
        'site="$RUNNER_WORKSPACE/../aocm-pages/site"',
        'test "$(cat "$RUNNER_WORKSPACE/../aocm-pages/revision")" = "$GITHUB_SHA"',
        'test -f "$site/index.html"',
        'test -f "$site/.nojekyll"',
        'echo "path=$site" >> "$GITHUB_OUTPUT"',
    ], 'Validate the staged revision and site before upload'
    assert set(staged[1]) == {'name', 'uses', 'with'}, 'Review prebuilt upload step'
    assert staged[1]['uses'] == 'actions/upload-pages-artifact@v5.0.0', 'Review prebuilt upload action updates'
    assert staged[1]['with'] == {
        'path': '${{ steps.site.outputs.path }}',
        'include-hidden-files': True, 'retention-days': 1,
    }, 'Upload only the validated staged site with one-day retention'
    assert staged[2] == actions[0], 'Use the reviewed Pages action for prebuilt deployment'


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-only', action='store_true',
                        help='Check source files and history without generated documentation.')
    args = parser.parse_args(argv)
    citation = (ROOT / 'CITATION.cff').read_text()
    repository_field = re.search(
        r'''^repository-code: *(?P<quote>['"]?)(https://github\.com/[\w.-]+/[\w.-]+)(?P=quote)\s*$''',
        citation, re.M)
    if repository_field is None:
        raise ValueError('Missing or invalid GitHub repository-code in CITATION.cff')
    names = subprocess.check_output(['git', 'ls-files', '-z', '--cached', '--others', '--exclude-standard'],
                                    cwd=ROOT).decode().split('\0')
    repository = re.escape(repository_field[2].encode())
    link_pattern = re.compile(repository + rb'/blob/([0-9a-f]{40})/')
    source_links = check_documentation(
        ROOT, repository_field[2], link_pattern, source_only=args.source_only)
    files = sorted(set(filter(None, names)))
    for name in files:
        check_source_path(name)
        path = ROOT / name
        if path.is_symlink():
            raise ValueError(f'Symlink in public sources: {name}')
        source_links.update(scan_content(path.read_bytes(), name, link_pattern))
    commits, blobs, historical_links = check_history(ROOT, link_pattern)
    source_links.update(historical_links)
    for revision in source_links:
        subprocess.run(['git', 'merge-base', '--is-ancestor', revision, 'HEAD'], cwd=ROOT,
                       check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    atlas = json.loads((ROOT / 'coverage/topics.json').read_text())
    assert set(atlas) == {'categories', 'importanceScale', 'blockTypes', 'items', 'manifest'}
    item_fields = {'id', 'category', 'title', 'aliases', 'qualification', 'importance',
                   'locations', 'leanDeclarations'}
    for item in atlas['items']:
        assert set(item) <= item_fields
        for location in item['locations']:
            required = {'code', 'label', 'blockType', 'title', 'url'}
            assert required <= set(location) <= required | {'anchor', 'sourceLabel'}
            assert location['url'].startswith('output/pdf/aocm.pdf#page=')
            assert 'companion' not in location['url'] and not location['url'].startswith('research/')
    for name, expected in atlas['manifest'].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, f'Stale coverage: {name}'
    workflow = (ROOT / '.github/workflows/website.yml').read_text()
    check_deployment_workflow(workflow, repository_field[2])
    assert not (ROOT / 'paper/companion-notes.tex').exists()
    assert not (ROOT / 'output/pdf/companion-notes.pdf').exists()
    scope = 'Public source boundary' if args.source_only else 'Public source and documentation boundary'
    print(f'{scope} checked: {len(files)} files, {commits} commits, {blobs} distinct blobs, '
          f'{len(atlas["items"])} topics, {len(source_links)} reachable source revisions; canonical-main deployment policy verified.')
    if args.source_only:
        print('Generated documentation was not checked; the complete website check requires both exporters.')
    print('Checks cover allowlisted paths, archive members and selected sensitive-content patterns; '
          'they are not a guarantee against every possible secret or rights issue.')


if __name__ == '__main__':
    main()
