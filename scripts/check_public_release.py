#!/usr/bin/env python3
"""Check the public source boundary and documentation archives without publishing."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

import yaml
from publication_inputs import is_generated_input, is_generated_location, validate_partition
from build_coverage import validate_sources
from build_reference_inventory import validate_sources as validate_reference_sources

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_PARTS = {'.env', '.DS_Store', '.lake', 'node_modules', 'research',
                   'archive', 'old', 'history', '.venv', 'tmp', 'journal'}
PUBLIC_ROOT_FILES = {
    '.gitattributes', '.gitignore', 'CITATION.cff', 'CONTRIBUTING.md',
    'LICENSE', 'LICENSE-PAPER', 'LICENSES.md',
    'README.md', 'requirements.txt',
}
PUBLIC_DIRECTORIES = {'.github', 'coverage', 'formalization',
                      'output', 'paper', 'scripts', 'website'}
# The removed docs/ directory remains readable at its reviewed historical paths.
# Historical bytes still receive the same privacy and content checks.
HISTORICAL_GUIDES = {
    'docs/BUILDING.md', 'docs/writing-style.md',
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


def check_source_path(name, *, allow_generated=False, historical=False):
    """Limit source roots independently of Git ignore rules."""
    check_path(name)
    if name in GENERATED_PATHS:
        raise ValueError(f'Generated documentation belongs outside Git: {name}')
    if is_generated_location(name) and not allow_generated:
        raise ValueError(f'Generated publication output belongs outside Git: {name}')
    p = Path(name)
    if p.name in {'content-preview.tex', 'introduction-preview.tex',
                  'content-preview.pdf', 'introduction-preview.pdf'}:
        raise ValueError(f'Partial manuscript in release: {name}')
    if len(p.parts) == 1:
        if name not in PUBLIC_ROOT_FILES:
            raise ValueError(f'Unreviewed root file in release: {name}')
    elif p.parts[0] not in PUBLIC_DIRECTORIES and not (historical and name in HISTORICAL_GUIDES):
        raise ValueError(f'Unreviewed source directory in release: {name}')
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
        partition = validate_partition(manifest)
        source_hashes = manifest['sourceHashes']
        for name, expected in source_hashes.items():
            check_source_path(name, allow_generated=is_generated_input(name))
            path = root / name
            if path.is_symlink() or not path.is_file():
                raise ValueError(f'Non-regular documentation input: {name}')
            content = path.read_bytes()
            if hashlib.sha256(content).hexdigest() != expected:
                raise ValueError(f'Stale documentation source: {name}')
            revisions.update(scan_content(content, name, link_pattern))
            # Generated inputs are bound to the archive by their exact hashes.
            # Only authored inputs must exist in the selected Git revision.
            if name not in partition['authoredSourceHashes']:
                continue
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


def check_verification_records(root, link_pattern):
    """Scan the reports published outside the native documentation archives."""
    reports = [
        'formalization/validation/last-run.json',
        'formalization/validation/axioms.json',
        'formalization/validation/architecture.json',
        'formalization/validation/comparator.json',
        'formalization/status.json', 'paper/validation.json',
        'website/public/verification.json', 'website/dist/verification.json',
    ]
    revisions = set()
    for name in reports:
        path = root / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f'Missing or non-regular verification output: {name}')
        revisions.update(scan_content(path.read_bytes(), name, link_pattern))
    if ((root / reports[-2]).read_bytes() != (root / reports[-1]).read_bytes()):
        raise ValueError('Published verification record differs from its generated input')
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
            # Earlier releases tracked publication products. They still receive
            # the same privacy/content checks, but cannot re-enter current Git.
            check_source_path(name, allow_generated=True, historical=True)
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
    """Require hosted read-only checks and a verified canonical-main publisher."""
    workflow = yaml.safe_load(source)
    assert isinstance(workflow, dict), 'Expected a workflow mapping'
    assert ('on' in workflow) != (True in workflow), 'Ambiguous workflow trigger key'
    events = workflow.get('on', workflow.get(True))
    assert events == {'push': {'branches': ['main']}, 'pull_request': None,
                      'workflow_dispatch': None}, 'Unexpected website workflow triggers'
    readonly = {'contents': 'read'}
    assert workflow.get('permissions') == readonly, 'Default token must be read-only'
    assert workflow.get('concurrency', {}).get('cancel-in-progress') in (
        False, "${{ github.event_name == 'pull_request' }}"), 'Do not cancel active main deployments'
    jobs = workflow.get('jobs', {})
    assert set(jobs) == {'changes', 'publication', 'website', 'deploy'}, 'Review additional website jobs before publication'
    slug = repository.removeprefix('https://github.com/')
    canonical = f"github.repository == '{slug}'"
    main_gate = (canonical + " && github.ref == 'refs/heads/main' && "
                 "(github.event_name == 'push' || github.event_name == 'workflow_dispatch')")
    for name in ('changes', 'publication', 'website'):
        job = jobs[name]
        assert job.get('runs-on') == 'ubuntu-latest', 'Source checks require hosted runners'
        assert job.get('permissions', readonly) == readonly, 'Source-check tokens must be read-only'
        assert 'secrets' not in job, 'Source checks must not receive deployment secrets'
        for step in job.get('steps', []):
            if step.get('uses', '').startswith('actions/checkout@'):
                assert step.get('with', {}).get('persist-credentials') is False, 'Do not persist checkout credentials'
    assert 'secrets.' not in source, 'Source checks must not receive repository secrets'

    changes = jobs['changes']
    assert changes.get('outputs') == {
        'publication': '${{ steps.scope.outputs.publication }}',
        'route': '${{ steps.scope.outputs.route }}',
    }, 'Expose the reviewed classification outputs'
    classify = changes.get('steps', [])[-1]
    assert classify.get('id') == 'scope'
    assert classify.get('env') == {'PR_BASE_SHA': "${{ github.event.pull_request.base.sha || '' }}"}
    assert classify.get('run') == ('python3 scripts/ci_changes.py --event "$GITHUB_EVENT_NAME" '
                                  '--base-ref "$PR_BASE_SHA" --repository "$GITHUB_REPOSITORY" '
                                  '--github-output "$GITHUB_OUTPUT"'), 'Use the reviewed source classifier'

    publication = jobs['publication']
    assert publication.get('needs') in ('changes', ['changes']), 'Publication must depend on classification'
    assert publication.get('if') == "needs.changes.outputs.publication == 'true' && " + canonical, 'Run full publication only for selected canonical inputs'
    steps = publication.get('steps', [])
    assert len(steps) >= 3, 'Missing publication checks and uploads'
    assert steps[-3].get('run', '').strip().splitlines() == [
        'set -euo pipefail',
        'python3 scripts/build_publication.py --trusted-local',
        'python3 scripts/check_public_release.py',
    ], 'Run complete publication checks immediately before uploads'
    assert 'if' not in steps[-3], 'Publication checks cannot be skipped'
    preview = steps[-2]
    assert preview.get('uses', '').startswith('actions/upload-artifact@'), 'Retain the checked publication preview'
    assert 'if' not in preview, 'Do not upload unchecked failed previews'
    assert preview.get('with') == {
        'name': 'publication-preview', 'path': 'website/dist',
        'include-hidden-files': True, 'retention-days': 14,
        'if-no-files-found': 'error',
    }, 'Upload only the verified website/dist preview'
    pages = steps[-1]
    assert pages.get('uses') == 'actions/upload-pages-artifact@v5.0.0'
    assert pages.get('if') == main_gate, 'Artifact upload must be restricted to canonical main'
    assert pages.get('with') == {'path': 'website/dist'}, 'Upload only the verified website/dist directory'
    assert sum(step.get('uses', '').startswith('actions/upload-pages-artifact@') for step in steps) == 1

    gate = jobs['website']
    assert gate.get('if') == 'always()', 'The required website gate must run after failures'
    assert gate.get('needs') == ['changes', 'publication'], 'The website gate must depend on classification and publication'
    gate_steps = gate.get('steps', [])
    assert len(gate_steps) == 1, 'Keep the required website gate explicit'
    assert gate_steps[0].get('env') == {
        'CLASSIFICATION_RESULT': '${{ needs.changes.result }}',
        'PUBLICATION_REQUIRED': '${{ needs.changes.outputs.publication }}',
        'PUBLICATION_ROUTE': '${{ needs.changes.outputs.route }}',
        'PUBLICATION_RESULT': '${{ needs.publication.result }}',
    }, 'The website gate must inspect actual dependency results'
    expected_gate = f"""set -euo pipefail
          test "$CLASSIFICATION_RESULT" = success
          case "$PUBLICATION_REQUIRED:$PUBLICATION_ROUTE" in
            true:publication)
              test "$GITHUB_REPOSITORY" = {slug}
              test "$PUBLICATION_RESULT" = success
              echo 'The complete publication artifact passed verification.'
              ;;
            false:source-only)
              test "$GITHUB_REPOSITORY" = {slug}
              test "$GITHUB_EVENT_NAME" = pull_request
              test "$PUBLICATION_RESULT" = skipped
              echo 'Source-only contribution: a publication rebuild is not required.'
              ;;
            false:fork)
              test "$GITHUB_REPOSITORY" != {slug}
              test "$PUBLICATION_RESULT" = skipped
              echo 'Fork source checks run without publishing canonical project artifacts.'
              ;;
            *) exit 1 ;;
          esac"""
    normalized = lambda text: [line.strip() for line in text.strip().splitlines()]
    assert normalized(gate_steps[0].get('run', '')) == normalized(expected_gate), 'The website gate must fail closed on missing, failed or inconsistent results'

    deploy = jobs['deploy']
    assert deploy.get('if') == main_gate, 'Deployment must be restricted to canonical main'
    assert deploy.get('needs') == ['publication', 'website'], 'Deployment must depend on the verified publication and required gate'
    assert deploy.get('runs-on') == 'ubuntu-latest', 'Deployment requires a hosted runner'
    assert deploy.get('permissions') == {'pages': 'write', 'id-token': 'write'}, 'Limit deployment token permissions'
    assert deploy.get('concurrency') == {'group': 'github-pages', 'cancel-in-progress': False}, 'Serialize Pages deployments'
    assert deploy.get('environment') == {
        'name': 'github-pages', 'url': '${{ steps.deployment.outputs.page_url }}'
    }, 'Use the protected github-pages environment'
    actions = deploy.get('steps', [])
    assert len(actions) == 1 and set(actions[0]) == {'name', 'id', 'uses'}, 'Keep code execution out of the deployment job'
    assert actions[0]['id'] == 'deployment'
    assert actions[0]['uses'] == 'actions/deploy-pages@368f82528645a54fb793d4d04e342629a3f51346', 'Review deployment action updates'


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
    if not args.source_only:
        source_links.update(check_verification_records(ROOT, link_pattern))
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
    atlas = validate_sources(ROOT)
    validate_reference_sources(ROOT)
    if not args.source_only:
        subprocess.run([sys.executable, 'scripts/build_coverage.py', '--check'], cwd=ROOT, check=True)
        subprocess.run([sys.executable, 'scripts/build_reference_inventory.py', '--check'], cwd=ROOT, check=True)
        generated = json.loads((ROOT / 'coverage/generated/topics.json').read_text())
        assert set(generated) == {'categories', 'importanceScale', 'blockTypes', 'items', 'manifest'}
        item_fields = {'id', 'category', 'title', 'aliases', 'qualification', 'importance',
                       'locations', 'leanDeclarations'}
        for item in generated['items']:
            assert set(item) <= item_fields
            for location in item['locations']:
                required = {'code', 'label', 'blockType', 'title', 'url'}
                assert required <= set(location) <= required | {'anchor', 'sourceLabel'}
                assert location['url'].startswith('output/pdf/aocm.pdf#page=')
                assert 'companion' not in location['url'] and not location['url'].startswith('research/')
    workflow = (ROOT / '.github/workflows/website.yml').read_text()
    check_deployment_workflow(workflow, repository_field[2])
    assert not (ROOT / 'paper/companion-notes.tex').exists()
    assert not (ROOT / 'output/pdf/companion-notes.pdf').exists()
    scope = 'Public source boundary' if args.source_only else 'Public source and documentation boundary'
    print(f'{scope} checked: {len(files)} files, {commits} commits, {blobs} distinct blobs, '
          f'{len(atlas["items"])} topics, {len(source_links)} reachable source revisions; canonical-main deployment policy verified.')
    if args.source_only:
        print('Generated artifacts were not checked; build the publication for the complete check.')
    print('Checks cover allowlisted paths, archive members and selected sensitive-content patterns; '
          'they are not a guarantee against every possible secret or rights issue.')


if __name__ == '__main__':
    main()
