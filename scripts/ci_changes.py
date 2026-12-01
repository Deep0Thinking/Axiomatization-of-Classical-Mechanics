#!/usr/bin/env python3
"""Select publication work without making Lean contributors regenerate artifacts."""
import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CANONICAL_REPOSITORY = 'Deep0Thinking/Axiomatization-of-Classical-Mechanics'
LEAN_UMBRELLAS = {'formalization/AOCM.lean', 'formalization/AOCMTest.lean'}
DOCUMENTATION = {
    'README.md', 'CONTRIBUTING.md', 'LICENSES.md',
    '.github/MAINTAINERS.md', '.github/pull_request_template.md',
    'formalization/README.md', 'formalization/ARCHITECTURE.md',
    'formalization/docbuild/README.md', 'formalization/verso/README.md',
    'coverage/README.md',
}


def path_requirements(name):
    """Return publication/PDF requirements; unrecognized inputs require both."""
    path = PurePosixPath(name)
    if path.is_absolute() or '..' in path.parts or '\0' in name:
        raise ValueError('Unsafe path in the changed-file inventory')
    if name in LEAN_UMBRELLAS or (name.endswith('.lean') and name.startswith(
            ('formalization/AOCM/', 'formalization/AOCMTest/'))):
        return False, False
    if name in DOCUMENTATION or (name.endswith('.md') and name.startswith(
            ('docs/', 'formalization/docs/', '.github/ISSUE_TEMPLATE/'))):
        return False, False
    if name.startswith('paper/'):
        return True, True
    if name.startswith(('coverage/', 'website/', 'formalization/')) or name == 'CITATION.cff':
        return True, False
    # Build tools, dependency policy, workflow changes and unknown files fail closed.
    return True, True


def classify(paths, event, repository=CANONICAL_REPOSITORY):
    canonical = repository == CANONICAL_REPOSITORY
    if event != 'pull_request':
        # A fork's push/manual build cannot publish canonical project artifacts.
        return {'publication': canonical, 'paper': canonical,
                'route': 'publication' if canonical else 'fork'}
    requirements = [path_requirements(name) for name in paths]
    publication = any(full for full, _ in requirements)
    paper = any(pdf for _, pdf in requirements)
    return {'publication': canonical and publication, 'paper': paper,
            'route': 'fork' if not canonical else ('publication' if publication else 'source-only')}


def changed_paths(root, base_ref):
    if not re.fullmatch(r'[0-9a-f]{40}(?:[0-9a-f]{24})?', base_ref):
        raise ValueError('A pull request requires the full base commit identifier')
    result = subprocess.check_output(
        ['git', 'diff', '--no-renames', '--name-only', '-z', f'{base_ref}...HEAD', '--'],
        cwd=root)
    return [name.decode('utf-8', errors='surrogateescape')
            for name in result.split(b'\0') if name]


def write_outputs(path, result):
    with path.open('a') as output:
        for name in ('publication', 'paper'):
            output.write(f'{name}={str(result[name]).lower()}\n')
        output.write(f'route={result["route"]}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--event', default=os.environ.get('GITHUB_EVENT_NAME', 'pull_request'))
    parser.add_argument('--base-ref', default='')
    parser.add_argument('--repository', default=os.environ.get('GITHUB_REPOSITORY', CANONICAL_REPOSITORY))
    parser.add_argument('--github-output', type=Path)
    args = parser.parse_args()
    paths = changed_paths(ROOT, args.base_ref) if args.event == 'pull_request' else []
    result = classify(paths, args.event, args.repository)
    if args.github_output:
        write_outputs(args.github_output, result)
    print(json.dumps({**result, 'changedFiles': len(paths)}, sort_keys=True))


if __name__ == '__main__':
    main()
