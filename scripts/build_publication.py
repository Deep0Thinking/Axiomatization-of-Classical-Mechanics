#!/usr/bin/env python3
"""Assemble a verified publication from committed sources, without editing Git inputs."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def require_clean_sources(root=ROOT):
    dirty = subprocess.check_output(
        ['git', 'status', '--porcelain', '--untracked-files=normal'], cwd=root, text=True)
    if dirty:
        raise ValueError('Commit authored changes before publication; generated outputs are ignored.')
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip()


def share_dependencies(root=ROOT):
    """Share only identically pinned dependency checkouts with isolated doc packages."""
    library = root / 'formalization'
    common = {p['name']: p for p in json.loads((library / 'lake-manifest.json').read_text())['packages']}
    for package in ('docbuild', 'verso'):
        target = library / package / '.lake/packages'
        target.mkdir(parents=True, exist_ok=True)
        for dependency in json.loads((library / package / 'lake-manifest.json').read_text())['packages']:
            original = common.get(dependency['name'])
            if dependency['type'] != 'git' or original is None:
                continue
            if any(original.get(k) != dependency.get(k)
                   for k in ('type', 'url', 'rev', 'subDir', 'configFile')):
                continue
            name = dependency['name']
            if name != Path(name).name or name in ('.', '..'):
                raise ValueError('Invalid dependency name')
            source = library / '.lake/packages' / name
            revision = subprocess.check_output(
                ['git', '-C', str(source), 'rev-parse', 'HEAD'], text=True).strip()
            if revision != dependency['rev']:
                raise ValueError('Installed dependency differs from pinned source: ' + name)
            link = target / name
            if link.is_symlink():
                if link.resolve() != source.resolve():
                    raise ValueError('Unexpected dependency link: ' + str(link))
            elif not link.exists():
                link.symlink_to(os.path.relpath(source, target), target_is_directory=True)


def build_steps(reuse_replay=False):
    replay = ['--check-record'] if reuse_replay else ['--trusted-local', '--batch-size', '1000']
    return [
        ['scripts/check_public_release.py', '--source-only'],
        ['scripts/check_formalization.py', '--timeout', '3600'],
        ['scripts/check_comparator.py', *replay],
        ['scripts/build_paper.py'],
        ['scripts/build_formalization_status.py'],
        ['scripts/build_coverage.py'],
        ['scripts/build_reference_inventory.py'],
        ['scripts/generate_verso_blueprint.py'],
    ]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trusted-local', action='store_true',
                        help='run reviewed code without additional process isolation')
    parser.add_argument('--reuse-replay', action='store_true',
                        help='require a matching existing local replay instead of rerunning it')
    args = parser.parse_args(argv)
    if not args.trusted_local:
        parser.error('--trusted-local is required for this reviewed-source build')
    revision = require_clean_sources()
    env = dict(os.environ)
    env.setdefault('LEAN_NUM_THREADS', '2')

    def run(command, cwd=ROOT):
        subprocess.run(command, cwd=cwd, env=env, check=True)

    for step in build_steps(args.reuse_replay):
        run([sys.executable, *step])
    share_dependencies()
    for package, export in [('docbuild', 'api'), ('verso', 'blueprint')]:
        run(['lake', 'exe', 'cache', 'get'], ROOT / 'formalization' / package)
        run(['npm', 'run', 'export:' + export, '--prefix', 'website'])
    run(['npm', 'run', 'build', '--prefix', 'website'])
    run([sys.executable, 'scripts/check_public_release.py'])
    if require_clean_sources() != revision:
        raise ValueError('Source revision changed during publication')
    print('Verified publication assembled in website/dist/ from ' + revision)


if __name__ == '__main__':
    main()
