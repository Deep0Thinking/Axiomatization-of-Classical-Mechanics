"""Regression tests for material hidden by later commits or Git ignore rules."""
from pathlib import Path
import hashlib
import io
import json
import os
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import unittest

import yaml

from check_public_release import (
    check_deployment_workflow, check_documentation, check_history, check_snapshot_source_links, check_source_path, check_text,
)


class DeploymentPolicyTests(unittest.TestCase):
    def setUp(self):
        path = Path(__file__).resolve().parents[1] / '.github/workflows/website.yml'
        self.source = path.read_text()
        self.workflow = yaml.safe_load(self.source)
        if True in self.workflow:
            self.workflow['on'] = self.workflow.pop(True)
        self.repository = 'https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics'

    def check(self):
        check_deployment_workflow(yaml.safe_dump(self.workflow), self.repository)

    def test_reviewed_workflow_with_unquoted_trigger_key(self):
        check_deployment_workflow(self.source, self.repository)

    def test_quoted_trigger_key(self):
        self.check()

    def test_pull_request_target_is_rejected(self):
        self.workflow['on']['pull_request_target'] = None
        with self.assertRaisesRegex(AssertionError, 'triggers'):
            self.check()

    def test_default_write_permissions_are_rejected(self):
        self.workflow['permissions']['pages'] = 'write'
        with self.assertRaisesRegex(AssertionError, 'read-only'):
            self.check()

    def test_build_write_permissions_are_rejected(self):
        self.workflow['jobs']['website']['permissions'] = {'contents': 'write'}
        with self.assertRaisesRegex(AssertionError, 'read-only'):
            self.check()

    def test_workspace_upload_is_rejected(self):
        self.workflow['jobs']['website']['steps'][-1]['with']['path'] = '.'
        with self.assertRaisesRegex(AssertionError, 'website/dist'):
            self.check()

    def test_unchecked_upload_is_rejected(self):
        self.workflow['jobs']['website']['steps'][-2]['run'] = 'echo unchecked'
        with self.assertRaisesRegex(AssertionError, 'checks immediately'):
            self.check()

    def test_unguarded_upload_is_rejected(self):
        del self.workflow['jobs']['website']['steps'][-1]['if']
        with self.assertRaisesRegex(AssertionError, 'canonical main'):
            self.check()

    def test_pull_request_deployment_is_rejected(self):
        self.workflow['jobs']['deploy']['if'] = 'always()'
        with self.assertRaisesRegex(AssertionError, 'canonical main'):
            self.check()

    def test_fork_deployment_is_rejected(self):
        gate = self.workflow['jobs']['deploy']['if']
        self.workflow['jobs']['deploy']['if'] = gate[gate.index('github.ref'):]
        with self.assertRaisesRegex(AssertionError, 'canonical main'):
            self.check()

    def test_independent_deployment_is_rejected(self):
        del self.workflow['jobs']['deploy']['needs']
        with self.assertRaisesRegex(AssertionError, 'depend on'):
            self.check()

    def test_extra_deployment_permissions_are_rejected(self):
        self.workflow['jobs']['deploy']['permissions']['contents'] = 'write'
        with self.assertRaisesRegex(AssertionError, 'permissions'):
            self.check()

    def test_deployment_code_execution_is_rejected(self):
        self.workflow['jobs']['deploy']['steps'].insert(0, {'run': 'echo extra code'})
        with self.assertRaisesRegex(AssertionError, 'code execution'):
            self.check()

    def test_deployment_cancellation_is_rejected(self):
        self.workflow['jobs']['deploy']['concurrency']['cancel-in-progress'] = True
        with self.assertRaisesRegex(AssertionError, 'Serialize'):
            self.check()

    def test_unprotected_environment_is_rejected(self):
        self.workflow['jobs']['deploy']['environment']['name'] = 'preview'
        with self.assertRaisesRegex(AssertionError, 'protected'):
            self.check()

    def test_prebuilt_is_opt_in(self):
        self.workflow['on']['workflow_dispatch']['inputs']['prebuilt']['default'] = True
        with self.assertRaisesRegex(AssertionError, 'triggers'):
            self.check()

    def test_prebuilt_cannot_start_a_hosted_build(self):
        del self.workflow['jobs']['website']['if']
        with self.assertRaisesRegex(AssertionError, 'Skip hosted'):
            self.check()

    def test_prebuilt_rejects_weakened_access_gates(self):
        prebuilt = self.workflow['jobs']['prebuilt']
        terms = prebuilt['if'].split(' && ')
        for index, term in enumerate(terms):
            with self.subTest(removed=term):
                prebuilt['if'] = ' && '.join(terms[:index] + terms[index + 1:])
                with self.assertRaisesRegex(AssertionError, 'manual dispatch on private canonical main'):
                    self.check()

    def test_prebuilt_rejects_hosted_or_shared_runners(self):
        for runner in ('ubuntu-latest', 'self-hosted'):
            with self.subTest(runner=runner):
                self.workflow['jobs']['prebuilt']['runs-on'] = runner
                with self.assertRaisesRegex(AssertionError, 'dedicated local'):
                    self.check()

    def test_prebuilt_rejects_repository_write_permission(self):
        self.workflow['jobs']['prebuilt']['permissions']['contents'] = 'write'
        with self.assertRaisesRegex(AssertionError, 'permissions'):
            self.check()

    def test_prebuilt_rejects_unvalidated_or_workspace_upload(self):
        staged = self.workflow['jobs']['prebuilt']['steps']
        for path in ('.', '${{ github.workspace }}', '${{ inputs.path }}'):
            with self.subTest(path=path):
                staged[1]['with']['path'] = path
                with self.assertRaisesRegex(AssertionError, 'validated staged site'):
                    self.check()

    def test_prebuilt_rejects_arbitrary_code_execution(self):
        self.workflow['jobs']['prebuilt']['steps'].insert(0, {'run': 'echo unchecked'})
        with self.assertRaisesRegex(AssertionError, 'only validates'):
            self.check()

    def test_staged_site_validation_requires_matching_revision_and_entry_files(self):
        script = self.workflow['jobs']['prebuilt']['steps'][0]['run']
        with TemporaryDirectory() as directory:
            root = Path(directory)
            workspace = root / '_work'
            workspace.mkdir()
            stage = root / 'aocm-pages'
            site = stage / 'site'
            site.mkdir(parents=True)
            revision = stage / 'revision'
            revision.write_text('a' * 40 + '\n')
            (site / 'index.html').write_text('<html></html>')
            (site / '.nojekyll').touch()
            output = root / 'output'
            env = {**os.environ, 'RUNNER_WORKSPACE': str(workspace),
                   'GITHUB_SHA': 'a' * 40, 'GITHUB_OUTPUT': str(output)}
            result = subprocess.run(['bash', '-c', script], env=env, capture_output=True)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(Path(output.read_text().strip().removeprefix('path=')).resolve(), site.resolve())
            for missing in ('index.html', '.nojekyll', '../revision'):
                path = site / missing
                data = path.read_bytes()
                with self.subTest(missing=missing):
                    output.unlink(missing_ok=True)
                    path.unlink()
                    result = subprocess.run(['bash', '-c', script], env=env, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(output.exists())
                    path.write_bytes(data)
            output.unlink(missing_ok=True)
            revision.write_text('b' * 40 + '\n')
            result = subprocess.run(['bash', '-c', script], env=env, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())


class SnapshotSourceTests(unittest.TestCase):
    def check_links(self, link):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            output = root / 'website/reference'
            output.mkdir(parents=True)
            for filename in ('api.tar.gz', 'blueprint.tar.gz'):
                with tarfile.open(output / filename, 'w:gz') as archive:
                    data = link.encode()
                    member = tarfile.TarInfo('index.html')
                    member.size = len(data)
                    archive.addfile(member, io.BytesIO(data))
            check_snapshot_source_links(root, 'https://github.com/example/AOCM')

    def source_link(self, repository, path='formalization/AOCM/Evolution/Basic.lean'):
        return f'https://github.com/{repository}/blob/{"a" * 40}/{path}#L10'

    def test_canonical_snapshot_source_is_accepted(self):
        self.check_links(self.source_link('example/AOCM'))

    def test_fork_snapshot_source_is_rejected(self):
        for path in ('formalization/AOCM/Evolution/Basic.lean', 'formalization/AOCM.lean'):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'Noncanonical'):
                self.check_links(self.source_link('contributor/AOCM', path))

    def test_upstream_dependency_source_is_accepted(self):
        self.check_links(self.source_link('leanprover-community/mathlib4', 'Mathlib/Init.lean'))


class GeneratedDocumentationTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.git('init', '-q', '--initial-branch=main')
        self.git('config', 'user.name', 'Boundary test')
        self.git('config', 'user.email', 'boundary@example.invalid')
        self.git('config', 'commit.gpgsign', 'false')
        self.git('config', 'core.hooksPath', '/dev/null')
        (self.root / 'README.md').write_text('Project\n')
        (self.root / '.gitignore').write_text('/website/reference/\n')
        self.git('add', '.')
        self.git('commit', '-qm', 'Sources')
        self.revision = self.git('rev-parse', 'HEAD').decode().strip()
        self.repository = 'https://github.com/example/AOCM'
        self.pattern = re.compile(re.escape(self.repository.encode()) + rb'/blob/([0-9a-f]{40})/')

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.root, stderr=subprocess.DEVNULL)

    def write_artifacts(self, extra='', member_name='index.html', duplicate=False):
        output = self.root / 'website/reference'
        output.mkdir(parents=True, exist_ok=True)
        data = (f'{self.repository}/blob/{self.revision}/formalization/AOCM.lean#L1' + extra).encode()
        for archive_name, manifest_name in [('api.tar.gz', 'manifest.json'),
                                             ('blueprint.tar.gz', 'blueprint-manifest.json')]:
            path = output / archive_name
            with tarfile.open(path, 'w:gz') as archive:
                member = tarfile.TarInfo(member_name)
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
                if duplicate:
                    archive.addfile(member, io.BytesIO(data))
            manifest = {
                'revision': self.revision,
                'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                'sourceHashes': {'README.md': hashlib.sha256((self.root / 'README.md').read_bytes()).hexdigest()},
                'files': {member_name: hashlib.sha256(data).hexdigest()},
            }
            (output / manifest_name).write_text(json.dumps(manifest))

    def check(self, **kwargs):
        return check_documentation(self.root, self.repository, self.pattern, **kwargs)

    def test_source_only_does_not_require_generated_artifacts(self):
        self.assertEqual(self.check(source_only=True), set())

    def test_default_requires_generated_artifacts(self):
        with self.assertRaisesRegex(ValueError, 'Missing or unexpected'):
            self.check()

    def test_valid_ignored_artifacts_are_checked(self):
        self.write_artifacts()
        self.assertEqual(self.git('ls-files', 'website/reference'), b'')
        self.assertEqual(self.check(), {self.revision})

    def test_missing_manifest_is_rejected(self):
        self.write_artifacts()
        (self.root / 'website/reference/manifest.json').unlink()
        with self.assertRaisesRegex(ValueError, 'Missing or unexpected'):
            self.check()

    def test_ignored_archive_cannot_hide_a_credential(self):
        token = 'ghp_' + 'x' * 30
        self.write_artifacts(extra=token)
        self.assertEqual(self.git('ls-files', 'website/reference'), b'')
        with self.assertRaisesRegex(ValueError, 'credential-shaped') as error:
            self.check()
        self.assertNotIn(token, str(error.exception))

    def test_ignored_archive_cannot_hide_a_private_member(self):
        self.write_artifacts(member_name='research/journal.txt')
        with self.assertRaisesRegex(ValueError, 'Private or unsafe'):
            self.check()

    def test_duplicate_archive_member_is_rejected(self):
        self.write_artifacts(duplicate=True)
        with self.assertRaisesRegex(ValueError, 'Duplicate archive member'):
            self.check()

    def test_changed_archive_is_rejected(self):
        self.write_artifacts()
        path = self.root / 'website/reference/api.tar.gz'
        path.write_bytes(path.read_bytes() + b'extra')
        with self.assertRaisesRegex(ValueError, 'Changed documentation archive'):
            self.check()

    def test_stale_source_is_rejected(self):
        self.write_artifacts()
        (self.root / 'README.md').write_text('Revised project\n')
        with self.assertRaisesRegex(ValueError, 'Stale documentation source'):
            self.check()

    def test_recorded_revision_must_contain_current_sources(self):
        (self.root / 'README.md').write_text('Uncommitted revision\n')
        self.write_artifacts()
        with self.assertRaisesRegex(ValueError, 'revision does not contain its source'):
            self.check()


class HistoryBoundaryTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.git('init', '-q', '--initial-branch=main')
        self.git('config', 'user.name', 'Boundary test')
        self.git('config', 'user.email', 'boundary@example.invalid')
        self.git('config', 'commit.gpgsign', 'false')
        self.git('config', 'core.hooksPath', '/dev/null')
        self.pattern = re.compile(rb'example\.invalid/blob/([0-9a-f]{40})/')

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.root, stderr=subprocess.DEVNULL)

    def commit(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)
        self.git('add', '-A')
        self.git('commit', '-qm', 'Test snapshot')

    def test_clean_history_is_accepted(self):
        self.commit('README.md', 'Project\n')
        self.commit('README.md', 'Project and build instructions\n')
        commits, blobs, links = check_history(self.root, self.pattern)
        self.assertEqual((commits, blobs, links), (2, 2, set()))

    def test_deleted_private_file_still_fails(self):
        self.commit('research/journal.tex', 'Private draft\n')
        self.git('rm', '-q', 'research/journal.tex')
        self.commit('README.md', 'Public project\n')
        with self.assertRaisesRegex(ValueError, 'Private|Non-public'):
            check_history(self.root, self.pattern)

    def test_deleted_credential_still_fails_without_echoing_value(self):
        token = 'ghp_' + 'x' * 30
        self.commit('README.md', token)
        self.commit('README.md', 'Clean current text\n')
        with self.assertRaises(ValueError) as error:
            check_history(self.root, self.pattern)
        self.assertNotIn(token, str(error.exception))

    def test_historical_symlink_is_rejected(self):
        (self.root / 'README.md').symlink_to('outside')
        self.git('add', 'README.md')
        self.git('commit', '-qm', 'Symlink snapshot')
        with self.assertRaisesRegex(ValueError, 'Non-regular'):
            check_history(self.root, self.pattern)

    def test_unreviewed_root_file_and_guide_are_rejected(self):
        for path in ['notes.txt', 'docs/private-notes.md', 'paper/.env.local',
                     'LICENSE-CODE', 'NOTICE', 'PUBLICATION.json',
                     'package.json', 'package-lock.json',
                     'docs/PUBLICATION.md', 'docs/REPOSITORY.md',
                     'licenses/old-license.txt',
                     'website/reference/api.tar.gz', 'website/reference/manifest.json',
                     'website/reference/blueprint.tar.gz', 'website/reference/blueprint-manifest.json']:
            with self.subTest(path=path), self.assertRaises(ValueError):
                check_source_path(path)

    def test_removed_publication_file_in_history_is_rejected(self):
        self.commit('PUBLICATION.json', '{}\n')
        self.git('rm', '-q', 'PUBLICATION.json')
        self.commit('README.md', 'Public project\n')
        with self.assertRaisesRegex(ValueError, 'Unreviewed root file'):
            check_history(self.root, self.pattern)

    def test_sensitive_diagnostic_does_not_echo_content(self):
        data = b'github_pat_' + b'x' * 30
        with self.assertRaises(ValueError) as error:
            check_text(data, 'fixture')
        self.assertNotIn(data.decode(), str(error.exception))


if __name__ == '__main__':
    unittest.main()
