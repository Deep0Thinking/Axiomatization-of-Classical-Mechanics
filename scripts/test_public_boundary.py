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
import prepare_palomar_snapshot as snapshot

from check_public_release import (
    HISTORICAL_GUIDES,
    check_deployment_workflow, check_documentation, check_history, check_snapshot_source_links, check_source_path, check_text,
    check_verification_records,
)
from publication_inputs import is_generated_input, partition_inputs


class DeploymentPolicyTests(unittest.TestCase):
    def setUp(self):
        path = Path(__file__).resolve().parents[1] / '.github/workflows/website.yml'
        self.source = path.read_text()
        self.workflow = yaml.safe_load(self.source)
        if True in self.workflow:
            self.workflow['on'] = self.workflow.pop(True)
        self.repository = 'https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics'
        self.slug = self.repository.removeprefix('https://github.com/')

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

    def test_source_check_write_permissions_are_rejected(self):
        for job in ('changes', 'publication', 'website'):
            with self.subTest(job=job):
                self.workflow['jobs'][job]['permissions'] = {'contents': 'write'}
                with self.assertRaisesRegex(AssertionError, 'read-only'):
                    self.check()
                del self.workflow['jobs'][job]['permissions']

    def test_source_check_self_hosted_runners_are_rejected(self):
        for job in ('changes', 'publication', 'website'):
            with self.subTest(job=job):
                self.workflow['jobs'][job]['runs-on'] = 'self-hosted'
                with self.assertRaisesRegex(AssertionError, 'hosted runners'):
                    self.check()
                self.workflow['jobs'][job]['runs-on'] = 'ubuntu-latest'

    def test_persistent_checkout_credentials_are_rejected(self):
        self.workflow['jobs']['publication']['steps'][0]['with']['persist-credentials'] = True
        with self.assertRaisesRegex(AssertionError, 'checkout credentials'):
            self.check()

    def test_repository_secrets_are_rejected(self):
        self.workflow['jobs']['publication']['env'] = {'TOKEN': '${{ secrets.PUBLICATION_TOKEN }}'}
        with self.assertRaisesRegex(AssertionError, 'repository secrets'):
            self.check()

    def test_unreviewed_classifier_is_rejected(self):
        self.workflow['jobs']['changes']['steps'][-1]['run'] = 'echo publication=false'
        with self.assertRaisesRegex(AssertionError, 'reviewed source classifier'):
            self.check()

    def test_unconditional_publication_is_rejected(self):
        self.workflow['jobs']['publication']['if'] = 'true'
        with self.assertRaisesRegex(AssertionError, 'selected canonical inputs'):
            self.check()

    def test_workspace_upload_is_rejected(self):
        self.workflow['jobs']['publication']['steps'][-1]['with']['path'] = '.'
        with self.assertRaisesRegex(AssertionError, 'website/dist'):
            self.check()

    def test_workspace_preview_is_rejected(self):
        self.workflow['jobs']['publication']['steps'][-2]['with']['path'] = '.'
        with self.assertRaisesRegex(AssertionError, 'website/dist preview'):
            self.check()

    def test_unchecked_upload_is_rejected(self):
        self.workflow['jobs']['publication']['steps'][-3]['run'] = 'echo unchecked'
        with self.assertRaisesRegex(AssertionError, 'checks immediately'):
            self.check()

    def test_publication_checks_cannot_be_skipped(self):
        self.workflow['jobs']['publication']['steps'][-3]['if'] = 'false'
        with self.assertRaisesRegex(AssertionError, 'cannot be skipped'):
            self.check()

    def test_failed_preview_upload_is_rejected(self):
        self.workflow['jobs']['publication']['steps'][-2]['if'] = 'always()'
        with self.assertRaisesRegex(AssertionError, 'unchecked failed previews'):
            self.check()

    def test_unguarded_upload_is_rejected(self):
        del self.workflow['jobs']['publication']['steps'][-1]['if']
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
        self.workflow['jobs']['deploy']['needs'] = ['website']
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

    def test_obsolete_self_hosted_job_is_rejected(self):
        self.workflow['jobs']['prebuilt'] = {'runs-on': 'aocm-pages'}
        with self.assertRaisesRegex(AssertionError, 'additional website jobs'):
            self.check()

    def test_required_gate_cannot_silently_skip(self):
        del self.workflow['jobs']['website']['if']
        with self.assertRaisesRegex(AssertionError, 'must run after failures'):
            self.check()

    def test_required_gate_cannot_ignore_failed_builds(self):
        self.workflow['jobs']['website']['steps'][0]['run'] = 'echo passed'
        with self.assertRaisesRegex(AssertionError, 'fail closed'):
            self.check()

    def run_gate(self, **changes):
        script = self.workflow['jobs']['website']['steps'][0]['run']
        env = {**os.environ, 'GITHUB_REPOSITORY': self.slug, 'GITHUB_EVENT_NAME': 'pull_request',
               'CLASSIFICATION_RESULT': 'success', 'PUBLICATION_REQUIRED': 'true',
               'PUBLICATION_ROUTE': 'publication', 'PUBLICATION_RESULT': 'success', **changes}
        return subprocess.run(['bash', '-c', script], env=env, capture_output=True).returncode

    def test_required_gate_accepts_successful_full_build(self):
        self.assertEqual(self.run_gate(), 0)

    def test_required_gate_rejects_failed_cancelled_or_missing_full_build(self):
        for result in ('failure', 'cancelled', 'skipped', ''):
            with self.subTest(result=result):
                self.assertNotEqual(self.run_gate(PUBLICATION_RESULT=result), 0)

    def test_required_gate_rejects_failed_or_missing_classifier(self):
        for result in ('failure', 'cancelled', 'skipped', ''):
            with self.subTest(result=result):
                self.assertNotEqual(self.run_gate(CLASSIFICATION_RESULT=result), 0)

    def test_source_only_pr_accepts_a_deliberately_skipped_publication(self):
        self.assertEqual(self.run_gate(PUBLICATION_REQUIRED='false', PUBLICATION_ROUTE='source-only',
                                      PUBLICATION_RESULT='skipped'), 0)

    def test_source_only_gate_cannot_skip_publication_on_main(self):
        for event in ('push', 'workflow_dispatch'):
            with self.subTest(event=event):
                self.assertNotEqual(self.run_gate(GITHUB_EVENT_NAME=event, PUBLICATION_REQUIRED='false',
                                                 PUBLICATION_ROUTE='source-only', PUBLICATION_RESULT='skipped'), 0)

    def test_fork_gate_accepts_only_nonpublishing_fork_runs(self):
        self.assertEqual(self.run_gate(GITHUB_REPOSITORY='example/fork', PUBLICATION_REQUIRED='false',
                                      PUBLICATION_ROUTE='fork', PUBLICATION_RESULT='skipped'), 0)
        self.assertNotEqual(self.run_gate(PUBLICATION_REQUIRED='false', PUBLICATION_ROUTE='fork',
                                         PUBLICATION_RESULT='skipped'), 0)
        self.assertNotEqual(self.run_gate(GITHUB_REPOSITORY='example/fork'), 0)

    def test_required_gate_rejects_unknown_or_conflicting_routes(self):
        for required, route in [('false', 'publication'), ('true', 'source-only'),
                                ('true', 'fork'), ('false', ''), ('', 'source-only')]:
            with self.subTest(required=required, route=route):
                self.assertNotEqual(self.run_gate(PUBLICATION_REQUIRED=required, PUBLICATION_ROUTE=route), 0)


class SnapshotSourceTests(unittest.TestCase):
    def test_snapshot_includes_applications_and_interface_tests_without_build_products(self):
        with TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            application = 'formalization/AOCM/Applications/Gravity/TwoBody.lean'
            contract = 'formalization/AOCMTest/Gravity.lean'
            excluded = {'formalization/validation/axioms.json',
                        'formalization/.lake/build/lib/lean/AOCM.olean',
                        '.github/MAINTAINERS.md'}
            for name in set(snapshot.FILES) | {application, contract} | excluded:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('fixture\n')
            selected = set(snapshot.selected_files(root))
            self.assertIn(application, selected)
            self.assertIn(contract, selected)
            self.assertIn('formalization/AOCMTest.lean', selected)
            self.assertTrue(selected.isdisjoint(excluded))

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
            manifest.update(partition_inputs(manifest['sourceHashes']))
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

    def add_generated_input(self):
        path = self.root / 'formalization/status.json'
        path.parent.mkdir()
        path.write_text('{"blocks": []}\n')
        for name in ('manifest.json', 'blueprint-manifest.json'):
            manifest_path = self.root / 'website/reference' / name
            manifest = json.loads(manifest_path.read_text())
            manifest['sourceHashes']['formalization/status.json'] = hashlib.sha256(path.read_bytes()).hexdigest()
            manifest.update(partition_inputs(manifest['sourceHashes']))
            manifest_path.write_text(json.dumps(manifest))
        return path

    def test_generated_inputs_need_not_be_committed(self):
        self.write_artifacts()
        self.add_generated_input()
        self.assertEqual(self.git('ls-files', 'formalization/status.json'), b'')
        self.assertEqual(self.check(), {self.revision})

    def test_changed_generated_input_is_rejected(self):
        self.write_artifacts()
        self.add_generated_input().write_text('{"blocks": ["changed"]}\n')
        with self.assertRaisesRegex(ValueError, 'Stale documentation source'):
            self.check()

    def test_matching_generated_input_hash_cannot_hide_a_credential(self):
        self.write_artifacts()
        generated = self.add_generated_input()
        secret = 'github_pat_' + 'x' * 30
        generated.write_text(json.dumps({'token': secret}))
        for name in ('manifest.json', 'blueprint-manifest.json'):
            path = self.root / 'website/reference' / name
            manifest = json.loads(path.read_text())
            manifest['sourceHashes']['formalization/status.json'] = hashlib.sha256(generated.read_bytes()).hexdigest()
            manifest.update(partition_inputs(manifest['sourceHashes']))
            path.write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, 'credential-shaped') as error:
            self.check()
        self.assertNotIn(secret, str(error.exception))

    def test_authored_input_cannot_be_reclassified_to_bypass_git_check(self):
        self.write_artifacts()
        path = self.root / 'website/reference/manifest.json'
        manifest = json.loads(path.read_text())
        manifest['generatedInputHashes'] = manifest['authoredSourceHashes']
        manifest['authoredSourceHashes'] = {}
        path.write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, 'input partition'):
            self.check()

    def test_input_partition_cannot_omit_or_overlap_entries(self):
        self.write_artifacts()
        self.add_generated_input()
        path = self.root / 'website/reference/manifest.json'
        original = json.loads(path.read_text())
        for invalid in ({}, {**original['generatedInputHashes'], **original['authoredSourceHashes']}):
            with self.subTest(entries=list(invalid)):
                manifest = {**original, 'generatedInputHashes': invalid}
                path.write_text(json.dumps(manifest))
                with self.assertRaisesRegex(ValueError, 'input partition'):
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

    def test_former_generated_output_remains_subject_to_history_scan(self):
        self.commit('formalization/status.json', '{"blocks": []}\n')
        self.git('rm', '-q', 'formalization/status.json')
        self.commit('README.md', 'Source-only project\n')
        commits, _, links = check_history(self.root, self.pattern)
        self.assertEqual((commits, links), (2, set()))

    def test_generated_path_does_not_hide_historical_credentials(self):
        self.commit('formalization/status.json', 'ghp_' + 'x' * 30)
        self.git('rm', '-q', 'formalization/status.json')
        self.commit('README.md', 'Source-only project\n')
        with self.assertRaisesRegex(ValueError, 'credential-shaped'):
            check_history(self.root, self.pattern)

    def test_current_generated_outputs_are_rejected(self):
        for name in ['formalization/status.json', 'paper/validation.json',
                     'output/pdf/aocm.pdf', 'formalization/validation/comparator.json',
                     'formalization/verso/AOCMVerso/Chapters/Chapter6.lean',
                     'formalization/verso/AOCMVerso/Declarations/Formal6.lean',
                     'coverage/generated/topics.json', 'coverage/generated/unreviewed.json',
                     'website/dist/verification.json', 'website/public/verification.json',
                     'website/_data/coverage.json']:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'outside Git'):
                check_source_path(name)

    def test_handwritten_blueprint_support_remains_a_source(self):
        name = 'formalization/verso/AOCMVerso/Support.lean'
        self.assertFalse(is_generated_input(name))
        check_source_path(name)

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

    def test_retired_guides_are_allowed_only_in_immutable_history(self):
        for name in HISTORICAL_GUIDES:
            with self.subTest(name=name):
                check_source_path(name, historical=True)
                with self.assertRaises(ValueError):
                    check_source_path(name)
        for name in ['docs/private-notes.md', 'docs/new-guide.md']:
            with self.subTest(name=name), self.assertRaises(ValueError):
                check_source_path(name, historical=True)

    def test_retired_guide_history_still_receives_content_checks(self):
        self.commit('docs/BUILDING.md', 'Historical public guide\n')
        check_history(self.root, self.pattern)
        token = 'ghp_' + 'x' * 30
        self.commit('docs/BUILDING.md', token)
        self.git('rm', '-q', 'docs/BUILDING.md')
        self.commit('README.md', 'Current guide\n')
        with self.assertRaisesRegex(ValueError, 'credential-shaped'):
            check_history(self.root, self.pattern)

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


class VerificationRecordTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in ['formalization/validation/last-run.json',
                     'formalization/validation/axioms.json',
                     'formalization/validation/architecture.json',
                     'formalization/validation/comparator.json',
                     'formalization/status.json', 'paper/validation.json',
                     'website/public/verification.json', 'website/dist/verification.json']:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text('{}\n')
        self.pattern = re.compile(rb'example\.invalid/blob/([0-9a-f]{40})/')

    def test_generated_verification_records_are_scanned(self):
        self.assertEqual(check_verification_records(self.root, self.pattern), set())

    def test_unarchived_verification_report_cannot_hide_a_secret(self):
        token = 'ghp_' + 'x' * 30
        (self.root / 'formalization/validation/comparator.json').write_text(token)
        with self.assertRaisesRegex(ValueError, 'credential-shaped') as error:
            check_verification_records(self.root, self.pattern)
        self.assertNotIn(token, str(error.exception))

    def test_missing_report_is_rejected(self):
        (self.root / 'paper/validation.json').unlink()
        with self.assertRaisesRegex(ValueError, 'Missing or non-regular'):
            check_verification_records(self.root, self.pattern)

    def test_changed_published_aggregate_is_rejected(self):
        (self.root / 'website/dist/verification.json').write_text('{"changed": true}\n')
        with self.assertRaisesRegex(ValueError, 'differs from its generated input'):
            check_verification_records(self.root, self.pattern)


if __name__ == '__main__':
    unittest.main()
