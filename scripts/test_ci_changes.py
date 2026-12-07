"""Contributor source changes should select only the checks they require."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from ci_changes import CANONICAL_REPOSITORY, changed_paths, classify, write_outputs


class ChangeClassificationTests(unittest.TestCase):
    def assert_route(self, paths, publication, paper, route=None, **kwargs):
        result = classify(paths, kwargs.pop('event', 'pull_request'), **kwargs)
        self.assertEqual(result, {'publication': publication, 'paper': paper,
                                  'route': route or ('publication' if publication else 'source-only')})

    def test_existing_proofs_new_modules_and_import_umbrellas_are_source_only(self):
        self.assert_route([
            'formalization/AOCM/Energy/Work.lean',
            'formalization/AOCM/NewSubject/Result.lean',
            'formalization/AOCM/Applications/Gravity/TwoBody.lean',
            'formalization/AOCMTest/MechanicalWork.lean',
            'formalization/AOCM.lean', 'formalization/AOCMTest.lean',
        ], False, False)

    def test_ordinary_guides_do_not_require_a_publication_build(self):
        self.assert_route([
            'README.md', 'CONTRIBUTING.md', '.github/MAINTAINERS.md',
            'LICENSES.md', '.github/pull_request_template.md',
            'coverage/README.md', 'website/README.md',
            'formalization/docbuild/README.md', 'formalization/verso/README.md',
        ], False, False)

    def test_paper_sources_and_bibliography_require_a_pdf(self):
        for path in ['paper/content.tex', 'paper/sections/references.bib']:
            with self.subTest(path=path):
                self.assert_route([path], True, True)

    def test_website_markdown_is_a_site_input_not_an_ordinary_guide(self):
        for path in ['website/index.md', 'website/paper.md',
                     'formalization/verso/assets/vendor/marked-LICENSE.md',
                     'formalization/verso/assets/vendor/verso-THIRD-PARTY.md']:
            with self.subTest(path=path):
                self.assert_route([path], True, False)

    def test_unknown_guides_do_not_bypass_publication_checks(self):
        for path in ['docs/new-guide.md', 'formalization/docs/new-guide.md',
                     '.github/ISSUE_TEMPLATE/new-guide.md']:
            with self.subTest(path=path):
                result = classify([path], 'pull_request')
                self.assertTrue(result['publication'])
                self.assertEqual(result['route'], 'publication')

    def test_mapping_coverage_and_publication_dependencies_require_a_preview(self):
        for path in [
                'formalization/paper-map.json', 'coverage/topics.json',
                'coverage/references.json', 'CITATION.cff',
                'formalization/docbuild/lake-manifest.json',
                'formalization/verso/AOCMVersoMain.lean',
                'formalization/lean-toolchain', 'formalization/lakefile.toml',
                'formalization/checked-baseline.json', 'formalization/AOCMChecks.lean']:
            with self.subTest(path=path):
                self.assert_route([path], True, False)

    def test_build_tools_and_workflows_require_full_checks(self):
        for path in ['scripts/build_paper.py', 'scripts/ci_changes.py',
                     '.github/workflows/website.yml', 'requirements.txt']:
            with self.subTest(path=path):
                self.assert_route([path], True, True)

    def test_unknown_files_fail_closed(self):
        for path in ['unknown/file.txt', 'unreviewed.md', 'output/pdf/aocm.pdf']:
            with self.subTest(path=path):
                self.assert_route([path], True, True)

    def test_mixed_changes_keep_the_strongest_requirement(self):
        self.assert_route(['formalization/AOCM/Energy/Work.lean', 'paper/content.tex'], True, True)
        self.assert_route(['.github/MAINTAINERS.md', 'coverage/topics.json'], True, False)

    def test_empty_pr_does_not_require_publication(self):
        self.assert_route([], False, False)

    def test_canonical_push_and_manual_runs_always_build_publication(self):
        for event in ['push', 'workflow_dispatch']:
            with self.subTest(event=event):
                self.assert_route([], True, True, event=event)

    def test_unknown_events_do_not_enable_a_source_only_bypass(self):
        self.assert_route([], True, True, event='unexpected')

    def test_fork_push_does_not_attempt_canonical_publication(self):
        for event in ['push', 'workflow_dispatch']:
            with self.subTest(event=event):
                self.assert_route([], False, False, 'fork', event=event, repository='contributor/AOCM')

    def test_fork_pr_can_check_its_paper_without_canonical_site_generation(self):
        self.assert_route(['paper/content.tex'], False, True, 'fork', repository='contributor/AOCM')

    def test_parent_repository_pr_from_a_fork_uses_normal_classification(self):
        # GITHUB_REPOSITORY identifies the PR's base repository, not its head fork.
        self.assert_route(['paper/content.tex'], True, True, repository=CANONICAL_REPOSITORY)

    def test_unsafe_paths_are_rejected(self):
        for path in ['/outside.lean', '../paper/content.tex', 'formalization/AOCM/../hidden.lean']:
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, 'Unsafe path'):
                classify([path], 'pull_request')

    def test_untrusted_filenames_cannot_add_github_output_keys(self):
        with TemporaryDirectory() as directory:
            output = Path(directory) / 'outputs'
            result = classify(['paper/new\npublication=false.tex'], 'pull_request')
            write_outputs(output, result)
            self.assertEqual(output.read_text(), 'publication=true\npaper=true\nroute=publication\n')


class GitDiffTests(unittest.TestCase):
    def test_base_requires_an_immutable_full_commit(self):
        for reference in ['', 'main', 'a' * 7, 'a' * 40 + ';false']:
            with self.subTest(reference=reference), patch('ci_changes.subprocess.check_output') as run:
                with self.assertRaisesRegex(ValueError, 'full base commit'):
                    changed_paths(Path('.'), reference)
                run.assert_not_called()

    def test_nul_delimited_paths_and_rename_detection_policy(self):
        base = 'a' * 40
        with patch('ci_changes.subprocess.check_output', return_value=
                   b'formalization/AOCM/Old.lean\0paper/New.tex\0') as run:
            self.assertEqual(changed_paths(Path('repo'), base),
                             ['formalization/AOCM/Old.lean', 'paper/New.tex'])
        run.assert_called_once_with(
            ['git', 'diff', '--no-renames', '--name-only', '-z', f'{base}...HEAD', '--'], cwd=Path('repo'))

    def test_lean_to_paper_rename_cannot_hide_the_publication_change(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                return subprocess.check_output(['git', *args], cwd=root, stderr=subprocess.DEVNULL,
                                               text=True).strip()

            git('init', '-q')
            git('config', 'user.name', 'Test')
            git('config', 'user.email', 'test@example.invalid')
            source = root / 'formalization/AOCM/Old.lean'
            source.parent.mkdir(parents=True)
            source.write_text('theorem result : True := by trivial\n')
            git('add', '.')
            git('commit', '-qm', 'Base')
            base = git('rev-parse', 'HEAD')
            (root / 'paper').mkdir()
            git('mv', 'formalization/AOCM/Old.lean', 'paper/New.tex')
            git('commit', '-qm', 'Move')
            paths = changed_paths(root, base)
            self.assertEqual(set(paths), {'formalization/AOCM/Old.lean', 'paper/New.tex'})
            self.assertEqual(classify(paths, 'pull_request'),
                             {'publication': True, 'paper': True, 'route': 'publication'})


if __name__ == '__main__':
    unittest.main()
