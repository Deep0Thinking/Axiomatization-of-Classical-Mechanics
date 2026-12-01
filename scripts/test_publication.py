"""Publication must fail before exposing artifacts when verification fails."""
import contextlib
import io
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import build_publication as publication


class PublicationTests(unittest.TestCase):
    def run_build(self, *args, fail_on=None, revisions=None):
        commands = []

        def execute(command, **kwargs):
            self.assertTrue(kwargs['check'])
            commands.append(command)
            if fail_on and fail_on in command:
                raise subprocess.CalledProcessError(1, command)

        with patch.object(publication, 'require_clean_sources',
                          side_effect=revisions or ['a' * 40, 'a' * 40]), \
                patch.object(publication, 'share_dependencies'), \
                patch.object(publication.subprocess, 'run', side_effect=execute), \
                contextlib.redirect_stdout(io.StringIO()):
            try:
                publication.main(list(args))
            except (subprocess.CalledProcessError, ValueError) as error:
                return commands, error
        return commands, None

    def test_failed_kernel_replay_prevents_publication_outputs(self):
        commands, error = self.run_build('--trusted-local', fail_on='scripts/check_comparator.py')
        self.assertIsInstance(error, subprocess.CalledProcessError)
        self.assertTrue(any('scripts/check_formalization.py' in c for c in commands))
        self.assertFalse(any('scripts/build_paper.py' in c or 'npm' in c for c in commands))

    def test_default_build_replays_before_manuscript_and_site(self):
        commands, error = self.run_build('--trusted-local')
        self.assertIsNone(error)
        replay = next(i for i, c in enumerate(commands) if 'scripts/check_comparator.py' in c)
        paper = next(i for i, c in enumerate(commands) if 'scripts/build_paper.py' in c)
        website = next(i for i, c in enumerate(commands) if c[:3] == ['npm', 'run', 'build'])
        self.assertIn('--trusted-local', commands[replay])
        self.assertNotIn('--check-record', commands[replay])
        self.assertLess(replay, paper)
        self.assertLess(paper, website)
        self.assertEqual(commands[-1][1:], ['scripts/check_public_release.py'])
        self.assertFalse(any(c[0] == 'git' for c in commands))
        # The fresh Lean audit already compiled AOCM's dependency closure.
        # An unqualified cache fetch downloads unrelated Mathlib modules.
        self.assertFalse(any(c[:4] == ['lake', 'exe', 'cache', 'get'] for c in commands))

    def test_explicit_reuse_still_requires_fresh_audit_and_matching_record(self):
        commands, error = self.run_build('--trusted-local', '--reuse-replay',
                                         fail_on='scripts/check_comparator.py')
        self.assertIsInstance(error, subprocess.CalledProcessError)
        self.assertIn('--check-record', commands[-1])
        self.assertTrue(any('scripts/check_formalization.py' in c for c in commands))
        self.assertFalse(any(c[0] == 'npm' for c in commands))

    def test_changed_revision_cannot_complete_publication(self):
        _, error = self.run_build('--trusted-local', revisions=['a' * 40, 'b' * 40])
        self.assertIsInstance(error, ValueError)

    def test_dirty_authored_sources_are_rejected(self):
        with patch.object(publication.subprocess, 'check_output', return_value=' M paper/content.tex\n'):
            with self.assertRaisesRegex(ValueError, 'Commit authored changes'):
                publication.require_clean_sources(Path('.'))

    def test_review_acknowledgement_is_required(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit), \
                patch.object(publication, 'require_clean_sources') as check:
            publication.main([])
        check.assert_not_called()


if __name__ == '__main__':
    unittest.main()
