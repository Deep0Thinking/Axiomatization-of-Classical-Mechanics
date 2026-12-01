"""Regression checks for independent comparison and record freshness."""
from copy import deepcopy
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_palomar as palomar


class VerificationTests(unittest.TestCase):
    def test_lean_only_or_nanoda_only_cannot_pass(self):
        for missing in palomar.REQUIRED_MARKERS:
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                palomar.require_success("\n".join(palomar.REQUIRED_MARKERS - {missing}))
        palomar.require_success("\n".join(palomar.REQUIRED_MARKERS))

    def test_quoted_acceptance_is_not_a_verdict(self):
        with self.assertRaises(ValueError):
            palomar.require_success("\n".join("quoted: " + s for s in palomar.REQUIRED_MARKERS))

    def test_release_order_distinguishes_candidates(self):
        version = palomar.release_version
        self.assertLess(version("v4.35.0-rc1"), version("v4.35.0-rc2"))
        self.assertLess(version("v4.35.0-rc2"), version("leanprover/lean4:v4.35.0"))
        self.assertLess(version("v4.35.0"), version("v4.36.0-rc1"))
        with self.assertRaises(ValueError):
            version("nightly")

    def test_plain_snapshot_does_not_use_parent_git_tree(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "formalization").mkdir()
            wanted = root / "formalization/Challenge.lean"
            wanted.write_text("module\n")
            (root / ".lake").mkdir()
            (root / ".lake/generated.lean").write_text("ignored")
            (root / "tmp").mkdir()
            (root / "tmp/scratch.lean").write_text("ignored")
            probe = subprocess.CompletedProcess([], 0, str(root.parent) + "\n", "")
            with patch.object(palomar, "ROOT", root), patch.object(
                    palomar.subprocess, "run", return_value=probe):
                self.assertEqual(palomar.source_files(), [wanted])

    def test_broken_source_symlink_is_not_silently_omitted(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            broken = root / "Missing.lean"
            broken.symlink_to("absent.lean")
            probe = subprocess.CompletedProcess([], 1, "", "not a repository")
            with patch.object(palomar, "ROOT", root), patch.object(
                    palomar.subprocess, "run", return_value=probe):
                self.assertIn(broken, palomar.source_files())

    def test_stale_and_same_module_records_cannot_pass(self):
        record = {
            "result": "pass", "policyRevision": palomar.POLICY_REVISION,
            "sourceHashes": {"Palomar/Challenge.lean": "checked"},
            "validatorSHA256": palomar.digest(Path(palomar.__file__)),
            "kernels": ["Lean", "NanoDa"],
            "statementComparison": "independent Challenge/Solution",
        }
        with TemporaryDirectory() as temporary:
            target = Path(temporary) / "record.json"
            with patch.object(palomar, "RECORD", target), patch.object(
                    palomar, "source_hashes", return_value=record["sourceHashes"]):
                target.write_text(json.dumps(record))
                palomar.check_record()
                for key, changed in {
                    "sourceHashes": {}, "validatorSHA256": "outdated",
                    "kernels": ["Lean"], "statementComparison": "same-module; not independent",
                    "policyRevision": "old", "result": "in-progress",
                }.items():
                    invalid = deepcopy(record)
                    invalid[key] = changed
                    target.write_text(json.dumps(invalid))
                    with self.subTest(key=key), self.assertRaises(ValueError):
                        palomar.check_record()

    def test_con_ron_decline_cannot_be_reported_as_acceptance(self):
        record = {
            "result": "pass", "policyRevision": palomar.POLICY_REVISION,
            "sourceHashes": {}, "validatorSHA256": palomar.digest(Path(palomar.__file__)),
            "kernels": ["Lean", "NanoDa"],
            "statementComparison": "independent Challenge/Solution",
            "solutionExportSHA256": "a" * 64,
            "conRonAttempt": {"status": "declined", "exportSHA256": "a" * 64},
        }
        with TemporaryDirectory() as temporary:
            target = Path(temporary) / "record.json"
            with patch.object(palomar, "RECORD", target), patch.object(
                    palomar, "source_hashes", return_value={}):
                target.write_text(json.dumps(record))
                palomar.check_record()
                for attempt, kernels in (
                    ({"status": "declined", "exportSHA256": "a" * 64}, ["Lean", "NanoDa", "con-ron"]),
                    ({"status": "accepted", "exportSHA256": "b" * 64}, ["Lean", "NanoDa", "con-ron"]),
                    ({"status": "rejected", "exportSHA256": "a" * 64}, ["Lean", "NanoDa"]),
                    ({"status": "error", "exportSHA256": "a" * 64}, ["Lean", "NanoDa"]),
                ):
                    invalid = {**record, "conRonAttempt": attempt, "kernels": kernels}
                    target.write_text(json.dumps(invalid))
                    with self.subTest(attempt=attempt), self.assertRaises(ValueError):
                        palomar.check_record()

    def test_additional_checker_rejection_stops_readiness(self):
        with TemporaryDirectory() as temporary:
            scratch = Path(temporary)
            export = scratch / "solution.ndjson"
            export.write_text("exported proof")
            def run(command, output, errors, timeout):
                output.write_text("")
                errors.write_text("con-ron: rejected: invalid declaration\n")
                return 1
            def classify(code, output, errors):
                return {"name": "con-ron", "status": "rejected", "reason": "invalid-declaration"}
            with patch.object(palomar, "run_to_files", side_effect=run), self.assertRaises(ValueError):
                palomar.extra_replay(Path("con-ron"), export, scratch, classify, 60)
            self.assertEqual(json.loads((scratch / "con-ron-result.json").read_text())["status"], "rejected")


if __name__ == "__main__":
    unittest.main()
