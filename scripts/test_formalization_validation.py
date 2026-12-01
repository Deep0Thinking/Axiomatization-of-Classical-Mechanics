"""Regression tests for the fresh-versus-recorded validation boundary."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import build_formalization_status as status
import unittest

from check_formalization import compare_saved_reports, validate_admissions


class AdmissionVisibilityTests(unittest.TestCase):
    def test_hidden_imported_admission_cannot_be_reported_as_a_clean_library(self):
        audit = {"directAdmissions": [], "admissionDependent": ["AOCM.result"],
                 "declarations": ["AOCM.result"], "axioms": ["sorryAx"]}
        with self.assertRaisesRegex(AssertionError, "without a visible"):
            validate_admissions(audit, {"obligations": []}, {"declarations": []})


class ReportComparisonTests(unittest.TestCase):
    def setUp(self):
        self.report = {"checkedAtUTC": "new", "sourceHashes": {"Result.lean": "abc"},
                       "directAdmissions": [], "admissionDependent": []}
        self.audit = {"declarations": ["AOCM.result"], "axioms": ["propext"]}
        self.architecture = {"testModules": ["AOCMTest.Contracts"]}
        self.saved = {"last-run.json": deepcopy(self.report),
                      "axioms.json": deepcopy(self.audit),
                      "architecture.json": deepcopy(self.architecture)}

    def check(self):
        compare_saved_reports(self.report, self.audit, self.architecture, self.saved)

    def test_timestamp_is_not_a_source_change(self):
        self.saved["last-run.json"]["checkedAtUTC"] = "old"
        self.check()

    def test_changed_source_cannot_reuse_old_report(self):
        self.report["sourceHashes"]["Result.lean"] = "changed"
        with self.assertRaisesRegex(AssertionError, "stale"):
            self.check()

    def test_added_admission_is_not_ignored(self):
        self.report["directAdmissions"] = ["AOCM.result"]
        with self.assertRaisesRegex(AssertionError, "stale"):
            self.check()

    def test_changed_axioms_fail(self):
        self.audit["axioms"].append("sorryAx")
        with self.assertRaisesRegex(AssertionError, "axiom"):
            self.check()

    def test_missing_contract_module_fails(self):
        self.architecture["testModules"] = []
        with self.assertRaisesRegex(AssertionError, "architecture"):
            self.check()


class DeclarationInventoryTests(unittest.TestCase):
    def test_hypothesis_classes_keep_their_namespace_and_kind(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            lean = root / "formalization"
            (lean / "AOCM").mkdir(parents=True)
            (lean / "AOCM" / "Basic.lean").write_text(
                "namespace AOCM\nnamespace EvolutionField\n"
                "class HasLocalExistence where\n  property : True\n"
                "end EvolutionField\nend AOCM\n")
            with patch.object(status, "ROOT", root), patch.object(status, "LEAN", lean):
                record = status.declarations()["AOCM.EvolutionField.HasLocalExistence"]
            self.assertEqual(record["kind"], "class")
            self.assertEqual(record["line"], 3)


if __name__ == "__main__":
    unittest.main()
