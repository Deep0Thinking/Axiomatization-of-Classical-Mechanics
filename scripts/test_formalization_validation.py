"""Regression tests for the fresh-versus-recorded validation boundary."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import build_formalization_status as status
import check_formalization as checker
import unittest

from check_formalization import (baseline_at_revision, compare_saved_reports,
                                 protected_declarations, validate_admissions)


class SourceHashTests(unittest.TestCase):
    def test_nested_applications_and_interface_contracts_remain_audited_inputs(self):
        with TemporaryDirectory() as directory:
            lean = Path(directory)
            application = 'AOCM/Applications/Gravity/TwoBody.lean'
            contract = 'AOCMTest/Gravity.lean'
            names = [application, contract, 'AOCM.lean', 'AOCMTest.lean',
                     'AOCMChecks.lean', 'architecture.json', 'lakefile.toml',
                     'lake-manifest.json', 'lean-toolchain']
            for name in names:
                path = lean / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('initial source\n')
            with patch.object(checker, 'LEAN', lean):
                initial = checker.source_hashes()
                self.assertEqual(set(initial), set(names))
                for name in [application, contract]:
                    with self.subTest(name=name):
                        (lean / name).write_text('changed source\n')
                        self.assertNotEqual(checker.source_hashes()[name], initial[name])


class AdmissionVisibilityTests(unittest.TestCase):
    def test_hidden_imported_admission_cannot_be_reported_as_a_clean_library(self):
        audit = {"directAdmissions": [], "admissionDependent": ["AOCM.result"],
                 "declarations": ["AOCM.result"], "axioms": ["sorryAx"]}
        with self.assertRaisesRegex(AssertionError, "without a visible"):
            validate_admissions(audit, {"obligations": []}, {"declarations": []})

    def test_registering_an_admission_does_not_bypass_zero_admission_policy(self):
        audit = {"directAdmissions": ["AOCM.result"], "admissionDependent": ["AOCM.result"],
                 "declarations": ["AOCM.result"], "axioms": ["sorryAx"]}
        registry = {"obligations": [{"declaration": "AOCM.result"}]}
        with self.assertRaisesRegex(AssertionError, "no proof admissions"):
            validate_admissions(audit, registry, {"declarations": []})

    def test_custom_axiom_is_rejected(self):
        audit = {"directAdmissions": [], "admissionDependent": [],
                 "declarations": ["AOCM.result"], "axioms": ["AOCM.assumption"]}
        with self.assertRaises(AssertionError):
            validate_admissions(audit, {"obligations": []}, {"declarations": []})


class ProtectedBaselineTests(unittest.TestCase):
    def setUp(self):
        self.audit = {"directAdmissions": [], "admissionDependent": [],
                      "declarations": ["AOCM.result"], "axioms": ["propext"]}

    def test_proof_auxiliaries_may_disappear_without_removing_the_public_result(self):
        baseline = {"declarations": ["AOCM.result", "AOCM.result._proof_1",
                                     "AOCM.result._proof_1_2", "AOCM.result.match_1",
                                     "_private.AOCM.Basic.0.AOCM.helper"]}
        validate_admissions(self.audit, {"obligations": []}, baseline)

    def test_public_declaration_removal_is_still_rejected(self):
        with self.assertRaisesRegex(AssertionError, "public declarations were removed"):
            validate_admissions(self.audit, {"obligations": []},
                                {"declarations": ["AOCM.result", "AOCM.other_result"]})

    def test_ordinary_underscores_and_structure_api_remain_protected(self):
        names = ["AOCM.foo_bar", "AOCM.edge_match_iff", "AOCM.Structure.rec",
                 "AOCM.Structure.field", "AOCM.unknown_auxiliary"]
        self.assertEqual(protected_declarations(names), set(names))

    def test_only_recognized_internal_names_are_exempt(self):
        names = ["AOCM.x._aux_1_3", "AOCM.x._simp_1", "AOCM.x._abel_2",
                 "AOCM.x._sizeOf_1", "AOCM.x._sizeOf_inst", "AOCM.x._flat_ctor",
                 "AOCM.x._unsafe_rec", "_aux_AOCM_macroRules_1", "«_aux_AOCM_macroRules_1»"]
        self.assertEqual(protected_declarations(names), set())

    def test_trusted_base_is_enforced_even_if_working_baseline_drops_a_name(self):
        validate_admissions(self.audit, {"obligations": []}, {"declarations": []})
        with self.assertRaisesRegex(AssertionError, "public declarations were removed"):
            validate_admissions(self.audit, {"obligations": []},
                                {"declarations": ["AOCM.removed"]})

    def test_base_policy_uses_an_exact_commit_and_fixed_path(self):
        revision = "a" * 40
        with patch.object(checker.subprocess, "check_output", return_value=
                          b'{"declarations": ["AOCM.result"]}') as read:
            self.assertEqual(baseline_at_revision(Path("repository"), revision),
                             {"declarations": ["AOCM.result"]})
        read.assert_called_once_with(
            ["git", "show", f"{revision}:formalization/checked-baseline.json"],
            cwd=Path("repository"))

    def test_mutable_ref_is_not_accepted_as_trusted_base(self):
        with self.assertRaisesRegex(ValueError, "full commit"):
            baseline_at_revision(Path("repository"), "main")


class FreshAuditTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.lean = self.root / "formalization"
        (self.lean / "AOCM").mkdir(parents=True)
        (self.lean / "AOCM/Basic.lean").write_text("theorem result : True := by trivial\n")
        (self.lean / "deferred-proofs.json").write_text('{"obligations": []}')
        (self.lean / "checked-baseline.json").write_text('{"declarations": ["AOCM.result"]}')
        (self.lean / "lake-manifest.json").write_text(
            '{"packages": [{"name": "mathlib", "rev": "pinned"}]}')
        (self.lean / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        self.out = self.lean / "validation"
        self.audit = {"declarationsChecked": 1, "declarations": ["AOCM.result"],
                      "directAdmissions": [], "admissionDependent": [], "axioms": ["propext"]}

    def run_audit(self, *arguments, trusted_baseline=None):
        def run(command, **kwargs):
            if command == ["lake", "env", "lean", "AOCMChecks.lean"]:
                Path(kwargs["env"]["AOCM_AUDIT_DIRECTORY"], "axioms.json").write_text(
                    json.dumps(self.audit))
            return SimpleNamespace(returncode=0, stdout="", stderr="")

        with patch.multiple(checker, ROOT=self.root, LEAN=self.lean, OUT=self.out), \
                patch.object(checker, "source_hashes", return_value={"AOCM/Basic.lean": "hash"}), \
                patch.object(checker, "check_architecture", return_value={"modules": []}), \
                patch.object(checker.subprocess, "run", side_effect=run), \
                patch.object(checker.subprocess, "check_output", return_value="pinned\n"), \
                patch.object(checker, "baseline_at_revision", return_value=trusted_baseline) as base, \
                patch.object(checker, "compare_saved_reports") as compare, \
                patch("sys.argv", ["check_formalization.py", *arguments]):
            checker.main()
        compare.assert_not_called()
        return base

    def test_fresh_audit_needs_no_saved_reports(self):
        self.assertFalse(self.out.exists())
        base = self.run_audit()
        base.assert_not_called()
        self.assertEqual(json.loads((self.out / "last-run.json").read_text())["result"], "pass")
        self.assertEqual(json.loads((self.out / "axioms.json").read_text()), self.audit)

    def test_fresh_audit_checks_the_workflow_supplied_base(self):
        revision = "a" * 40
        base = self.run_audit("--baseline-ref", revision,
                              trusted_baseline={"declarations": ["AOCM.result"]})
        base.assert_called_once_with(self.root, revision)

    def test_weakened_working_baseline_cannot_hide_a_base_declaration_removal(self):
        (self.lean / "checked-baseline.json").write_text('{"declarations": []}')
        with self.assertRaisesRegex(AssertionError, "public declarations were removed"):
            self.run_audit("--baseline-ref", "a" * 40,
                           trusted_baseline={"declarations": ["AOCM.removed"]})
        self.assertFalse((self.out / "last-run.json").exists())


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
