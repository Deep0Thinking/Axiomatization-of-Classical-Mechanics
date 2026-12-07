"""Negative tests for dependency regressions that a successful Lean build can miss."""
import unittest
from check_lean_architecture import source_imports, validate_graph, validate_test_entry_points


class ModuleImportTests(unittest.TestCase):
    def test_module_visibility_and_phase_do_not_hide_dependencies(self):
        source = """module
public import AOCM.Kinematics.Basic
import all AOCM.Dynamics.Basic
public meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
"""
        self.assertEqual(source_imports(source), [
            "AOCM.Kinematics.Basic", "AOCM.Dynamics.Basic", "Lean.Elab.Command",
            "Lean.Util.CollectAxioms",
        ])

    def test_private_import_is_not_an_umbrella_export(self):
        self.assertEqual(source_imports(
            "public import AOCM.Kinematics.Basic\nimport AOCM.Dynamics.Basic\n",
            public_only=True), ["AOCM.Kinematics.Basic"])


class DependencyGuardTests(unittest.TestCase):
    def setUp(self):
        self.graph = {
            "AOCM.Kinematics.Basic": [],
            "AOCM.Dynamics.Basic": ["AOCM.Kinematics.Basic"],
            "AOCM.Applications.Oscillator.Basic": ["AOCM.Dynamics.Basic"],
        }
        self.policy = {
            "groups": {
                "Kinematics": ["Kinematics"],
                "Dynamics": ["Dynamics", "Kinematics"],
                "Applications": ["Applications", "Dynamics", "Kinematics"],
            },
            "isolatedModules": {"AOCM.Dynamics.Basic": ["Applications"]},
        }

    def check(self):
        return validate_graph(self.graph, self.policy, list(self.graph))

    def test_valid_graph(self):
        self.assertEqual(self.check()["AOCM.Dynamics.Basic"], {"AOCM.Kinematics.Basic"})

    def test_theory_must_not_import_applications(self):
        self.graph["AOCM.Dynamics.Basic"].append("AOCM.Applications.Oscillator.Basic")
        with self.assertRaisesRegex(ValueError, "Forbidden subject dependency"):
            self.check()

    def test_cycle(self):
        self.graph["AOCM.Dynamics.Other"] = ["AOCM.Dynamics.Basic"]
        self.graph["AOCM.Dynamics.Basic"].append("AOCM.Dynamics.Other")
        with self.assertRaisesRegex(ValueError, "Import cycle"):
            self.check()

    def test_stale_olean_does_not_mask_missing_source(self):
        self.graph["AOCM.Dynamics.Basic"].append("AOCM.Kinematics.Removed")
        with self.assertRaisesRegex(ValueError, "no source file"):
            self.check()

    def test_unexported_module(self):
        with self.assertRaisesRegex(ValueError, "Public import inventory"):
            validate_graph(self.graph, self.policy, list(self.graph)[:-1])

    def test_indirect_isolation_regression(self):
        self.policy["groups"]["Kinematics"].append("Applications")
        self.graph["AOCM.Applications.Oscillator.Basic"] = []
        self.graph["AOCM.Kinematics.Basic"].append("AOCM.Applications.Oscillator.Basic")
        with self.assertRaisesRegex(ValueError, "Isolation regression"):
            self.check()


class TestEntryPointGuardTests(unittest.TestCase):
    def setUp(self):
        self.modules = ["AOCMTest.Smoke", "AOCMTest.Hamiltonian"]
        self.exports = self.modules.copy()
        self.targets = ["AOCM", "AOCMTest", "AOCMChecks"]
        self.audit_imports = ["AOCM", "Lean.Util.CollectAxioms"]

    def check(self):
        validate_test_entry_points(self.modules, self.exports, self.targets, self.audit_imports)

    def test_valid_entry_points(self):
        self.check()

    def test_omitted_test_module(self):
        self.exports.pop()
        with self.assertRaisesRegex(ValueError, "Test import inventory"):
            self.check()

    def test_tests_missing_from_default_build(self):
        self.targets.remove("AOCMTest")
        with self.assertRaisesRegex(ValueError, "Default targets"):
            self.check()

    def test_audit_depends_on_tests(self):
        self.audit_imports.append("AOCMTest.Smoke")
        with self.assertRaisesRegex(ValueError, "must not depend"):
            self.check()

    def test_audit_does_not_import_library(self):
        self.audit_imports.remove("AOCM")
        with self.assertRaisesRegex(ValueError, "must import"):
            self.check()


if __name__ == "__main__":
    unittest.main()
