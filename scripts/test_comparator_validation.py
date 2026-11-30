"""Tests for Comparator target coverage, export accounting and success gates."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import unittest

import check_comparator as comparator


class TargetTests(unittest.TestCase):
    def setUp(self):
        self.inventory = [
            {"name": "AOCM.a", "kind": "theorem", "unsafe": False},
            {"name": "AOCM.b", "kind": "definition", "unsafe": False},
            {"name": "AOCM.C", "kind": "inductive", "unsafe": False},
        ]
        for row in self.inventory:
            row["wireName"] = row["name"]
        self.names = [r["name"] for r in self.inventory]

    def test_supported_targets_and_indirect_types_are_distinguished(self):
        result = comparator.select_targets(self.inventory, self.names)
        self.assertEqual([r["name"] for r in result], ["AOCM.a", "AOCM.b"])

    def test_missing_compiled_declaration_fails(self):
        with self.assertRaisesRegex(ValueError, "differs"):
            comparator.select_targets(self.inventory, self.names + ["AOCM.missing"])

    def test_duplicate_inventory_fails(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            comparator.select_targets(self.inventory + [self.inventory[0]], self.names)

    def test_unsafe_declaration_fails(self):
        self.inventory[0]["unsafe"] = True
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            comparator.select_targets(self.inventory, self.names)

    def test_custom_axiom_fails(self):
        self.inventory[1]["kind"] = "axiom"
        with self.assertRaisesRegex(ValueError, "axiom"):
            comparator.select_targets(self.inventory, self.names)

    def test_batches_preserve_every_target_exactly_once(self):
        targets = self.inventory * 3
        batches = comparator.target_batches(targets, 2)
        self.assertEqual([item for batch in batches for item in batch], targets)
        self.assertTrue(all(len(batch) <= 2 for batch in batches))

    def test_batches_respect_utf8_argument_limit(self):
        targets = [{"name": "AOCM." + "α" * 3}, {"name": "AOCM.b"}]
        self.assertEqual(len(comparator.target_batches(targets, 10, 14)), 2)


class ExportTests(unittest.TestCase):
    def test_inductive_package_counts_each_exported_declaration(self):
        inventory = comparator.ExportInventory()
        for row in [
            {"meta": {"format": {"version": "3.1.0"}}},
            {"in": 1, "str": {"pre": 0, "str": "AOCM"}},
            {"in": 2, "str": {"pre": 1, "str": "T"}},
            {"in": 3, "str": {"pre": 2, "str": "mk"}},
            {"in": 4, "str": {"pre": 2, "str": "rec"}},
            {"inductive": {"types": [{"name": 2}], "ctors": [{"name": 3}],
                           "recs": [{"name": 4}]}},
        ]:
            inventory.accept(row)
        self.assertEqual(inventory.aocm, {"AOCM.T", "AOCM.T.mk", "AOCM.T.rec"})
        self.assertEqual(len(inventory.declarations), 3)

    def test_escaped_notation_and_macro_names_use_lean_spelling(self):
        raw_names = ["AOCM.term_⤇_", "AOCM._aux_AOCM_Evolution_MotionSpecification___macroRules_AOCM_term_⤇__1"]
        rows = [{"wireName": raw, "name": "AOCM.«" + raw.removeprefix("AOCM.") + "»"}
                for raw in raw_names]
        canonical = comparator.canonical_export_names(raw_names, comparator.export_name_map(rows))
        self.assertEqual(canonical, {row["name"] for row in rows})

    def test_unescaped_name_collision_fails(self):
        rows = [{"wireName": "AOCM.a.b", "name": "AOCM.a.b"},
                {"wireName": "AOCM.a.b", "name": "AOCM.«a.b»"}]
        with self.assertRaisesRegex(ValueError, "Ambiguous"):
            comparator.export_name_map(rows)

    def test_unrecognized_exported_name_fails(self):
        with self.assertRaisesRegex(ValueError, "absent"):
            comparator.canonical_export_names(["AOCM.unknown"], {"AOCM.a": "AOCM.a"})

    def test_source_owned_private_and_global_names_are_counted(self):
        owned = {"_private.AOCM.Test.0.helper", "GlobalMechanicalHelper"}
        inventory = comparator.ExportInventory(owned)
        for index, name in enumerate(sorted(owned) + ["Mathlib.helper"], 1):
            inventory.accept({"in": index, "str": {"pre": 0, "str": name}})
            inventory.accept({"def": {"name": index}})
        self.assertEqual(inventory.aocm, owned)
        self.assertEqual(len(inventory.declarations), 3)

    def test_unknown_private_aocm_export_cannot_disappear(self):
        inventory = comparator.ExportInventory()
        inventory.accept({"in": 1, "str": {"pre": 0, "str": "_private.AOCM.Test.0.helper"}})
        inventory.accept({"thm": {"name": 1}})
        with self.assertRaisesRegex(ValueError, "absent"):
            comparator.canonical_export_names(inventory.aocm, {})

    def test_unknown_name_reference_fails(self):
        with self.assertRaises(KeyError):
            comparator.ExportInventory().accept({"thm": {"name": 99}})

    def test_success_requires_both_exact_markers(self):
        complete = "Lean default kernel accepts the solution\nYour solution is okay!\n"
        comparator.require_success(complete)
        for output in ["", "Your solution is okay!\n",
                       "Lean default kernel accepts the solution\n",
                       "quoted: " + complete]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                comparator.require_success(output)


class FreshnessTests(unittest.TestCase):
    def setUp(self):
        self.targets = [{"name": "AOCM.result", "kind": "theorem", "unsafe": False}]
        self.source = {"AOCM.lean": "source-hash"}
        self.audit = {"declarations": ["AOCM.result", "AOCM.Type"]}
        self.record = {
            "result": "pass", "mode": "trusted-local-unsandboxed",
            "statementComparison": "same-module; not independent",
            "sourceHashes": self.source,
            "validatorSHA256": comparator.digest(Path(comparator.__file__).read_bytes()),
            "toolRevisions": comparator.PINS, "toolchain": comparator.TOOLCHAIN,
            "permittedAxioms": comparator.AXIOMS, "externalKernels": [],
            "targets": self.targets, "targetInventorySHA256": comparator.json_digest(self.targets),
            "targetCounts": {"theorem": 1},
            "compiledDeclarationCounts": {"theorem": 1, "inductive": 1},
            "compiledDeclarations": 2, "notReplayedAOCMDeclarations": [],
            "replayedAOCMDeclarations": 2,
            "replayedAOCMInventorySHA256": comparator.json_digest(sorted(self.audit["declarations"])),
            "batches": [{"targets": 1}],
        }

    def check(self, record):
        with TemporaryDirectory() as directory:
            lean = Path(directory)
            (lean / "validation").mkdir()
            (lean / "validation/comparator.json").write_text(json.dumps(record))
            with patch.object(comparator, "LEAN", lean), \
                    patch.object(comparator, "checked_sources", return_value=(self.source, self.audit)):
                comparator.check_record()

    def test_valid_record_is_current(self):
        self.check(self.record)

    def test_stale_source_validator_or_pins_fail(self):
        for field in ["sourceHashes", "validatorSHA256", "toolRevisions"]:
            record = deepcopy(self.record)
            record[field] = "changed"
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(record)

    def test_missing_explicit_target_in_replay_fails(self):
        self.record["notReplayedAOCMDeclarations"] = ["AOCM.result"]
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check(self.record)

    def test_incomplete_batch_coverage_fails(self):
        self.record["batches"][0]["targets"] = 0
        with self.assertRaisesRegex(ValueError, "Batch coverage"):
            self.check(self.record)


if __name__ == "__main__":
    unittest.main()
