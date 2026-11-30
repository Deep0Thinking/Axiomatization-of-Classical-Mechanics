#!/usr/bin/env python3
"""Replay the AOCM library with its toolchain Comparator (trusted local sources)."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import sys
import tempfile

from check_formalization import source_hashes

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formalization"
PINS = {"lean": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"}
TOOLCHAIN = "leanprover/lean4:v4.35.0"
# The primitive constants that Comparator compares in addition to the claims.
PRIMITIVES = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat",
    "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam",
    "outParam", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
]
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def json_digest(value):
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def verify_tools():
    """Resolve every checker from the pinned compiler, never from a project dependency."""
    prefix = Path(subprocess.check_output(
        ["elan", "run", TOOLCHAIN, "lean", "--print-prefix"], text=True).strip())
    revision = subprocess.check_output(
        ["elan", "run", TOOLCHAIN, "lean", "--githash"], text=True).strip()
    require(revision == PINS["lean"], "Unexpected Lean compiler revision")
    binaries = {name: prefix / "bin" / name
                for name in ("lake", "lean", "leanexport", "leanchecker")}
    for name, path in binaries.items():
        require(path.is_file() and os.access(path, os.X_OK), f"Missing executable {name}: {path}")
    return binaries, {name: digest(path.read_bytes()) for name, path in binaries.items()}


def checked_sources():
    before = source_hashes()
    report = json.loads((LEAN / "validation/last-run.json").read_text())
    require(report["result"] == "pass", "Run the admission-free Lean audit first")
    require(report["sourceHashes"] == before, "The recorded Lean audit is stale")
    require(report["toolchain"] == TOOLCHAIN, "Unsupported project toolchain")
    require(not report["directAdmissions"] and not report["admissionDependent"],
            "The library contains proof admissions")
    require(set(report["axioms"]) <= set(AXIOMS), "Unexpected recorded axioms")
    audit = json.loads((LEAN / "validation/axioms.json").read_text())
    for key in ("declarationsChecked", "directAdmissions", "admissionDependent", "axioms"):
        require(audit[key] == report[key], f"Inconsistent axiom audit: {key}")
    for field, filename in (("admissionRegistrySHA256", "deferred-proofs.json"),
                            ("checkedBaselineSHA256", "checked-baseline.json")):
        require(report[field] == digest((LEAN / filename).read_bytes()),
                f"Stale admission/baseline record: {filename}")
    require(not json.loads((LEAN / "deferred-proofs.json").read_text())["obligations"],
            "Deferred proof registry is not empty")
    return before, audit


INVENTORY_LEAN = r'''module
import all AOCM
meta import Lean
open Lean Elab Command in
run_cmd do
  let env ← liftIO <| importModules #[{ module := `AOCM }] {}
    (level := .private)
  let mut entries : Array (String × String × String × Bool) := #[]
  for (name, info) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some index =>
        let source := env.header.moduleNames[index.toNat]!
        source == `AOCM || source.toString.startsWith "AOCM."
      | none => false
    if owned then
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      entries := entries.push (name.toString, name.toString (escape := false), kind, info.isUnsafe)
  let sortedEntries := entries.qsort (fun a b => a.1 < b.1)
  let rows := sortedEntries.map fun (name, wireName, kind, isUnsafe) => Json.mkObj [
    ("name", toJson name), ("wireName", toJson wireName),
    ("kind", toJson kind), ("unsafe", toJson isUnsafe)]
  let some output ← liftIO <| IO.getEnv "AOCM_COMPARATOR_INVENTORY"
    | throwError "Missing inventory destination"
  liftIO <| IO.FS.writeFile output (Json.arr rows).pretty
'''


def select_targets(inventory, audit_names):
    names = [r["name"] for r in inventory]
    require(len(names) == len(set(names)), "Duplicate compiled inventory entry")
    require(set(names) == set(audit_names), "Compiled inventory differs from the recorded audit")
    require(not any(r["unsafe"] for r in inventory), "Unsafe AOCM declaration in inventory")
    require(not any(r["kind"] == "axiom" for r in inventory), "AOCM-specific axiom in inventory")
    export_name_map(inventory)
    targets = sorted(({k: r[k] for k in ("name", "kind", "unsafe")}
                      for r in inventory if r["kind"] in ("theorem", "definition")),
                     key=lambda row: row["name"])
    require(any(r["kind"] == "theorem" for r in targets), "No theorem targets")
    return targets


def export_name_map(inventory):
    """Match raw exporter names to Lean's own canonical spelling, without guessing escapes."""
    names = {r["wireName"]: r["name"] for r in inventory}
    require(len(names) == len(inventory), "Ambiguous unescaped declaration names")
    return names


def canonical_export_names(raw_names, names):
    require(set(raw_names) <= names.keys(), "Exported AOCM name is absent from the compiled inventory")
    return {names[name] for name in raw_names}


def target_batches(targets, batch_size, max_argument_bytes=90000):
    batches, current, size = [], [], 0
    for row in targets:
        needed = len(row["name"].encode()) + 1
        require(needed <= max_argument_bytes, "A declaration name exceeds the argument limit")
        if current and (len(current) >= batch_size or size + needed > max_argument_bytes):
            batches.append(current)
            current, size = [], 0
        current.append(row)
        size += needed
    if current:
        batches.append(current)
    return batches


def run_logged(command, cwd, environment, log, timeout):
    with log.open("w") as stream:
        process = subprocess.Popen(command, cwd=cwd, env=environment, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            result = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise ValueError(f"Command timed out; inspect {log}")
    require(result == 0, f"Command failed ({result}); inspect {log}")
    return log.read_text()


def require_success(output):
    lines = set(output.splitlines())
    require("Lean default kernel accepts the solution" in lines,
            "Comparator did not report successful kernel replay")
    require("Your solution is okay!" in lines, "Comparator did not report success")


class ExportInventory:
    """Read the pinned NDJSON format without retaining exported expressions."""
    def __init__(self, project_names=()):
        self.project_names = set(project_names)
        self.names = {0: ""}
        self.declarations = set()
        self.aocm = set()
        self.metadata = None

    def accept(self, row):
        if "in" in row:
            part = row.get("str", row.get("num"))
            require(part is not None, "Unknown exporter name encoding")
            parent = self.names[part["pre"]]
            component = part.get("str", str(part.get("i")))
            self.names[row["in"]] = (parent + "." if parent else "") + component
        elif "meta" in row:
            self.metadata = row["meta"]
        else:
            declarations = []
            for kind in ("axiom", "def", "opaque", "thm", "quot"):
                if kind in row:
                    declarations.append(row[kind])
            if "inductive" in row:
                for kind in ("types", "ctors", "recs"):
                    declarations.extend(row["inductive"][kind])
            for declaration in declarations:
                name = self.names[declaration["name"]]
                self.declarations.add(declaration["name"])
                if (name in self.project_names or name.startswith("AOCM.")
                        or name.startswith("_private.AOCM.")):
                    self.aocm.add(name)


def inspect_export(path, project_names=()):
    """Account for the exact export replayed by Comparator, without retaining expressions."""
    inventory, hasher = ExportInventory(project_names), hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            hasher.update(line)
            inventory.accept(json.loads(line))
    require(inventory.metadata is not None, "Exporter metadata is missing")
    return {"sha256": hasher.hexdigest(), "declarations": len(inventory.declarations),
            "aocmDeclarations": sorted(inventory.aocm), "metadata": inventory.metadata}


def check_record():
    """Validate the saved result against current inputs; do not rerun Comparator."""
    before, audit = checked_sources()
    record = json.loads((LEAN / "validation/comparator.json").read_text())
    require(record["result"] == "pass", "Comparator result is not a pass")
    require(record["mode"] == "trusted-local-unsandboxed", "Unexpected validation mode")
    require(record["statementComparison"] == "same-module; not independent",
            "Statement-comparison scope has changed")
    require(record["sourceHashes"] == before, "Comparator record has stale Lean sources")
    require(record["validatorSHA256"] == digest(Path(__file__).read_bytes()),
            "Comparator record has a stale validator")
    require(record["toolRevisions"] == PINS and record["toolchain"] == TOOLCHAIN,
            "Comparator record has different tool pins")
    require(record["permittedAxioms"] == AXIOMS and record["externalKernels"] == [],
            "Unexpected recorded trust settings")
    targets = record["targets"]
    require(targets and record["targetInventorySHA256"] == json_digest(targets),
            "Target inventory hash mismatch")
    require(all(r["kind"] in ("theorem", "definition") and not r["unsafe"] for r in targets),
            "Invalid target kinds or safety")
    names = [r["name"] for r in targets]
    known = set(audit["declarations"])
    require(len(names) == len(set(names)) and set(names) <= known, "Invalid target names")
    counts = dict(Counter(r["kind"] for r in targets))
    require(counts == record["targetCounts"] and counts.get("theorem", 0) > 0,
            "Target counts mismatch")
    compiled = record["compiledDeclarationCounts"]
    require(sum(compiled.values()) == len(known) == record["compiledDeclarations"],
            "Compiled inventory count mismatch")
    require(all(compiled.get(k, 0) == counts.get(k, 0) for k in ("theorem", "definition")),
            "Not all theorem and ordinary-definition targets were checked")
    omitted = record["notReplayedAOCMDeclarations"]
    require(len(omitted) == len(set(omitted)) and set(omitted) <= known,
            "Invalid omitted-declaration inventory")
    replayed = known - set(omitted)
    require(set(names) <= replayed and len(replayed) == record["replayedAOCMDeclarations"],
            "Explicit targets are missing from the replayed closure")
    require(record["replayedAOCMInventorySHA256"] == json_digest(sorted(replayed)),
            "Replayed inventory hash mismatch")
    require(record["batches"] and sum(b["targets"] for b in record["batches"]) == len(targets),
            "Batch coverage does not match the target inventory")
    print(f"PASS: saved Comparator record matches current sources ({len(names)} targets; "
          f"{len(replayed)}/{len(known)} AOCM declarations replayed).")
    print("This checks record freshness; it does not rerun Comparator.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-record", action="store_true",
                        help="Check saved result freshness without executing Lean or Comparator")
    parser.add_argument("--trusted-local", action="store_true",
                        help="Acknowledge reviewed local sources; this macOS-compatible run disables process isolation")
    parser.add_argument("--batch-size", type=int, default=200,
                        help="Maximum theorem/definition targets per replay (default: 200)")
    parser.add_argument("--timeout", type=int, default=3600,
                        help="Seconds allowed per inventory/comparison command")
    args = parser.parse_args()
    if args.check_record:
        check_record()
        return
    if not args.trusted_local:
        parser.error("--trusted-local is required: this workflow executes reviewed sources without isolation")
    if args.batch_size <= 0 or args.timeout <= 0:
        parser.error("--batch-size and --timeout must be positive")
    binaries, binary_hashes = verify_tools()
    before, audit = checked_sources()
    script_hash = digest(Path(__file__).read_bytes())
    work_parent = ROOT / "tmp/comparator-review"
    work_parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=work_parent))
    environment = os.environ.copy()
    run_logged([str(binaries["lake"]), "build", "AOCM"], LEAN, environment,
               work / "build.log", args.timeout)
    inventory_path = work / "inventory.json"
    inventory_source = work / "Inventory.lean"
    inventory_source.write_text(INVENTORY_LEAN)
    environment["AOCM_COMPARATOR_INVENTORY"] = str(inventory_path)
    run_logged([str(binaries["lake"]), "env", str(binaries["lean"]), str(inventory_source)], LEAN, environment,
               work / "inventory.log", args.timeout)
    inventory = json.loads(inventory_path.read_text())
    targets = select_targets(inventory, audit["declarations"])
    names = export_name_map(inventory)
    batches = target_batches(targets, args.batch_size)
    all_exported, records = set(), []
    for index, batch in enumerate(batches, 1):
        batch_dir = work / f"batch-{index:03d}"
        batch_dir.mkdir()
        config = {"challenge_module": "AOCM", "solution_module": "AOCM",
                  "theorem_names": [r["name"] for r in batch if r["kind"] == "theorem"],
                  "definition_names": [r["name"] for r in batch if r["kind"] == "definition"],
                  "permitted_axioms": AXIOMS}
        config_path = batch_dir / "config.json"
        config_path.write_text(json.dumps(config, indent=2) + "\n")
        export_path = batch_dir / "library.ndjson"
        export_targets = list(dict.fromkeys(PRIMITIVES + AXIOMS + [r["name"] for r in batch]))
        print(f"Comparator batch {index}/{len(batches)}: {len(batch)} targets", flush=True)
        with export_path.open("wb") as output, (batch_dir / "export.log").open("wb") as errors:
            process = subprocess.Popen(
                [str(binaries["lake"]), "env", str(binaries["leanexport"]), "AOCM", "--", *export_targets],
                cwd=LEAN, env=environment, stdout=output, stderr=errors, start_new_session=True)
            try:
                result = process.wait(timeout=args.timeout)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise ValueError(f"Export timed out; inspect {batch_dir / 'export.log'}")
        require(result == 0, f"Export failed; inspect {batch_dir / 'export.log'}")
        exported = inspect_export(export_path, names)
        log = batch_dir / "comparator.log"
        output = run_logged([str(binaries["lake"]), "comparator", "--config", str(config_path),
                             "--challenge-from-export", str(export_path),
                             "--solution-from-export", str(export_path),
                             "--inadvisably-no-sandbox"], LEAN, environment, log, args.timeout)
        require_success(output)
        expected = {r["name"] for r in batch}
        canonical_names = canonical_export_names(exported["aocmDeclarations"], names)
        require(expected <= canonical_names, "An explicit target was not exported")
        all_exported.update(canonical_names)
        records.append({"targets": len(batch), "configSHA256": digest(config_path.read_bytes()),
                        "logSHA256": digest(log.read_bytes()), "exportSHA256": exported["sha256"],
                        "exportedDeclarations": exported["declarations"],
                        "exportedAOCMDeclarations": len(canonical_names),
                        "exportMetadata": exported["metadata"]})
        export_path.unlink()  # The hash and exact inventory remain in the reviewed record.
    require(source_hashes() == before, "Lean sources changed during Comparator validation")
    require(verify_tools()[1] == binary_hashes, "Comparator tools changed during validation")
    require(digest(Path(__file__).read_bytes()) == script_hash, "Validator changed during validation")
    require(checked_sources()[0] == before, "Lean audit changed during validation")
    known = set(audit["declarations"])
    require(all_exported <= known, "Export contains AOCM declarations absent from the audited inventory")
    report = {
        "checkedAtUTC": datetime.now(timezone.utc).isoformat(), "result": "pass",
        "mode": "trusted-local-unsandboxed", "statementComparison": "same-module; not independent",
        "scope": "Pinned Comparator exports the reviewed AOCM snapshot, checks permitted axiom dependencies, and replays exported declarations into a fresh Lean kernel. This does not independently verify manuscript correspondence or protect against hostile build code.",
        "toolchain": TOOLCHAIN, "toolRevisions": PINS, "toolBinarySHA256": binary_hashes,
        "validatorSHA256": script_hash, "sourceHashes": before, "permittedAxioms": AXIOMS,
        "externalKernels": [], "compiledInventorySHA256": json_digest(inventory),
        "targetInventorySHA256": json_digest(targets), "targets": targets,
        "targetCounts": dict(Counter(r["kind"] for r in targets)),
        "compiledDeclarationCounts": dict(Counter(r["kind"] for r in inventory)),
        "compiledDeclarations": len(known), "replayedAOCMDeclarations": len(all_exported),
        "replayedAOCMInventorySHA256": json_digest(sorted(all_exported)),
        "notReplayedAOCMDeclarations": sorted(known - all_exported), "batches": records,
    }
    destination = LEAN / "validation/comparator.json"
    with tempfile.NamedTemporaryFile(mode="w", dir=destination.parent, prefix=".comparator-",
                                     suffix=".tmp", delete=False) as temporary:
        json.dump(report, temporary, indent=2)
        temporary.write("\n")
        temporary_path = Path(temporary.name)
    os.replace(temporary_path, destination)
    print(f"PASS: {len(targets)} explicit targets; {len(all_exported)}/{len(known)} AOCM declarations replayed.")
    print(f"Trusted-source run without process isolation; logs: {work}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError, KeyError, json.JSONDecodeError) as error:
        raise SystemExit(f"Comparator validation failed: {error}")
