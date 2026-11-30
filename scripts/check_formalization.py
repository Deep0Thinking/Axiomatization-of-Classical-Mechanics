#!/usr/bin/env python3
"""Build and audit Lean; record the result, or verify saved reports with --check."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
from check_lean_architecture import check_architecture

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formalization"
OUT = LEAN / "validation"


def compare_saved_reports(report, audit, architecture, saved):
    """Ignore only the audit timestamp, never sources, hypotheses' artifacts or trust data."""
    expected = {k: v for k, v in saved["last-run.json"].items() if k != "checkedAtUTC"}
    actual = {k: v for k, v in report.items() if k != "checkedAtUTC"}
    assert actual == expected, "Saved Lean validation is stale; regenerate and review it"
    assert audit == saved["axioms.json"], "Saved axiom audit differs from the fresh audit"
    assert architecture == saved["architecture.json"], "Saved Lean architecture is stale"


def source_hashes():
    files = sorted((LEAN / "AOCM").rglob("*.lean"))
    files += sorted((LEAN / "AOCMTest").rglob("*.lean"))
    files += [LEAN / p for p in (
        "AOCM.lean", "AOCMTest.lean", "AOCMChecks.lean",
        "architecture.json", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain")]
    return {str(p.relative_to(LEAN)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def validate_admissions(audit, registry, baseline):
    """Only named, registered proof holes are allowed; checked work cannot regress."""
    direct = set(audit["directAdmissions"])
    dependent = set(audit["admissionDependent"])
    entries = registry["obligations"]
    registered = {entry["declaration"] for entry in entries}
    assert len(registered) == len(entries), "Duplicate deferred-proof entry"
    assert direct == registered, f"Admission registry mismatch: {direct ^ registered}"
    assert direct <= dependent <= set(audit["declarations"])
    assert bool(direct) == bool(dependent), (
        "Admission dependencies without a visible registered proof hole; inspect imported proof bodies")
    assert not dependent.intersection(baseline["declarations"]), "Previously checked declarations now depend on an admission"
    assert set(baseline["declarations"]) <= set(audit["declarations"]), "Previously checked declarations were removed"
    for entry in entries:
        assert entry["paperBlocks"] and entry["reason"] and entry["remainingWork"]
        assert (LEAN / entry["file"]).is_file(), entry["file"]
    assert set(audit["axioms"]) <= {"propext", "Classical.choice", "Quot.sound", "sorryAx"}
    assert ("sorryAx" in audit["axioms"]) == bool(dependent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="rebuild and compare saved reports without modifying them")
    parser.add_argument("--timeout", type=int, default=3600,
                        help="timeout in seconds for each Lean command (default: 3600)")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    out = ROOT / "tmp/formalization-check" if args.check else OUT
    out.mkdir(parents=True, exist_ok=True)
    saved = {name: json.loads((OUT / name).read_text()) for name in
             ("last-run.json", "axioms.json", "architecture.json")} if args.check else None
    run_env = os.environ.copy()
    run_env["AOCM_AUDIT_DIRECTORY"] = str(out)
    architecture = check_architecture()
    (out / "architecture.json").write_text(json.dumps(architecture, indent=2) + "\n")
    before = source_hashes()
    for path in before:
        if path.endswith(".lean"):
            text = (LEAN / path).read_text()
            text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
            text = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
            assert not re.search(r"\b(admit|axiom|native_decide)\b", text), path
            if path != "AOCMChecks.lean":
                assert not re.search(r"\bsorryAx\b", text), path
            if path == "AOCMTest.lean" or path.startswith("AOCMTest/"):
                # Tests are intentionally outside the library axiom inventory;
                # a proof hole must not silently discharge a statement contract.
                assert not re.search(r"\bsorry\b", text), path
    for command, log in [(["lake", "build"], "build.log"),
                         (["lake", "env", "lean", "AOCMChecks.lean"], "trust-audit.log")]:
        result = subprocess.run(command, cwd=LEAN, text=True, capture_output=True,
                                timeout=args.timeout, env=run_env)
        output = result.stdout + result.stderr
        (out / log).write_text(output)
        if result.returncode:
            raise SystemExit(f"{' '.join(command)} failed. See {out / log}\n{output}")
        for line in output.splitlines():
            if re.search(r"\bwarning:", line, flags=re.I) and not re.search(r"declaration uses [`']sorry[`']", line):
                raise SystemExit(f"Build warning requires review: {out / log}\n{line}")
    assert before == source_hashes(), "Sources changed during validation"
    audit = json.loads((out / "axioms.json").read_text())
    assert audit["declarationsChecked"] == len(audit["declarations"]) > 0
    registry_path = LEAN / "deferred-proofs.json"
    baseline_path = LEAN / "checked-baseline.json"
    validate_admissions(audit, json.loads(registry_path.read_text()), json.loads(baseline_path.read_text()))
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                    cwd=LEAN / ".lake/packages/mathlib", text=True).strip()
    assert pin == actual, "Installed mathlib differs from the manifest"
    report = {
        "checkedAtUTC": datetime.now(timezone.utc).isoformat(),
        "result": "pass-with-admissions" if audit["directAdmissions"] else "pass", "sourceHashes": before,
        "toolchain": (LEAN / "lean-toolchain").read_text().strip(), "mathlibRevision": pin,
        "declarationsChecked": audit["declarationsChecked"], "axioms": audit["axioms"],
        "directAdmissions": audit["directAdmissions"],
        "admissionDependent": audit["admissionDependent"],
        "admissionRegistrySHA256": hashlib.sha256(registry_path.read_bytes()).hexdigest(),
        "checkedBaselineSHA256": hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
        "scope": "Compilation and dependency audit; admitted and admission-dependent declarations are not proved. Paper correspondence is reviewed separately.",
    }
    (out / "last-run.json").write_text(json.dumps(report, indent=2) + "\n")
    if saved is not None:
        compare_saved_reports(report, audit, architecture, saved)
    print(f"PASS: {report['declarationsChecked']} declarations; {len(audit['directAdmissions'])} registered admissions; "
          f"{len(audit['admissionDependent'])} admission-dependent declarations; no unapproved axioms.")
    if args.check:
        print("Saved source hashes, architecture and axiom reports match the fresh checks.")


if __name__ == "__main__":
    main()
