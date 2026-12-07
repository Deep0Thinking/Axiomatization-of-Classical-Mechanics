#!/usr/bin/env python3
"""Prepare a source-only Palomar snapshot without creating or changing Git refs.

Only the explicit allowlist is copied. Audit records are deliberately omitted;
run the checks in the staging tree before committing it to the existing repo.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

import yaml

ROOT = Path(__file__).resolve().parents[1]
FILES = (
    "LICENSE",
    "formalization/AOCM.lean", "formalization/AOCMTest.lean", "formalization/AOCMChecks.lean",
    "formalization/lakefile.toml", "formalization/lake-manifest.json", "formalization/lean-toolchain",
    "formalization/architecture.json", "formalization/checked-baseline.json",
    "formalization/deferred-proofs.json", "formalization/formalization.yaml",
    "formalization/Palomar/Challenge.lean", "formalization/Palomar/Solution.lean",
    "formalization/Palomar/comparator.json",
    "scripts/check_formalization.py", "scripts/check_lean_architecture.py",
    "scripts/check_comparator.py", "scripts/check_palomar.py",
    "scripts/test_lean_architecture.py", "scripts/test_comparator_validation.py",
    "scripts/test_palomar_validation.py",
)
PATTERNS = ("formalization/AOCM/**/*.lean", "formalization/AOCMTest/**/*.lean")
GENERATED = ("README.md", ".gitignore", "requirements.txt")
REPORTS = tuple(f"formalization/validation/{name}.json" for name in
                ("last-run", "axioms", "architecture", "comparator", "palomar"))
README = """# AOCM

This source snapshot prepares a Euclidean natural-mechanics correspondence for
[Palomar](https://palomar-registry.org/). It contains the Lean library and its
applications, interface tests, independent statements and proofs, and verification tools.

The [manuscript](https://hexagonmath.org/2611.01453v1) contains the general
framework. The selected statements specialize Theorem 10.30 to finite-dimensional
Euclidean space, a positive constant scalar mass and a smooth time-dependent
potential on the full domain. They establish the correspondence between Newton's
equation, stationary action and Hamilton's equations, including reconstruction.
They do not independently check every result of the manuscript.

The [project website](https://deep0thinking.github.io/Axiomatization-of-Classical-Mechanics/)
and documentation follow the main project. This snapshot pins its own Lean and
Mathlib versions and omits documentation-generation dependencies.

## Build and check

Install elan and Python 3.11+, then run:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
cd formalization
lake exe cache get
lake build
lake build Palomar.Challenge Palomar.Solution
cd ..
.venv/bin/python scripts/test_lean_architecture.py
.venv/bin/python scripts/test_comparator_validation.py
.venv/bin/python scripts/test_palomar_validation.py
.venv/bin/python scripts/check_formalization.py
.venv/bin/python scripts/check_comparator.py --trusted-local
```

Deliberate statement holes occur only in `Palomar.Challenge`. The library and
`Palomar.Solution` must contain no proof admissions. The full-library replay
compares one AOCM snapshot with itself; the separate Palomar comparison below
compares independently stated Challenge and Solution declarations.

```sh
git clone https://github.com/PalomarRegistry/PalomarSubmission.git tmp/PalomarSubmission
git -C tmp/PalomarSubmission checkout --detach 351a8fde2398f75215fc3e4ada37061d0ef4f151
.venv/bin/python scripts/check_palomar.py --policy-dir tmp/PalomarSubmission
.venv/bin/python scripts/check_palomar.py --policy-dir tmp/PalomarSubmission --run
```

The independent check requires Lean and NanoDa acceptance. On systems without
Linux's bubblewrap, add `--trusted-local` only for reviewed local sources. Such
a run does not reproduce Palomar's isolated intake or editorial review.
Successful checks write reports to `formalization/validation/`; `--check-record`
checks the freshness of each Comparator record without rerunning its proof checks.

To also run con-ron on the exact Solution export checked by Comparator, add
`--trusted-local --con-ron` to the `--run` command. The mandatory Lean and NanoDa
checks must pass first. A recognized support/capacity decline is recorded as a
decline, never as acceptance; rejection or an unrecognized error fails the check.

For registration, select project `formalization`, metadata
`formalization/formalization.yaml` and configuration
`formalization/Palomar/comparator.json` at a public, immutable commit. Preparation
and local verification do not constitute registration.

Software is licensed under Apache-2.0. The linked manuscript is CC BY 4.0.
See `formalization/formalization.yaml` for provenance and review status.
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def selected_files(root):
    paths = set(FILES)
    for pattern in PATTERNS:
        matches = [p.relative_to(root).as_posix() for p in root.glob(pattern)]
        require(matches, f"No source files match {pattern}")
        paths.update(matches)
    for name in paths:
        path = root / name
        require(path.is_file() and not path.is_symlink(), f"Missing or non-regular source: {name}")
        require(not any(parent.is_symlink() for parent in path.parents if parent != root.parent),
                f"Source path passes through a symlink: {name}")
    return sorted(paths)


def fingerprints(root, names):
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in names}


def prepare(root, output):
    names = selected_files(root)
    before = fingerprints(root, names)
    output = output.absolute()
    require(not output.is_symlink(), "Destination must not be a symlink")
    resolved = output.resolve()
    if resolved.is_relative_to(root):
        require(resolved.is_relative_to(root / "tmp"), "Stage inside tmp/ or outside the source checkout")
    require(not output.exists() or (output.is_dir() and not any(output.iterdir())),
            "Destination must be absent or empty; existing work is never deleted")
    output.mkdir(parents=True, exist_ok=True)
    for name in names:
        destination = output / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root / name, destination)
    metadata = output / "formalization/formalization.yaml"
    data = yaml.safe_load(metadata.read_text())
    data.get("alignment", {}).pop("paper_map", None)
    for source in data.get("sources", []):
        if source.get("id") == "https://hexagonmath.org/2611.01453v1":
            source["note"] = (
                "The manuscript is hosted on Hexagon; its sources and the complete project "
                "are maintained on the repository's main branch. This source-only snapshot "
                "formalizes a Euclidean, constant scalar-mass specialization of an established "
                "mechanical correspondence. It does not claim its mathematical discovery."
            )
    notes = data.get("automation", {}).get("notes", "")
    data["automation"]["notes"] = notes.replace(
        "The software is Apache-2.0; the manuscript is CC BY 4.0, as specified in "
        "the repository's LICENSES.md.",
        "The software is Apache-2.0; the linked manuscript is CC BY 4.0."
    )
    metadata.write_text(yaml.safe_dump(data, sort_keys=False, allow_unicode=True, width=96))
    requirements = (root / "requirements.txt").read_text()
    dependency = re.findall(r"^PyYAML==[^\s#]+$", requirements, re.M)
    require(len(dependency) == 1, "Expected one pinned PyYAML requirement")
    (output / "requirements.txt").write_text(dependency[0] + "\n")
    (output / ".gitignore").write_text(".lake/\n.venv/\ntmp/\n__pycache__/\n*.pyc\n*.log\n")
    (output / "README.md").write_text(README)
    (output / "formalization/validation").mkdir()
    require(fingerprints(root, names) == before, "Source changed while preparing snapshot; discard this staging tree")
    expected = set(names) | set(GENERATED)
    actual = {p.relative_to(output).as_posix() for p in output.rglob("*") if p.is_file()}
    require(actual == expected, "Unexpected file in prepared snapshot")
    print(f"Prepared {len(actual)} source files; no Git refs or remote repositories changed.")
    print("No audit reports were copied. Rebuild and regenerate verification in this staging tree.")


def verify_commit(repository, snapshot, commit, names):
    """Compare the complete immutable Git tree, not just the proof-input hashes."""
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Supply a full immutable commit ID")
    resolved = subprocess.check_output(
        ["git", "rev-parse", "--verify", commit + "^{commit}"], cwd=repository, text=True).strip()
    require(resolved == commit, "The supplied ID must identify a commit directly")
    entries = subprocess.check_output(
        ["git", "ls-tree", "--full-tree", "-rz", commit], cwd=repository).split(b"\0")
    tree = {}
    for entry in entries:
        if not entry:
            continue
        attributes, name = entry.split(b"\t", 1)
        mode, kind, oid = attributes.decode("ascii").split()
        name = name.decode("utf-8")
        require(kind == "blob" and mode in {"100644", "100755"},
                f"Committed entry is not a regular source file: {name}")
        tree[name] = (mode, oid)
    require(set(tree) == set(names),
            f"Commit file set differs from the reviewed allowlist: {sorted(set(tree) ^ set(names))}")
    for name in names:
        path = snapshot / name
        require(path.is_file() and not path.is_symlink(), f"Missing or non-regular staged file: {name}")
        mode = "100755" if path.stat().st_mode & 0o111 else "100644"
        oid = subprocess.check_output(
            ["git", "hash-object", "--no-filters", "--stdin"], input=path.read_bytes(),
            cwd=repository).decode("ascii").strip()
        require(tree[name] == (mode, oid), f"Committed bytes or mode differ from staging: {name}")


def verify_snapshot(repository, snapshot, commit):
    """Read-only release check; build outputs and logs are never part of the allowed tree."""
    snapshot = snapshot.resolve(strict=True)
    names = sorted(set(selected_files(snapshot)) | set(GENERATED) | set(REPORTS))
    for name in names:
        path = snapshot / name
        require(path.is_file() and not path.is_symlink(), f"Missing or non-regular staged file: {name}")
        require(not any(parent.is_symlink() for parent in path.parents if parent != snapshot.parent),
                f"Staged path passes through a symlink: {name}")
    before = fingerprints(snapshot, names)
    # These checks validate recorded inputs and trust settings without rerunning proofs.
    for script in ("check_comparator.py", "check_palomar.py"):
        subprocess.run([sys.executable, str(snapshot / "scripts" / script), "--check-record"],
                       cwd=snapshot, check=True)
    if commit is not None:
        verify_commit(repository, snapshot, commit, names)
    require(fingerprints(snapshot, names) == before, "Staging changed during verification")
    print(f"PASS: {len(names)} reviewed source/report files; verification records are current.")
    if commit is None:
        print("No commit was checked. Repeat with --commit before selecting a submission revision.")
    else:
        print(f"PASS: complete immutable tree {commit} matches staging exactly.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=ROOT)
    parser.add_argument("--output", type=Path, help="Empty source staging directory; omitted means list only")
    parser.add_argument("--verify-snapshot", type=Path, help="Check staged records without creating files or Git refs")
    parser.add_argument("--commit", help="With --verify-snapshot, compare this full commit in --source-root")
    args = parser.parse_args()
    root = args.source_root.resolve(strict=True)
    require(args.commit is None or args.verify_snapshot is not None, "--commit requires --verify-snapshot")
    if args.verify_snapshot is not None:
        require(args.output is None, "Choose preparation or read-only verification")
        verify_snapshot(root, args.verify_snapshot, args.commit)
        return
    if args.output is None:
        for name in selected_files(root):
            print(name)
        for name in GENERATED:
            print(f"{name} (generated)")
        return
    prepare(root, args.output)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        raise SystemExit(f"Snapshot preparation failed: {error}")
