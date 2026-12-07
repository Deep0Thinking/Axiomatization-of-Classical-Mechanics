#!/usr/bin/env python3
"""Check Palomar packaging and, optionally, run independent local comparison.

This uses a pinned checkout of Palomar's validators. It neither submits a
project nor reproduces Palomar's isolated build and editorial review.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "formalization"
METADATA = PROJECT / "formalization.yaml"
CONFIG = PROJECT / "Palomar/comparator.json"
RECORD = PROJECT / "validation/palomar.json"
POLICY_REVISION = "351a8fde2398f75215fc3e4ada37061d0ef4f151"
REQUIRED_MARKERS = {
    "Lean default kernel accepts the solution",
    "nanoda kernel accepts the solution",
    "Your solution is okay!",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run_output(args, cwd=None):
    return subprocess.check_output(args, cwd=ROOT if cwd is None else cwd, text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_files():
    # The source-only Palomar snapshot can be checked before it is committed to
    # the existing repository. Never accidentally enumerate its parent's Git tree.
    probe = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=ROOT,
                           text=True, capture_output=True, check=False)
    if probe.returncode == 0 and Path(probe.stdout.strip()).resolve() == ROOT.resolve():
        names = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT
        ).decode().split("\0")
        return sorted({ROOT / name for name in names if name
                       and ((ROOT / name).exists() or (ROOT / name).is_symlink())})
    excluded = {".git", ".lake", ".venv", "tmp", "__pycache__"}
    files = []
    for directory, subdirectories, names in os.walk(ROOT, followlinks=False):
        base = Path(directory)
        for name in subdirectories:
            if name not in excluded and (base / name).is_symlink():
                files.append(base / name)
        subdirectories[:] = sorted(name for name in subdirectories
                                   if name not in excluded and not (base / name).is_symlink())
        files.extend(base / name for name in names if not name.endswith(".pyc"))
    return sorted(files)


def source_hashes():
    names = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}
    return {
        p.relative_to(ROOT).as_posix(): digest(p)
        for p in source_files()
        if (p.suffix == ".lean" or p.name in names or p in {CONFIG, METADATA}
            or p.parent == ROOT / "scripts" and p.suffix == ".py"
            or p.parent == ROOT and p.name in {"README.md", "LICENSE", "requirements.txt", ".gitignore"})
    }


def release_version(text):
    match = re.fullmatch(r"(?:leanprover/lean4:)?v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?", text)
    require(match is not None, f"Unsupported Lean version syntax: {text}")
    major, minor, patch, rc = match.groups()
    return int(major), int(minor), int(patch), int(rc) if rc else float("inf")


def policy_modules(directory):
    directory = directory.resolve(strict=True)
    require(run_output(["git", "rev-parse", "HEAD"], directory) == POLICY_REVISION,
            "Use the documented pinned PalomarSubmission revision")
    require(not run_output(["git", "status", "--porcelain", "--untracked-files=all"], directory),
            "Palomar validator checkout must be clean")
    sys.path.insert(0, str(directory))
    from scripts import source_requirements, submission_contract, verify_submission
    return directory, source_requirements, submission_contract, verify_submission


def check_preparation(directory):
    directory, sources, metadata_loader, verifier = policy_modules(directory)
    metadata = metadata_loader.load_formalization_metadata(METADATA)
    config = verifier.load_comparator_config(CONFIG)
    require(config["challenge_module"] != config["solution_module"],
            "Challenge and Solution must be distinct modules")
    toolchain = (PROJECT / "lean-toolchain").read_text().strip()
    verifier.supported_toolchain(toolchain)

    files = source_files()
    errors = []
    total_bytes = 0
    lean_count = 0
    for path in files:
        name = path.relative_to(ROOT).as_posix()
        require(not path.is_symlink(), f"Submitted source must not be a symlink: {name}")
        require(path.is_file(), f"Submitted source must be a regular file: {name}")
        total_bytes += path.stat().st_size
        require(path.suffix.lower() not in verifier.COMPILED_ARTIFACT_SUFFIXES
                and not path.name.lower().endswith(verifier.COMPILED_ARTIFACT_NAME_SUFFIXES),
                f"Compiled artifact cannot be submitted: {name}")
        with path.open("rb") as stream:
            require(not stream.read(100).startswith(b"version https://git-lfs.github.com/spec/"),
                    f"Git LFS pointer cannot be submitted: {name}")
        if path.suffix == ".lean":
            lean_count += 1
            errors.extend(str(e) for e in sources.source_issues(path.read_bytes().decode("utf-8"), name))
        if path.name == "lake-manifest.json":
            manifest = json.loads(path.read_text())
            for package in manifest["packages"]:
                if package["type"] == "git":
                    require(re.fullmatch(r"[0-9a-f]{40}", package["rev"]),
                            f"Unpinned dependency in {name}: {package['name']}")
                    require(re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+(?:\.git)?", package["url"]),
                            f"Dependency must use a credential-free GitHub URL: {package['name']}")
    require(not errors, "Lean source requirements failed:\n" + "\n".join(errors[:20])
            + (f"\n({len(errors)} issues in total)" if len(errors) > 20 else ""))
    require(total_bytes <= 500 * 1024 * 1024, "Submitted source exceeds 500 MiB")

    challenge = PROJECT.joinpath(*config["challenge_module"].split(".")).with_suffix(".lean")
    solution = PROJECT.joinpath(*config["solution_module"].split(".")).with_suffix(".lean")
    require(challenge in files and solution in files, "Challenge and Solution must be source files")
    text = challenge.read_bytes().decode("utf-8")
    require(challenge.stat().st_size <= 100 * 1024 and sources.physical_lines(text) <= 1000,
            "Challenge exceeds 100 KiB or 1,000 lines")
    # Use the compiler's actual header parser, including comments and modifiers.
    # Palomar separately verifies the complete transitive import closure.
    header = verifier.parse_lean_header(run_output(
        ["elan", "run", toolchain, "lean", "--deps-json", str(challenge)], PROJECT))
    require(header.is_module, "The Challenge must use Lean's module system")
    require(all(name.split('.')[0] in {"Init", "Lean", "Std", "Mathlib"} for name in header.imports),
            "The independent Challenge may directly import only Lean core or Mathlib modules")
    mathlib = PROJECT / ".lake/packages/mathlib/lean-toolchain"
    require(mathlib.is_file(), "Resolve the pinned Mathlib dependency before checking")
    require(mathlib.read_text().strip() == toolchain, "AOCM and Mathlib toolchains must match exactly")
    require(metadata["project"]["license"] == "Apache-2.0", "Unexpected software license")
    require(verifier.repository_license_file(ROOT) == ROOT / "LICENSE",
            "Expected the single root Apache software license")
    packages = verifier.manifest_packages(PROJECT)
    require(packages, "The selected project must have a pinned dependency manifest")
    for package in packages:
        require(re.fullmatch(r"[0-9a-f]{40}", package["revision"]),
                "This submission package requires Git dependencies with immutable revisions")
        installed = PROJECT / ".lake/packages" / package["name"]
        require(installed.is_dir(), f"Resolve dependency {package['name']} before checking")
        require(run_output(["git", "rev-parse", "HEAD"], installed) == package["revision"],
                f"Installed dependency differs from its pin: {package['name']}")
        require(not run_output(["git", "status", "--porcelain", "--untracked-files=all"], installed),
                f"Installed dependency has unreviewed changes: {package['name']}")
    mathlib_package = next((p for p in packages if p["name"] == "mathlib"), None)
    require(mathlib_package is not None and mathlib_package["repository"] == "leanprover-community/mathlib4",
            "The Challenge must use canonical Mathlib")
    return {
        "toolchain": toolchain,
        "leanSources": lean_count,
        "challengeLines": sources.physical_lines(text),
        "challengeBytes": challenge.stat().st_size,
        "theorems": config["theorem_names"],
    }, config


def require_success(output):
    require(REQUIRED_MARKERS <= set(output.splitlines()),
            "Comparator did not report statement acceptance and both Lean and NanoDa acceptance")


def check_record():
    record = json.loads(RECORD.read_text())
    require(record.get("result") == "pass", "No passing local Palomar comparison record")
    require(record.get("policyRevision") == POLICY_REVISION, "Palomar policy revision changed")
    require(record.get("sourceHashes") == source_hashes(), "Local comparison record is stale")
    require(record.get("validatorSHA256") == digest(Path(__file__)), "Local comparison checker changed")
    kernels = record.get("kernels")
    require(kernels in (["Lean", "NanoDa"], ["Lean", "NanoDa", "con-ron"]),
            "Required kernel checks are missing or unsupported checks are claimed")
    attempt = record.get("conRonAttempt")
    if attempt is not None:
        require(attempt.get("status") in {"accepted", "declined"},
                "The additional checker rejected the export or failed inconclusively")
        require((attempt["status"] == "accepted") == ("con-ron" in kernels),
                "A checker decline must not be recorded as acceptance")
        require(attempt.get("exportSHA256") == record.get("solutionExportSHA256")
                and re.fullmatch(r"[0-9a-f]{64}", attempt.get("exportSHA256", "")),
                "The additional checker did not use the recorded Solution export")
    else:
        require("con-ron" not in kernels, "Additional checker acceptance lacks evidence")
    require(record.get("statementComparison") == "independent Challenge/Solution",
            "The record is not an independent statement comparison")
    print("PASS: saved independent comparison record matches current sources.")
    print("This checks record freshness; it does not rerun proofs or certify Palomar acceptance.")


def resolve_tools(toolchain, *, con_ron=False):
    """Use the explicitly selected elan toolchain rather than a PATH override."""
    prefix = Path(run_output(["elan", "run", toolchain, "lean", "--print-prefix"], PROJECT))
    names = ["lake", "lean", "leanexport", "leanchecker", "nanoda_bin"]
    if con_ron:
        names.append("con-ron")
    binaries = {name: prefix / "bin" / name for name in names}
    require(all(p.is_file() and os.access(p, os.X_OK) for p in binaries.values()),
            "The Lean toolchain lacks required executable checkers")
    revision = run_output([str(binaries["lean"]), "--githash"], PROJECT)
    require(re.fullmatch(r"[0-9a-f]{40}", revision), "Lean did not report a full compiler revision")
    return binaries, revision, {name: digest(path) for name, path in binaries.items()}


def run_to_files(command, output, errors, timeout):
    """Bound an entire checker process group; preserve stdout and stderr separately."""
    with output.open("wb") as stdout, errors.open("wb") as stderr:
        process = subprocess.Popen(command, cwd=PROJECT, stdout=stdout, stderr=stderr,
                                   start_new_session=True)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise


def independent_exports(binaries, config, verifier, scratch, timeout):
    """Create the exact two exports used by both the comparison and extra replay."""
    result = run_to_files(
        [str(binaries["lake"]), "build", config["challenge_module"], config["solution_module"]],
        scratch / "build.log", scratch / "build-errors.log", timeout)
    require(result == 0, "Independent-module build failed; inspect the local build logs")
    targets = verifier.comparator_export_targets(
        config, verifier.primitive_targets(binaries["lean"].parent.parent))
    exports = {}
    for kind in ("challenge", "solution"):
        export = scratch / f"{kind}.ndjson"
        result = run_to_files(
            [str(binaries["lake"]), "env", str(binaries["leanexport"]),
             config[f"{kind}_module"], "--", *targets],
            export, scratch / f"{kind}-export.log", timeout)
        require(result == 0, f"{kind.capitalize()} export failed; inspect its local log")
        exports[kind] = export
    return exports


def extra_replay(binary, export, scratch, classify, timeout):
    """Keep a recognized support/capacity decline distinct from acceptance."""
    output, errors = scratch / "con-ron.log", scratch / "con-ron-errors.log"
    command = [str(binary), "--jobs=2", "--verified", str(export)]
    export_hash = digest(export)
    try:
        result = run_to_files(command, output, errors, timeout)
        attempt = classify(result, output.read_text(errors="replace"), errors.read_text(errors="replace"))
    except subprocess.TimeoutExpired:
        attempt = {"name": "con-ron", "status": "declined", "reason": "capacity",
                   "exit_code": None, "detail": "The bounded local replay timed out."}
    require(digest(export) == export_hash, "Solution export changed during the additional replay")
    attempt.update({"exportSHA256": export_hash, "budgetSeconds": timeout,
                    "stdoutSHA256": digest(output), "stderrSHA256": digest(errors),
                    "arguments": ["--jobs=2", "--verified"]})
    (scratch / "con-ron-result.json").write_text(json.dumps(attempt, indent=2) + "\n")
    require(attempt["status"] in {"accepted", "declined"},
            "con-ron rejected the export or failed without a recognized decline; inspect its local logs")
    print(f"con-ron: {attempt['status']} ({attempt['reason']})", flush=True)
    return attempt


def compare(summary, config, *, trusted_local, timeout, policy_dir, con_ron=False):
    before = source_hashes()
    validator_hash = digest(Path(__file__))
    binaries, compiler_revision, binary_hashes = resolve_tools(summary["toolchain"], con_ron=con_ron)
    parent = ROOT / "tmp/palomar-check"
    parent.mkdir(parents=True, exist_ok=True)
    scratch = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
    local_config = dict(config)
    local_config.pop("enable_nanoda", None)
    local_config["external_kernels"] = {"nanoda": [str(binaries["nanoda_bin"])]}
    config_path = scratch / "comparator.json"
    config_path.write_text(json.dumps(local_config, indent=2) + "\n")
    command = [str(binaries["lake"]), "comparator", "--config", str(config_path)]
    exports = {}
    if con_ron:
        require(trusted_local, "--con-ron requires --trusted-local: its preparation runs reviewed local sources")
        _, _, _, verifier = policy_modules(policy_dir)
        exports = independent_exports(binaries, config, verifier, scratch, timeout)
        command.extend(["--challenge-from-export", str(exports["challenge"]),
                        "--solution-from-export", str(exports["solution"])])
    export_hashes = {kind: digest(path) for kind, path in exports.items()}
    if trusted_local:
        command.append("--inadvisably-no-sandbox")
    logfile = scratch / "comparator.log"
    print(f"Running independent comparison with Lean and NanoDa; log: {logfile.relative_to(ROOT)}", flush=True)
    with logfile.open("w") as stream:
        process = subprocess.Popen(command, cwd=PROJECT, stdout=stream, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            result = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise ValueError(f"Comparator timed out; inspect {logfile.relative_to(ROOT)}")
    require(result == 0, f"Comparator failed ({result}); inspect {logfile.relative_to(ROOT)}")
    require_success(logfile.read_text())
    require(export_hashes == {kind: digest(path) for kind, path in exports.items()},
            "An independent export changed during comparison")
    attempt = None
    if con_ron:
        from scripts.kernel_outcomes import con_ron_outcome
        attempt = extra_replay(binaries["con-ron"], exports["solution"], scratch,
                               con_ron_outcome, min(timeout, 1800))
    require(before == source_hashes(), "Source changed during comparison; rerun on stable sources")
    require(validator_hash == digest(Path(__file__)), "Checker changed during comparison")
    _, after_revision, after_binaries = resolve_tools(summary["toolchain"], con_ron=con_ron)
    require(after_revision == compiler_revision and after_binaries == binary_hashes,
            "Compiler or checker binaries changed during comparison")
    record = {
        "checkedAtUTC": datetime.now(timezone.utc).isoformat(), "result": "pass",
        "mode": "trusted-local-unsandboxed" if trusted_local else "local-comparator-sandbox",
        "statementComparison": "independent Challenge/Solution", "kernels": ["Lean", "NanoDa"],
        "scope": "Local comparison only; not Palomar's isolated intake, dependency audit or editorial review. Additional checker attempts are reported separately.",
        "policyRevision": POLICY_REVISION, **summary,
        "sourceHashes": before, "validatorSHA256": validator_hash,
        "compilerRevision": compiler_revision, "toolBinarySHA256": binary_hashes,
        "logSHA256": digest(logfile),
    }
    if exports:
        record.update({"challengeExportSHA256": export_hashes["challenge"],
                       "solutionExportSHA256": export_hashes["solution"],
                       "conRonAttempt": attempt})
        if attempt["status"] == "accepted":
            record["kernels"].append("con-ron")
    RECORD.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=RECORD.parent, prefix=".palomar-",
                                     suffix=".tmp", delete=False) as stream:
        json.dump(record, stream, indent=2)
        stream.write("\n")
        temporary = Path(stream.name)
    os.replace(temporary, RECORD)
    print("PASS: independent statements and Lean/NanoDa replay; recorded local scope explicitly.")


def configure_source_root(directory):
    """Select the reviewed checkout or a source-only staging tree."""
    global ROOT, PROJECT, METADATA, CONFIG, RECORD
    ROOT = directory.resolve(strict=True)
    require(ROOT.is_dir(), "--source-root must be a source directory")
    PROJECT = ROOT / "formalization"
    METADATA = PROJECT / "formalization.yaml"
    CONFIG = PROJECT / "Palomar/comparator.json"
    RECORD = PROJECT / "validation/palomar.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=ROOT, help="Reviewed checkout or source-only staging directory")
    parser.add_argument("--policy-dir", type=Path, help="Clean pinned PalomarSubmission checkout")
    parser.add_argument("--run", action="store_true", help="Run the local independent comparison")
    parser.add_argument("--trusted-local", action="store_true", help="Explicitly permit unsandboxed checking of reviewed local sources")
    parser.add_argument("--check-record", action="store_true", help="Check saved comparison freshness only")
    parser.add_argument("--con-ron", action="store_true", help="Also replay the same Solution export with con-ron after Lean/NanoDa acceptance")
    parser.add_argument("--timeout", type=int, default=3600)
    args = parser.parse_args()
    require(args.timeout > 0, "--timeout must be positive")
    require(not args.con_ron or (args.run and args.trusted_local),
            "--con-ron requires --run --trusted-local")
    configure_source_root(args.source_root)
    if args.check_record:
        require(not args.run, "Choose --run or --check-record")
        check_record()
        return
    require(args.policy_dir is not None,
            "Supply --policy-dir; see .github/MAINTAINERS.md in the main checkout "
            "or README.md in a source snapshot")
    summary, config = check_preparation(args.policy_dir)
    print(f"PASS: local packaging checks ({summary['leanSources']} Lean files; {summary['challengeLines']} Challenge lines).")
    print("Repository visibility, commit identity, transitive dependency isolation and editorial acceptance remain separate checks.")
    if args.run:
        compare(summary, config, trusted_local=args.trusted_local, timeout=args.timeout,
                policy_dir=args.policy_dir, con_ron=args.con_ron)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
