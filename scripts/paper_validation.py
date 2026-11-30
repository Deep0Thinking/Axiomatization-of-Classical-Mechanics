#!/usr/bin/env python3
"""Check recorded paper inputs and distributed PDF hashes."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
EDITIONS = ("aocm",)
BUILD_INPUTS = (
    "requirements.txt",
    "scripts/build_paper.py",
    "scripts/check_paper_logs.py",
    "scripts/paper_validation.py",
)


def paper_sources(root):
    """Follow all active inputs of the complete manuscript."""
    paper = root / "paper"
    active = set()

    def visit(path):
        if path in active:
            return
        active.add(path)
        if path.suffix == ".bib":
            return
        source = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for command, names in re.findall(r"\\(input|include|bibliography)\s*\{([^}]+)\}", source):
            for name in names.split(","):
                child = paper / name.strip()
                if not child.suffix:
                    child = child.with_suffix(".bib" if command == "bibliography" else ".tex")
                visit(child)

    for edition in EDITIONS:
        visit(paper / f"{edition}.tex")
    return sorted(active)


def hashes(root, paths):
    return {str(path.relative_to(root)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(paths)}


def current_manifest(root=ROOT):
    return {
        "schemaVersion": 1,
        "inputs": hashes(root, paper_sources(root) + [root / name for name in BUILD_INPUTS]),
        "artifacts": hashes(root, [root / "output/pdf" / f"{name}.pdf" for name in EDITIONS]),
    }


def write_manifest(root=ROOT):
    """Called only after all editions build and their log checks succeed."""
    (root / "paper/validation.json").write_text(
        json.dumps(current_manifest(root), indent=2) + "\n")


def check_manifest(root=ROOT):
    saved = json.loads((root / "paper/validation.json").read_text())
    if saved != current_manifest(root):
        raise ValueError("Paper inputs or distributed PDFs changed; rebuild and review the selected editions")


def main():
    check_manifest()
    print("Recorded paper input and distributed PDF hashes match.")


if __name__ == "__main__":
    main()
