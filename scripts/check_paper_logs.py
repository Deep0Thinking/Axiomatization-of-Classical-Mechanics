#!/usr/bin/env python3
"""Check rebuilt paper logs and, optionally, the text of the distributed editions."""
import argparse
from pathlib import Path
import re

from paper_validation import EDITIONS

ROOT = Path(__file__).resolve().parents[1]
BIBTEX_DIAGNOSTIC = re.compile(
    r"^Warning(?:--|:)|^!|ignored error:|^I (?:couldn't open|found no)"
    r"|---(?:line|while)|^Sorry---|^I'm skipping whatever remains"
    r"|^\(There (?:was|were) [1-9]\d* (?:warnings?|error messages?)\)",
    re.IGNORECASE,
)


def log_diagnostics(root=ROOT):
    """Find TeX and BibTeX diagnostics, including ignored errors."""
    diagnostics = []
    for edition in EDITIONS:
        path = root / "tmp/pdfs" / f"{edition}.log"
        for number, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
            if re.search(r"Warning|Overfull|Underfull|^!|(?i:ignored error:)", line):
                diagnostics.append(f"{path.relative_to(root)}:{number}: {line}")
        auxiliary = path.with_suffix(".aux")
        if not auxiliary.is_file():
            diagnostics.append(f"{auxiliary.relative_to(root)}: missing auxiliary file; "
                               "rebuild the edition before checking bibliography logs")
            continue
        # Non-bibliography editions need no BibTeX run; ignore any stale .blg.
        if not re.search(r"^\s*\\bibdata\s*\{", auxiliary.read_text(errors="replace"), re.MULTILINE):
            continue
        bibliography_log = path.with_suffix(".blg")
        if not bibliography_log.is_file():
            diagnostics.append(f"{bibliography_log.relative_to(root)}: missing BibTeX log "
                               f"required by {auxiliary.relative_to(root)}")
            continue
        for number, line in enumerate(bibliography_log.read_text(errors="replace").splitlines(), 1):
            # Match reports, not normal function statistics such as `warning$ -- 0`.
            if BIBTEX_DIAGNOSTIC.search(line):
                diagnostics.append(f"{bibliography_log.relative_to(root)}:{number}: {line}")
    return diagnostics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recorded-pdfs", type=Path,
                        help="directory of pre-build PDFs to compare page by page")
    args = parser.parse_args()
    diagnostics = log_diagnostics()
    if diagnostics:
        raise SystemExit("Paper build diagnostics require review:\n" + "\n".join(diagnostics))
    print("All selected TeX and BibTeX logs are free of warnings, errors and box diagnostics.")
    if args.recorded_pdfs is not None:
        from pypdf import PdfReader

        for edition in EDITIONS:
            old = PdfReader(args.recorded_pdfs / f"{edition}.pdf")
            new = PdfReader(ROOT / "output/pdf" / f"{edition}.pdf")
            # PDF timestamps and binary encodings need not be reproducible.
            # Page text and pagination are what the recorded references depend on.
            texts = lambda pdf: [re.sub(r"\s+", " ", page.extract_text()).strip()
                                 for page in pdf.pages]
            if texts(old) != texts(new):
                raise SystemExit(f"Distributed {edition}.pdf differs from the rebuilt edition; "
                                 "regenerate and review the reading PDFs")
        print("The distributed and rebuilt editions have matching page text and pagination.")


if __name__ == "__main__":
    main()
