#!/usr/bin/env python3
"""Generate a minimal paper-to-Lean inventory from current sources and a fresh audit."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import re
import sys
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "formalization"
sys.path.insert(0, str(ROOT / "scripts"))
from check_formalization import source_hashes
from check_lean_architecture import check_architecture
from paper_validation import check_manifest, hashes, paper_sources


def paper_locations(root):
    """Resolve LaTeX labels against physical pages of the complete manuscript."""
    aux = root / "tmp/pdfs/aocm.aux"
    assert aux.is_file(), "Build the complete manuscript before refreshing its Lean correspondence"
    pdf = PdfReader(root / "output/pdf/aocm.pdf")
    # Hyperref writes the destination as the penultimate group. Unlike the title,
    # this group has no nested TeX braces.
    labels = dict(re.findall(
        r"^\\newlabel\{([^}]+)\}\{\{.*\}\{([^{}]+)\}\{\}\}\s*$",
        aux.read_text(), re.M))
    locations = {}
    for label, destination in labels.items():
        assert destination in pdf.named_destinations, f"No manuscript destination for {label}"
        page = pdf.get_destination_page_number(pdf.named_destinations[destination]) + 1
        locations[label] = {"page": page, "destination": destination}
    return pdf, locations


def declarations():
    result = {}
    for path in sorted((LEAN / "AOCM").rglob("*.lean")):
        stack = []
        # Erase comments while preserving line locations.
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), path.read_text(), flags=re.S)
        for line, text_line in enumerate(text.splitlines(), 1):
            text_line = text_line.split("--", 1)[0]
            if m := re.fullmatch(r"namespace ([\w.]+)\s*", text_line):
                stack.append(("namespace", m[1]))
            elif m := re.fullmatch(r"(?:noncomputable )?section(?: ([\w.]+))?\s*", text_line):
                stack.append(("section", m[1]))
            elif m := re.fullmatch(r"end(?: ([\w.]+))?\s*", text_line):
                assert stack, f"Unmatched end in {path}:{line}"
                kind, scope = stack.pop()
                assert m[1] is None or m[1] == scope, f"Mismatched end in {path}:{line}"
            elif m := re.search(r"\b(class|structure|def|abbrev|theorem|lemma|instance) (\w+(?:\.\w+)*)", text_line):
                # Sections scope variables, but never contribute to a declaration's name.
                name = ".".join([scope for kind, scope in stack if kind == "namespace"] + [m[2]])
                result[name] = {"file": str(path.relative_to(ROOT)), "line": line, "kind": m[1]}
    return result


def inventory(root=ROOT):
    rows, sections = [], []
    token = re.compile(r"\\section\{([^}]+)\}|"
                       r"\\begin\{(definition|proposition|theorem|corollary|example)\}"
                       r"\[([^]]+)\](.*?)\\end\{\2\}", re.S)
    for file, appendix in [("paper/content.tex", False), ("paper/sections/technical-support.tex", True)]:
        section = 0
        text = (root / file).read_text()
        for match in token.finditer(text):
            heading, kind, title, body = match.groups()
            if heading:
                section += 1
                key = chr(64 + section) if appendix else str(section)
                sections.append({"key": key, "title": heading})
                number = examples = 0
                continue
            if kind == "example":
                examples += 1
                block = f"{key}.ex{examples}"
            else:
                number += 1
                block = f"{key}.{number}"
            rows.append({"id": block, "section": key, "type": kind.title(), "title": title,
                         "labels": re.findall(r"\\label\{([^}]+)\}", body),
                         "source": file, "line": text[:match.start()].count("\n") + 1})
    return rows, sections


def main():
    check_manifest(ROOT)
    architecture = check_architecture()
    validation = json.loads((LEAN / "validation/last-run.json").read_text())
    assert validation["result"] in {"pass", "pass-with-admissions"}
    assert validation["sourceHashes"] == source_hashes(), "Run check_formalization.py after Lean changes"
    for key, file in [("admissionRegistrySHA256", "deferred-proofs.json"),
                      ("checkedBaselineSHA256", "checked-baseline.json")]:
        assert validation[key] == hashlib.sha256((LEAN / file).read_bytes()).hexdigest()
    trust = json.loads((LEAN / "validation/axioms.json").read_text())
    checked = set(trust["declarations"])
    direct = set(trust["directAdmissions"])
    dependent = set(trust["admissionDependent"])
    obligations = json.loads((LEAN / "deferred-proofs.json").read_text())["obligations"]
    registry = declarations()
    rows, sections = inventory()
    paper_map = json.loads((LEAN / "paper-map.json").read_text())
    assert paper_map["edition"] == "aocm.pdf", "Paper correspondence must use the complete manuscript"
    mappings = paper_map["blocks"]
    by_title = {m["title"]: m for m in mappings}
    assert len(by_title) == len(mappings)
    assert set(by_title) <= {r["title"] for r in rows}, "A mapped block was renamed or removed"
    pdf, locations = paper_locations(ROOT)
    for row in rows:
        mapping = by_title.get(row["title"], {})
        row["status"] = mapping.get("status", "pending")
        assert row["status"] in {"definition", "proved", "partial", "pending"}
        assert row["status"] != "definition" or row["type"] == "Definition"
        assert row["status"] != "proved" or row["type"] != "Definition"
        row["note"] = mapping.get("note", "")
        row["declarations"] = []
        for name in mapping.get("declarations", []):
            assert name in checked and name in registry, f"Unchecked or unlocated declaration: {name}"
            if row["status"] == "proved":
                assert registry[name]["kind"] in {"theorem", "lemma"}, name
            row["declarations"].append({"name": name, **registry[name]})
        assert row["status"] == "pending" or row["declarations"]
        row["mappingStatus"] = row["status"]
        for declaration in row["declarations"]:
            name = declaration["name"]
            declaration["trust"] = "admitted" if name in direct else "dependent" if name in dependent else "checked"
        if any(d["trust"] == "admitted" for d in row["declarations"]):
            row["status"] = "admitted"
        elif any(d["trust"] == "dependent" for d in row["declarations"]):
            row["status"] = "dependent"
        destination = (locations['atlas:' + row['id']]['destination']
                       if row["type"] == "Example" else 'theorem.' + row["id"])
        assert destination in pdf.named_destinations, f'No paper destination for {row["id"]}'
        row["page"] = pdf.get_destination_page_number(pdf.named_destinations[destination]) + 1
        row["destination"] = destination
    counts = dict(Counter(r["status"] for r in rows))
    main_rows = [r for r in rows if r["source"] == "paper/content.tex"]
    main_progress = {"blocks": len(main_rows), "represented": sum(r["status"] != "pending" for r in main_rows),
                     "pending": sum(r["status"] == "pending" for r in main_rows),
                     "checked": sum(r["status"] in {"definition", "proved"} for r in main_rows)}
    data = {"edition": "aocm.pdf", "sections": sections, "blocks": rows,
            "notationIndex": locations["sec:notation"],
            "architecture": architecture,
            "counts": counts, "validation": validation,
            "mainBody": main_progress, "deferredProofs": obligations,
            "paperHashes": hashes(ROOT, paper_sources(ROOT) + [ROOT / "output/pdf/aocm.pdf"])}
    (LEAN / "status.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    print(f'Updated paper correspondence: {len(rows)} named blocks.')


if __name__ == "__main__":
    main()
