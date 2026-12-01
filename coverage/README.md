# Coverage inventory

`topics.json` contains reviewed topic descriptions, importance levels and evidence
selectors. Formal blocks are identified by their titles; remarks by their preceding
block or section; context by LaTeX labels. Additional library declarations may be
listed without adding a manuscript block.

`references.json` contains descriptions and topic assignments for the works cited
in the paper. Bibliographic details come from `paper/sections/references.bib`.

These are editorial inputs. Change them when the mathematical coverage or use of
a reference changes, not when proof code or page numbers change. Contributors to
the Lean library do not need to regenerate these inventories.

Publication builds generate `generated/topics.json` and `generated/references.json`,
including block numbers, PDF destinations, source hashes and citation pages. The
website reads these checked outputs. They are ignored by Git.

After building the paper and its Lean correspondence:

```sh
python3 scripts/build_coverage.py
python3 scripts/build_reference_inventory.py
```

Both commands accept `--check` to verify existing generated outputs. Location
checks establish correspondence with the current manuscript; they do not replace
review of whether a cited block actually covers a topic.
