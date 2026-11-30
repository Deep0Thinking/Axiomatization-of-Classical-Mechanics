# Coverage inventory

`topics.json` contains the public mechanics topic list, importance levels,
manuscript locations and additional checked Lean declarations. It is the
input to the website's Coverage page. The page distinguishes a formal paper
block, prose context, library-only work and material still missing.

All paper locations refer to the complete manuscript, `output/pdf/aocm.pdf`.
Named blocks and context use PDF destinations; unnumbered remarks are matched
against their source order and printed text. Context entries retain stable
LaTeX labels so their pages can be refreshed after pagination changes.

After rebuilding the paper and formalization status, review any changed evidence
and run `python3 scripts/build_coverage.py`. The `--check` option verifies the
recorded locations and source hashes without requiring a local TeX build.
A page or hash refresh does not establish additional mathematical coverage.

`references.json` contains the manuscript bibliography, each source’s contribution
and use, and its citing pages. Run `python3 scripts/build_reference_inventory.py`
after rebuilding the paper; `--check` validates it against the distributed sources
and PDF. Reference descriptions and topic assignments are maintained in the inventory.
References appear under Type in Coverage and are excluded by default.
