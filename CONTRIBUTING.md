# Contributing

Corrections, proofs, examples and documentation improvements are welcome.
Discuss substantial changes to the framework or public interfaces in an issue.
For a suspected error, identify the relevant statement and explain the concern;
a proposed proof or fix is not required.

## Pull requests

Target `main` and keep each change focused. Explain its purpose, any changed
definitions or hypotheses, and the checks performed. Submit the source files
needed for the change; use a draft pull request for unfinished work.

A Lean contribution normally contains Lean sources, imports, docstrings and
relevant tests. A proof refactor with unchanged statements does not require a
manuscript change. A new library result need not appear in the paper; identify
its relation to existing results when relevant.

Follow the [writing standard](docs/writing-style.md) for manuscript changes
and the Lean conventions below. Changes to definitions, hypotheses or conclusions
require review of affected manuscript claims, independent contracts,
[paper mappings](formalization/paper-map.json), [topic descriptions](coverage/topics.json)
and documentation. Update these authored inputs when their meaning changes.
Review includes agreement with the manuscript as well as successful compilation.
Keep discussion respectful and focused on the work.

## Lean conventions

Follow mathlib's [style](https://leanprover-community.github.io/contribute/style.html),
[naming](https://leanprover-community.github.io/contribute/naming.html) and
[documentation](https://leanprover-community.github.io/contribute/doc.html).
Use the APIs available in the pinned dependency revision.

- Give each module one mathematical purpose, with explicit sorted imports and
  a module docstring. Use `UpperCamelCase` filenames and focused mathlib imports.
- Use the object's natural namespace: `UpperCamelCase` for types and predicates,
  `lowerCamelCase` for definitions, and `snake_case` for proofs, preserving
  existing object-name fragments. Document new definitions and major results.
- State required assumptions explicitly. Prefer lines within 100 characters,
  two-space proof indentation and reusable lemmas over repeated unfolding.
  Add `simp` lemmas only for an intended normal form.
- Reuse mathlib. Derive geometric operations from the manifold and bundle data;
  keep physical assumptions separate from existence hypotheses. General state
  results belong in `Evolution`; configuration results retain their
  second-order hypotheses. Respect [module boundaries](formalization/ARCHITECTURE.md).
- Preserve public declaration names, types and hypotheses during refactors.
  Retain compatibility imports where needed. Do not replace a construction
  by an assumed object, weaken a theorem or its independent contract, or
  introduce an axiom to complete a proof.
- Keep exceptional transparency or heartbeat settings local and explain them.
  Library code must contain no admissions, custom axioms, direct `sorryAx`
  references or `native_decide`. The audit permits only `propext`,
  `Classical.choice` and `Quot.sound`.

Export library modules through `AOCM.lean` and independent interface tests
through `AOCMTest.lean`. The library imports neither tests nor documentation.
`AOCMTest/Contracts.lean` preserves expected manuscript conclusions and
hypotheses independently of their implementation.

Review `paper-map.json` against actual definitions and theorem types.
A general result needs a checked specialization where identifying its data
with the paper's model requires an argument. Preserve quantifiers, domain
restrictions and regularity assumptions. Do not hand-edit generated status,
Blueprint chapters or inferred dependency edges.

## Checks

Run Lean commands from `formalization/`; run other commands from the root.

| Change | Initial check |
| --- | --- |
| Lean | `lake exe cache get`, then `lake build AOCM.Subject.Module` and affected interface tests. |
| Manuscript | `python3 scripts/build_paper.py`; inspect changed PDF pages. |
| Repository guides | `python3 scripts/check_repository.py`. |
| Python tools | `python3 -m unittest discover -s scripts -p 'test_*.py'`. |
| Website | `npm run build --prefix website`, after [publication assembly](docs/BUILDING.md#publication-and-website). |

The [build guide](docs/BUILDING.md) gives dependencies and full verification.
Report relevant checks that could not be run. The protected baseline, independent
statement contracts and axiom audit check different properties; mathematical
review is still required. A passing build does not establish compliance with
every mathlib linter.

## Generated files and review

Submit source inputs, not generated PDFs, audit reports, status files, coverage
locations or Blueprint and API output. These are ignored build artifacts.
Their absence from a pull request does not make it unfinished.

CI compiles the proposed Lean sources and runs fresh proof, dependency and
interface checks. Publication builds generate the manuscript, correspondence
data and documentation from the reviewed revision, and run Comparator replay
before deploying the verified site. A saved verification report does not replace
these checks or mathematical review.

For a local documentation preview, commit source changes before exporting so
source links identify those files. Required checks must pass and review
conversations must be resolved before merging. Repository policy is in the
[maintainer guide](.github/MAINTAINERS.md).

## Attribution and licensing

Cite mathematical sources and retain required credits for adapted code or text.
Contributions use the applicable [licenses](LICENSES.md).
