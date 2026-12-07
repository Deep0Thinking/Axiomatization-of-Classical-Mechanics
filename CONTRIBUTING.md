# Contributing

All contributions are welcome. They may introduce new definitions, theorems,
model classes or applications, improve existing proofs and interfaces, clarify
documentation, fix errors, or improve project tools. Questions and reports of
suspected errors are useful contributions too; no proposed fix is required.

## Getting started

For a small, well-defined change, open a pull request targeting `main`. Discuss
new model classes, changes to mechanical principles, breaking interfaces or major
dependencies in an issue first. Explain the intended result and why it is useful
to AOCM; references or a proposed first step help when available.

Results need not be new mathematics or appear in the paper. A complete lemma,
construction or application can be a useful contribution on its own. Coverage
topics record possible work, but do not constitute approval of a particular
design or implementation.

Fork the repository, create a branch for your change, and follow the
[build instructions](README.md#build). Use the pinned Lean toolchain and
dependencies; an ordinary contribution should not update them. Read the source
and documentation relevant to your change. Lean work needs no TeX, Node or Ruby
installation.

## Lean conventions

Follow mathlib's [style](https://mathlib.org/contribute/style.html),
[naming](https://mathlib.org/contribute/naming.html) and
[documentation](https://mathlib.org/contribute/doc.html). Reuse existing APIs
before adding parallel definitions or results.

Place reusable definitions and theorems in the relevant part of
[`AOCM`](formalization/AOCM/).
Concrete mechanical systems and substantive applications belong in
[`AOCM/Applications`](formalization/AOCM/Applications/). Put interface or regression
checks in [`AOCMTest`](formalization/AOCMTest/) when they help detect incorrect
statements, encodings or integration. For example, a pendulum model is an
application; a check that an existing constructor still
accepts its intended hypotheses is a test. A separate test repeating every
theorem is unnecessary.

Give each module a clear purpose, focused sorted imports and a module docstring.
Document definitions and major results where they are declared, including
assumptions that matter for their mathematical or physical meaning. Export new
library modules through `AOCM.lean` and test modules through `AOCMTest.lean`.

Begin a new Lean file with this header before `module` or imports, replacing the
placeholders with the actual creation year, copyright holder and authors:

```lean
/-
Copyright (c) YEAR COPYRIGHT HOLDER. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AUTHOR NAMES
-/
```

Retain existing credits when adapting a file and identify the upstream source.
Do not replace earlier authors, add yourself for a trivial edit, or change the
creation year on every edit.

Keep general evolution results independent of configuration-specific data.
The library must not import tests or documentation. Distinguish physical
assumptions from mathematical constructions, and preserve domain, regularity
and local-versus-global qualifications. Explain intentional changes to public
definitions, hypotheses or conclusions; a refactor should preserve them.

Library code must contain no admissions, custom axioms, direct `sorryAx`
references or `native_decide`. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. Keep exceptional transparency or heartbeat
settings local and explain why they are needed. Never weaken a statement or
test merely to make a failing check pass.

## Build and check

During Lean development, build the module you changed and its affected tests.
From `formalization/`, use the relevant module name, for example:

```sh
lake build AOCM.Applications.Pendulum.Model
```

Run `lake build` for the default targets: `AOCM` (the library), `AOCMTest`
(interface and regression checks), and `AOCMChecks` (the declaration audit).
These checks help catch build failures, interface changes and unapproved axioms;
they do not establish that a statement expresses the intended mechanics.

Repository scripts use Python 3.11 or later. For Python tooling work, install
the dependencies from the repository root:

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

Other changes have their own checks, run from the repository root:

| Change | Relevant checks |
| --- | --- |
| Contribution guides or repository documentation | `python3 scripts/check_repository.py`; inspect the edited text, links and forms. |
| Python tools | `python3 -m unittest discover -s scripts -p 'test_*.py'`; exercise the changed behavior where tests do not cover it. |
| Coverage or website sources | See the [coverage](coverage/README.md) or [website](website/README.md) instructions. A Lean-only change requires no website build. |

CI runs the required checks on pull requests. Local checks provide earlier
feedback; use those relevant to your change and report any failure or important
untested behavior. You need not repeat successful CI results or list every local
command in the PR. Manual mathematical, source and layout checks are useful to
mention when CI cannot establish them.

## Pull requests

Keep each PR focused on a coherent change. Its description should state what
changes and why it helps. Include further context only where it assists review:

- For mathematics, state the essential assumptions and conclusion, cite sources,
  and explain changes to existing statements or interpretations.
- For a correction, identify the defect and how the change resolves it.
- For an interface change, explain its effect on existing users.
- Identify a specific uncertainty, help sought, or known verification limitation.
  Report human review only when it actually occurred.

The PR template is a starting point; remove sections that do not apply. The main
description need not catalogue individual files or routine implementation steps.

Submit source files. Publication builds generate PDFs, reports, Blueprint pages
and API documentation. The author maintains the manuscript: report corrections
and flag affected claims instead of editing the paper. If your change affects
the [paper map](formalization/paper-map.json) or
[coverage descriptions](coverage/topics.json), identify that connection so it can
be reviewed and updated. Adding Lean results does not require expanding the
manuscript or rebuilding publication outputs.

For substantial work, agree on scope and review stages before submitting a large
PR or a series of PRs. Prefer useful, reviewable steps with clear dependencies;
do not split a change so that the individual pieces are misleading or unusable.
Maintainers may ask for a smaller first step or defer work beyond their review
capacity.

## Scope and responsibility

Review the code, mathematical claims and cited sources you submit. Be able to
explain the statements, essential assumptions, proof approach and design choices
affected by your change. This does not require knowing every dependency's proof.
Collaborators may share responsibility; identify their substantive contributions
when relying on their expertise.

If you understand only part of a proposed change, narrow it to a part you can
explain, or open a focused draft that states the unresolved question and asks for
help. Beginners are welcome. A draft is useful when it gives reviewers a specific
problem to address; it is not a substitute for reviewing a bulk submission.

Before merging, required checks must pass and maintainer review must be complete.
Substantial mathematics requires qualified human review, including work submitted
by maintainers. Compilation and AI review do not provide that review. Resolve
uncertainties about correctness or intended meaning before requesting a merge,
and address review comments when later changes affect earlier conclusions.
Keep discussion respectful and focused on the work.

## AI assistance

AI-assisted contributions follow the same standards. Disclose substantive
generated mathematics, code or prose in the issue or PR: name the tool, explain
its role, and state what you reviewed or checked and any relevant uncertainty.
Routine spelling or formatting assistance needs no disclosure.

Use a brief factual description, for example: “Codex drafted the proof. I checked
the statement and assumptions, reviewed the argument, and built the affected
module.” Include only claims that are true for your contribution.

You remain responsible for the submitted work. Do not submit bulk generated
changes that you have not reviewed or cannot explain. If assistance produces
something you do not understand, investigate it, reduce the scope, or ask a
specific question in a draft before presenting it as ready to merge.

## Sources and licensing

Cite mathematical sources and retain license and author credits for adapted
work. Follow the applicable [licenses](LICENSES.md). Maintainer-only publication
and release procedures are in the
[maintenance guide](.github/MAINTAINERS.md#local-publication).
