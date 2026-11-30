# AOCM

This source snapshot prepares a Euclidean natural-mechanics correspondence for
[Palomar](https://palomar-registry.org/). It contains the Lean library, interface
tests, independent statements and proofs, and verification tools.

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
