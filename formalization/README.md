# AOCM in Lean

The library formalizes the manuscript's mathematical definitions and results.
The [paper map](paper-map.json) records their corresponding declarations.

## Build

Install the pinned Lean toolchain, then run from this directory:

```sh
lake exe cache get
lake build
```

The default targets are the library (`AOCM`), interface tests (`AOCMTest`) and
axiom audit (`AOCMChecks`). Lean and dependency versions are pinned in
`lean-toolchain` and `lake-manifest.json`.
See the [build guide](../docs/BUILDING.md) for full verification and documentation.

## Using the library

Import `AOCM` or select a subject module.

| Import | Purpose |
| --- | --- |
| `AOCM.Evolution.LocalMotion` | Evolution models and motions on a state manifold. |
| `AOCM.Evolution.Continuation` | Maximal motion, continuation and completeness. |
| `AOCM.Evolution.FirstIntegral` | Observable rates and conservation. |
| `AOCM.Evolution.Work` | Finite-interval work balance and passive cyclic-work bounds. |
| `AOCM.Evolution.Identification` | Identification of a field from all its local motions. |
| `AOCM.Force.NewtonianModel` | Newtonian models and evolution. |
| `AOCM.Lagrangian.Model` | Variational models and regular realization. |
| `AOCM.Lagrangian.Noether` | Noether momentum and fixed-time configuration symmetries. |
| `AOCM.Hamiltonian.EvolutionModel` | Cotangent Hamiltonian models. |
| `AOCM.Constraints.EvolutionModel` | Ideal holonomic models. |
| `AOCM.Particles.EvolutionModel` | Finite-particle models. |
| `AOCM.Models.Realization` | Realizations and comparisons of models. |
| `AOCM.Models.RodForest.Model` | Rail-supported systems assembled from supplied data. |

The [usage guide](docs/USAGE.md) covers construction, constraints, applied forces
and applications. The [architecture guide](ARCHITECTURE.md) describes module
boundaries; [contribution conventions](../CONTRIBUTING.md#lean-conventions)
apply to library changes.

## Scope

`EvolutionModel` bundles a finite-dimensional state manifold, a nonempty open
time–state domain, and a clock-normalized field with local existence and
uniqueness of classical C¹ motions. Ambient field continuity is not required.
Second-order mechanics adds the tangent-state interpretation and the
configuration–velocity condition. Force, energy and momentum require
additional mechanical data.

A mechanical model supplies data within a formulation with a fixed principle.
`P.IsMotion` applies that principle; `P.Motion I` collects the admissible
histories satisfying it. With `open scoped AOCM`, `E ⤇ P` states exact motion
correspondence through the prescribed lift. The internal `MotionSpecification`
helper supports these proofs without adding data to the mechanical model.

Regular Lagrangians admit evolution realizations; singular Lagrangians are
valid model data but need not admit such a realization on their full domain.
Legendre correspondence uses inverse branches, or a global state-space map
under hyperregularity. Neither local determinism nor a global state-space
correspondence implies global-in-time existence. Equal motions need not
identify masses, forces or observables.

These are model classes within existing mathematics. Physical interpretation
and applicability remain separate questions. Moving and nonholonomic
constraints, singular dynamics, impacts, memory and continuum models require
further constructions. See the manuscript's
[conclusion](../paper/sections/conclusion.tex).

## Verification

The tracked [paper map](paper-map.json) records reviewed manuscript correspondence.
`checked-baseline.json` protects declaration names and admission status;
`deferred-proofs.json` is empty. Independent interface contracts check selected
public statements. Changes to definitions and hypotheses require review.

Builds generate the following records; they are not submitted with contributions.

| File | Record |
| --- | --- |
| `validation/last-run.json` | Checked source hashes and toolchain. |
| `validation/axioms.json` | Compiled axiom dependencies. |
| `validation/comparator.json` | Export and kernel replay, with checked scope and source hashes. |
| `validation/architecture.json` | Module dependency graph. |

The permitted logical axioms are `propext`, `Classical.choice` and `Quot.sound`.
CI performs a fresh admission audit and builds the interface tests. Publication
builds also replay the exported library with Comparator before publishing its
verification status. Kernel checking verifies encoded statements; agreement
with manuscript statements requires separate review.

## Independent submission statements

[`Palomar/Challenge.lean`](Palomar/Challenge.lean) independently states a
Euclidean scalar-mass specialization of the Newtonian–Lagrangian–Hamiltonian
correspondence. [`Palomar/Solution.lean`](Palomar/Solution.lean) connects those
statements to this library. These modules are separate from the default library
and admission-audit targets; deliberate statement holes occur only in the
Challenge. The [metadata](formalization.yaml) identifies the submitted scope and
review limitations. See the [preparation checks](../docs/BUILDING.md#palomar-preparation).
The [source snapshot](https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics/tree/palomar-correspondence-v0.1)
includes the local Lean, NanoDa and con-ron verification records.
Its [official preflight](https://github.com/Deep0Thinking/Axiomatization-of-Classical-Mechanics/actions/runs/46546248372)
passed, and the snapshot has been submitted to Palomar. It is not yet registered.
