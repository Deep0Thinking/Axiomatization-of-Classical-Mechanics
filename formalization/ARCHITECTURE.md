# Library architecture

Modules follow mathematical dependencies; the manuscript has its own
expository order. `paper-map.json` connects the two, and `architecture.json`
records permitted imports.

## Subjects

| Directory | Responsibility |
| --- | --- |
| `Kinematics` | Manifolds, intervals, histories and state derivatives. |
| `Evolution` | General state evolution, maximal motions, continuation, observables and identification. |
| `Dynamics` | Second-order hypotheses and configuration motions. |
| `Coordinates` | Charts, transport and history reconstruction. |
| `Geometry` | Cotangent geometry, metrics, connections and calculus. |
| `Force`, `Reference` | Newtonian construction, reference changes and identification. |
| `Energy` | Force work, kinetic energy, integrated balances and dissipation. |
| `Lagrangian` | Variations, Euler–Lagrange equations and natural systems. |
| `Hamiltonian` | Cotangent dynamics, Legendre maps and correspondences. |
| `Constraints` | Holonomic models, ideal reactions, multipliers and equilibria. |
| `Particles` | Particle forces, balances, interactions and identification. |
| `Models` | Reusable mechanical constructions and comparisons. |
| `Examples` | Applications and counterexamples; no general theory imports them. |

`Models` and `Particles` have permitted imports in both directions at the
directory level. Their actual module graph must remain acyclic.

## Public interfaces

`EvolutionField` contains a raw clock-normalized field.
`EvolutionModelOn S` adds the admitted domain and local existence and uniqueness;
`EvolutionModel` also bundles the state manifold. General evolution theory
depends on kinematics and mathlib, without mechanical model data.

`SecondOrderData` adds a configuration manifold, a tangent-state interpretation,
a C¹ certificate and the second-order condition. It stores no independent field.
`Dynamics/EvolutionResults` and `EvolutionProperties` transfer results through
configuration-history correspondence.

Concrete model modules expose parallel interfaces where their hypotheses permit:

| Interface | Role |
| --- | --- |
| `NewtonianPrinciple`, `LagrangianPrinciple`, `HamiltonianPrinciple`, `HolonomicNewtonianPrinciple` | Fixed laws on admissible histories. |
| `IsMotion`, `Motion I` | The law applied to supplied data, and its motion family. |
| `toEvolutionModel`, `toEvolutionModel_field` | Constructed evolution and its field. |
| `realizes`, `E ⤇ P` | Exact realization through the prescribed lift. |
| `toEvolutionModel_motion_iff` | Native-motion criterion under that lift. |
| `motionEquiv`, `motionEquiv_bijective`, `motionEquiv_curve` | Bijection of motions and identification of the lifted curve. |

`Evolution/MotionSpecification` is an internal shared proof interface.
Raw-field realization does not establish local determinism; the model constructor
must supply existence and uniqueness. `Models/Realization` instantiates the
interface, and `RealizationTransport` transfers restriction and maximality.
A local Legendre branch retains its domain restrictions.

## Dependency boundaries

- `Evolution` excludes mechanical models. General tests use states without
  second-order assumptions.
- `Dynamics/MaximalMotion` uses no force, energy, connection or application.
- `Energy/FirstIntegral` needs no metric; balance results add their stated
  metric, connection and force assumptions.
- `Kinematics/ScalarIntegral` supplies finite-interval calculus;
  `Evolution/Work` uses it on general state motions. `Energy/Work` derives
  mechanical accounting from the supplied potential and force decomposition.
- `Lagrangian/Basic` defines the variational problem independently. First
  variation and the fundamental lemma precede Euler–Lagrange construction.
- `Lagrangian/Noether` derives configuration-symmetry momentum balances from
  Euler–Lagrange equations and stationary action, without Hessian regularity.
- The Hamiltonian core has no force or Lagrangian dependency. Legendre and
  natural-system comparisons add those structures explicitly.
- Connection construction precedes dynamics. `Force/AccelerationComparison`
  precedes force identification; energy balance has no `Reference` dependency.
- Constraint embeddings and lifting precede reactions and multipliers.
  Construction of regular-level manifolds is separate from using a supplied
  embedded constraint.
- `Models/RodForest` separates geometry, interactions, model data, dynamics,
  energy and correspondence. Hamiltonian imports enter only in correspondence.
- Theory imports neither `Examples`, tests, audit modules nor documentation.

The architecture check enforces allowed edges, acyclicity, source-backed imports,
umbrella exports and protected entry-point dependencies. It does not establish
that every import is minimal.

## Compatibility

`MechanicalModel` abbreviates `SecondOrderData`; `.model` and
`.toMechanicalModel` expose the configuration interface. New mechanical
constructors use `.toEvolutionModel`.

`EvolutionModel.Motion` is a time–state motion.
`EvolutionModel.ConfigurationMotion` and `AOCM.Motion` have the configuration
meaning. For evolution motions, `.timeStateHistory` includes the clock and
`.stateHistory` omits it. The older `ConfigurationHistory.stateHistory` and
`AdmissibleHistory.stateHistory` include time; prefer `.timeStateHistory` or
`.evolutionHistory` in new code.

`Hamiltonian/Basic` remains a complete-core compatibility import.
The baseline protects declaration names and admission status. Interface contracts
check selected public statements; changes to definitions and hypotheses require
review. See the [contribution guide](../CONTRIBUTING.md#lean-conventions).

## Validation and documentation

`AOCM.lean`, `AOCMTest.lean` and `AOCMChecks.lean` are the default Lake targets:
library, interface tests and compiled-declaration audit.
CI runs a fresh audit of those targets, recording dependencies and source hashes
as build artifacts. `build_formalization_status.py` uses that audit and the
reviewed paper map to resolve manuscript correspondence for publication.

[Verso Blueprint](verso/README.md) and [doc-gen4](docbuild/README.md) use isolated
packages. Generated reports, Blueprint sources and documentation snapshots are
ignored build artifacts, checked against the sources used to produce them.
Build commands are in [BUILDING.md](../docs/BUILDING.md).
