# Using the mechanical models

Import `AOCM` or the subject modules below. A model supplies mechanical data;
its formulation fixes the principle selecting motions. Evolution is then
constructed under the hypotheses required by that model.

## Models

| Type | Native motion | Evolution requirement |
| --- | --- | --- |
| `NewtonianModel` | Admitted C² history satisfying the covariant Newton equation. | Bundled metric, connection and C¹ force. |
| `LagrangianModel` | Admitted C² history stationary under fixed-endpoint variations. | `h : P.IsRegular`. |
| `CotangentHamiltonianModel` | Admitted C¹ phase history satisfying the symplectic equation. | Bundled smooth Hamiltonian. |
| `HolonomicNewtonianModel n` | Admitted C² history satisfying ambient Newton balance with an ideal reaction. | `Fact (1 ≤ n)`. |
| `Particles.Model N d` | Admitted C² history satisfying the component Newton equations. | Bundled positive masses and C¹ forces. |

Use `P.IsMotion` for the law condition and `P.Motion I` for its derived
motion family. `P.toEvolutionModel` constructs the common evolution model.
Particle and holonomic models also expose `toNewtonianModel`.
Their data remain available for energy, force and reaction calculations.

Import `AOCM.Models.Realization` and use `open scoped AOCM` for `E ⤇ P`.
Realization means exact correspondence through the prescribed lift.
`toEvolutionModel_motion_iff` gives the motion criterion;
`motionEquiv` supplies the bijection, and `motionEquiv_curve` identifies
the lifted curve. Configuration histories use `.evolutionHistory`;
Hamiltonian models use `P.liftHistory`.

| History interface | Values |
| --- | --- |
| `ConfigurationHistory.timeStateHistory` | Time, configuration and velocity. |
| `AdmissibleHistory.timeStateHistory` | Those values restricted to the admitted domain. |
| `AdmissibleHistory.evolutionHistory` | The admitted lift bundled as a C¹ map. |
| `EvolutionModel.Motion.timeStateHistory` | The admitted trajectory, equal to `.curve`. |
| `EvolutionModel.Motion.stateHistory` | The state curve with the clock omitted. |

The natural Newtonian–Lagrangian correspondence uses the mass metric's
Levi–Civita connection and a potential force. Legendre correspondence uses
an admitted inverse branch; hyperregularity gives a global state-space map,
not global-in-time existence. Equal motions do not identify all mechanical
data or observables.

A singular Lagrangian may be supplied as model data, but regular realization
does not apply. `VariationalExamples.singularModel_not_realizedBy` gives
a model without a full-domain evolution realization. A smaller constraint
space may permit a different description.

## Evolution

`EvolutionField` requires the unit clock condition, without ambient continuity.
`EvolutionModel` adds `HasLocalExistence` and `HasLocalUniqueness` for classical
C¹ integral curves. `EvolutionField.hasLocalExistence_iff` and
`EvolutionField.hasLocalUniqueness_iff` identify the germ conditions with
clock-normalized local motions.

Every model has unique maximal motions. Completeness, continuous dependence
and a uniform nearby lifetime are separate properties.

| Property | Use |
| --- | --- |
| `IsC1` | Sufficient for local determinism and C² state histories. |
| `IsLocallyLipschitz` | Sufficient for local determinism and uniform nearby existence. |
| `HasUniformLocalExistence` | Additional common lifetime used in compact continuation. |
| `IsContinuous` | Optional ambient continuity; not a model requirement. |

The Lean Lipschitz certificate concerns the full field in extended time–state
charts. It is stronger than continuity in time and locally uniform state
Lipschitz bounds. General Peano existence and continuous dependence from
continuity plus uniqueness are not yet formalized.

`Examples.LowRegularity` and `Examples.DiscontinuousEvolution` construct
deterministic models by explicit solutions. `Examples.NortonEvolution`
proves nonuniqueness for a raw field. Failure of a sufficient regularity
condition alone does not prove nonuniqueness.

Use `Evolution.Continuation`, `FirstIntegral` and `Dissipation` for general
state results. Identification from all local motions requires a fixed state
space, domain and clock and uses local existence. It does not identify
mechanical parameters from finite observations.

## Particles

A construction from supplied data typically proceeds as follows:

1. Choose `Particles.Configuration N d` and positive masses for
   `Particles.massMetric`. Gravitational couplings are independent inputs.
2. Supply an open domain and an admitted witness. `Particles.pairDomain`
   excludes selected coincidences while admitting all velocities over its base.
3. Assemble `SmoothPotentialOn` values with `scalarSpringPotential`,
   `centralSpringPotential`, `inverseDistancePotential`, and finite sums.
   The latter two potentials require nonzero displacement.
4. Add residual forces using `dragLaw`, `driveLaw`, `covectorLaw`,
   `GeneralizedForceLaw.add` and `.sum`.
5. Use `U.newtonianModel hD R g conn`, where `hD` proves potential-domain
   coverage. `decompositionWithResidual` records the force split.
   `newtonianModel_energy_balance` requires metric compatibility.

[ModelConstruction.lean](../AOCMTest/ModelConstruction.lean) assembles three
particles with attraction, springs, drag and driving.
[TwoBodyGravity.lean](../AOCM/Examples/TwoBodyGravity.lean) uses the same
potential interface for its correspondence results.

`Particles.CenterOfMass` proves affine center-of-mass motion for fixed
positive masses, reciprocal internal forces and zero external resultant.
`centerOfMass_affine_of_resultant_zero_on` needs this condition only along
the motion; `centerOfMass_constant_of_initial_momentum_zero` additionally
uses zero initial total momentum. Centrality and energy conservation are
not required. Supports and exchanged matter must be included in the accounting.

## Constraints

Supply a fixed smooth embedding `i : HolonomicConstraint Q M`.
Alternatively, prove surjectivity of the combined derivative on a nonempty
zero level and use `exists_regular_constraint` to construct the manifold,
embedding and constraint equations. Duplicate equations need not be independent.

For a potential `U : SmoothPotentialOn B`, supply a witness that the constraint
meets `B`. Then:

- `i.pullbackBaseDomain B hne` admits exactly the pairs whose embedded values
  lie in `B`.
- `i.pullPotentialOn U hne` restricts the potential and proves its configuration
  and time derivative formulas. The time formula uses the fixed embedding.
- `modelOfAmbient` constructs the holonomic model.
- `exists_admittedState` lifts initial data satisfying the constraint,
  its tangent equation and domain membership.

For a holonomic model `C`, `natural_reductionOn` identifies ideal motion
with stationarity of the reduced natural action when the applied force is
the potential force. `natural_reductionOn_energy` identifies the energy.
A proved residual split `potentialDecompositionOn` gives
`potentialDecompositionOn_balance`: `dE/dt = ∂t U + R(v)`.

### Equilibria and second variation

Rest must be admitted by the domain. `D.restStateAt` and `D.restHistory`
record this admission. `C.IsEquilibriumOn I q` is an admitted constant ideal
motion on `I`; `C.IsEquilibrium q` requires all real times.

`equilibriumOn_iff_virtualWork` and `equilibriumOn_iff_force` check every
admitted time. Their single-time criteria require constancy of the relevant
rest force. `equilibriumOn_iff_potentialCritical` additionally requires the
residual covector to vanish at rest. Zero residual power at rest is insufficient.

`B.configurationSlice t` may be empty; a witness supplies
`B.sliceConfiguration` and `U.slice t hne`.
At a critical point, `slice_minimum_test` gives the usual second-variation
criteria. Under `dU = ∑ λₐ dfₐ`, `i.second_variationOn` uses the Hessian of
the augmented potential `U − ∑ λₐ fₐ`, restricted to tangent displacements.
The Hessian of `U` alone would omit the constraint term.

These results establish equilibrium and potential-variation criteria, without
asserting stability or attraction. See
[CartChain/Reduction.lean](../AOCM/Examples/CartChain/Reduction.lean).

## Applied forces

`HolonomicNewtonianModel n` separates force regularity from smooth constraint
geometry. The order `n : ℕ∞` defaults to `⊤`; `n = 1` permits C¹ forces.
Evolution construction requires `Fact (1 ≤ n)`. Continuous force data alone
do not provide this constructor's local uniqueness.

`C.ofLE h` forgets surplus regularity without changing the force, metric,
embedding or domain. `C.ofLE_model_eq h` identifies the resulting
second-order models when both orders are at least one.

| Interface | Requirement |
| --- | --- |
| `inducedForce_regular` | Cⁿ applied force and smooth embedding; also valid for n = 0. |
| `inducedForce`, `newtonianModel`, `ideal_iff_intrinsic` | At least C¹ force. |
| `reaction_unique` | Force values and ambient balance along the history. |
| `multipliers_regular`, `reactionState_regular` | Cⁿ force, independent smooth constraints and invertible Gram matrix. |
| `constraint_acceleration`, `reactionState_ideal` | Differentiated constraints; no force derivative. |

These are sufficient hypotheses, not optimality claims.
[QuadraticDragPendulum.lean](../AOCM/Examples/QuadraticDragPendulum.lean) uses
`f_c(ω) = −cω|ω|`, which is C¹ but not C² for nonzero `c`.
Its circle model needs no global angle coordinate and has
`dE/dt = −c|ω|³`. A quadratic Rayleigh potential instead gives linear drag.

## Forced mechanics

For smooth `L : Lagrangian D` and C¹ `F : GeneralizedForceLaw D`,
`L.SatisfiesForcedEulerLagrange F γ` states
`d/dt (∂L/∂vⁱ) = ∂L/∂qⁱ + Fᵢ`.
`L.SatisfiesLagrangeDAlembert F γ` states
`δ∫ L dt + ∫ F(δq) dt = 0` for admitted fixed-endpoint variations.
`lagrangeDAlembert_iff_forcedEulerLagrange` proves their equivalence
without a velocity-Hessian assumption. Zero force recovers stationarity.

For natural systems, `F` is the residual force: the total is `−d_q U + F`.
`MassMetric.naturalOn_forced_iff_Newton` uses the Levi–Civita connection.
Holonomic `ideal_iff_forcedEulerLagrange` and `ideal_iff_lagrangeDAlembert`
retain the admitted domain and ideal-reaction hypothesis.

On a Legendre branch `B`, `B.phaseForce F` transports the force.
The phase equation is `ι_X ω = dH − β_F`, giving
`q̇ = ∂p H`, `ṗ = −∂q H + F_H`.
`Branch.forcedEulerLagrange_iff_hamiltonian` gives both directions;
`forced_reconstruct_unique` and `forced_history_bijection` reconstruct
admitted C² configuration histories from C¹ phase motions.
`PhaseForce` alone assumes no regularity; `phaseForce_regular` proves C¹
regularity for transported forces. Motion criteria alone do not supply the
hypotheses of an evolution constructor. Forcing need not preserve energy,
the symplectic form or phase volume.

`MassMetric.naturalOn_motion_iff_forcedHamiltonian` uses all velocity and
momentum fibers above an open base domain. Smaller velocity domains require
an admitted Legendre branch.

### Dissipation

A C² `RayleighPotential` gives `F_R = −d_v R` and power `−d_v R(v)`.
Nonnegative `R` alone does not imply nonpositive power.
`RayleighQuadratic` proves `R(v) = ½B(v,v)`, `F_R = −B(v,·)` and
power `−2R(v)`. Positive semidefiniteness of `B` suffices for dissipation.
`Particles.rayleighPotential_force` identifies linear drag;
`HolonomicConstraint.pullRayleigh` preserves force and power under pullback.

If a C¹ observable has rate `−δ`, with `δ` continuous and nonnegative,
`EvolutionModel.dissipation_zero_on_Icc_of_energy_eq` forces zero loss
between equal-energy endpoints. If zero loss implies zero configuration
velocity, `SecondOrderField.configuration_constant_on_Icc_of_energy_eq`
gives a constant configuration there. An observable factoring through the
tangent state also yields a periodic-state obstruction via
`configuration_constant_of_periodic_state_of_factorization`.
The clock itself is never periodic. No energy lower bound is required;
convergence is a further question.

Sources: [Marsden and West, §§3.1.1–3.1.3](https://www.cds.caltech.edu/~marsden/bib/2001/09-MaWe2001/MaWe2001.pdf)
for forced variational mechanics, and
[López-Gordón, §10](https://arxiv.org/html/2107.03780) for Rayleigh dissipation.
The latter's resistance covector has the opposite sign to the applied force here.

## Finite-interval work

`Evolution.Work` integrates power along an actual motion on any state manifold.
For continuous powers and C¹ stored energy, `EvolutionModel.work_balance`
integrates `ΓH = Pin − Pout − δ`. `work_le_input_add_energy_drop` retains
the available stored energy; `work_le_input_of_energy_eq` gives `Wout ≤ Win`
when endpoint energies agree and `δ ≥ 0`. Endpoints belong to the motion's
admitted interval; global existence is not required.

`Energy.Work` derives the mechanical identity from a potential decomposition
and a metric-compatible reference connection. The residual-force split is
`Fin − Fout + Fd`: the actual load is `−Fout`, and passivity requires
`Fd.power ≤ 0`. `parameterWork` includes the explicit time derivative of the
potential. Omitting this input or replacing energy return with position return
would change the theorem's hypotheses.

`Models.RodForest.Work` applies the identity to the supplied ambient drive and
actual viscous loss. Its `work_balance` and `work_le_input_of_energy_eq`
include parameter work; `reaction_work_zero` verifies that fixed ideal supports
contribute no work along admitted velocities.

## Applications

| System | Entry points |
| --- | --- |
| Simple pendulum | `Models.Pendulum`, `Examples.Holonomic` |
| Quadratic-drag pendulum | `Examples.QuadraticDragPendulum`, `QuadraticDragVariational`, `QuadraticDragObstruction` |
| Prescribed gravitational field | `Models.Gravity` |
| Two-body gravity | `Examples.TwoBodyGravity` |
| Rail-supported rod forests | `Models.RodForest.Model`, `Dynamics`, `Energy`, `Work`, `Correspondence`, `Cartesian` |
| Cart–pendulum specialization | `Examples.CartChain.ForestModel`, `Reduction`, `Forced` |

`RodForest.Geometry r e` supplies `r > 0` carts on parallel rails and
`e` particles, each connected to an earlier parent by a positive-length rod.
Branching is allowed. `Geometry.equations_regular` proves independence of
the `2r + e` equations, including collinear configurations. A witness gives
a manifold of dimension `r + 2e`. Closed rod loops and extra nonroot rail
constraints require another rank proof.

`RodForest.Interactions` assembles springs and gravitational potentials on
an open domain excluding specified coincidences. Interaction graphs may have
cycles because their edges are forces, not rigid constraints. The model adds
positive masses, nonnegative drag, a drive and an admitted witness. Its
constructors give dynamics, maximal motions, reactions, energy balance and
forced correspondences. `RodForest.Cartesian` identifies the reaction
Gram matrix as `J M⁻¹ Jᵀ` and computes the rail and rod curvature terms.

`CartChain.ForestModel` supplies the five-particle case `r = 2`, `e = 3`.
Its derived rest criterion requires the tangential drive to vanish; supports
may balance a normal force.

Rails and rods are fixed bilateral constraints. Domain intersections need
admitted witnesses; no extension through excluded collisions is assumed.
Unique maximal motion and energy balance do not imply collision avoidance,
completeness or stability. Moving constraints, impacts and nonholonomic systems
require further interfaces.

## Verification

From `formalization/`, build the relevant interface contracts:

```sh
lake build AOCMTest.ModelConstruction AOCMTest.ConstrainedDomains
lake build AOCMTest.ConstraintRegularity AOCMTest.ForcedMechanics AOCMTest.Dissipation
lake build AOCMTest.CartChain AOCMTest.RodForest AOCMTest.RodForestMechanics
lake build AOCMTest.Work AOCMTest.WorkContracts AOCMTest.MechanicalWork
```

These test construction, domain admission, constraint rank, reactions, balances
and motion correspondence. Use the [build guide](../../docs/BUILDING.md) for
full validation.
