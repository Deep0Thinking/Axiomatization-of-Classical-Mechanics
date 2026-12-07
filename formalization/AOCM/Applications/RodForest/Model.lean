/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Geometry
public import AOCM.Applications.RodForest.Interactions
public import AOCM.Constraints.EvolutionModel
public import AOCM.Constraints.PotentialDomain
public import AOCM.Particles.AppliedForces

/-!
# Mechanical systems assembled on rail-supported rod forests

A specification supplies geometry, positive masses, an admitted ambient base
domain, potential, viscous coefficients and an independently specified C¹
drive. A compatible position proves nonemptiness. No evolution field, force
decomposition, regular constraint certificate or reaction is assumed.

## Rod forests and their limits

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
forced correspondences. `Applications.RodForest.Cartesian` identifies the reaction
Gram matrix as `J M⁻¹ Jᵀ` and computes the rail and rod curvature terms.

`Applications.CartChain.ForestModel` supplies the five-particle case `r = 2`, `e = 3`.
Its derived rest criterion requires the tangential drive to vanish; supports
may balance a normal force.

Rails and rods are fixed bilateral constraints. Domain intersections need
admitted witnesses; no extension through excluded collisions is assumed.
Unique maximal motion and energy balance do not imply collision avoidance,
completeness or stability. Moving constraints, impacts and nonholonomic systems
require further interfaces.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest

/-- Independent mechanical data for a finite rail-supported rod forest.
The witness certifies admission; it does not select a particular solution. -/
structure MechanicalData (r e : ℕ) where
  geometry : Geometry r e
  mass : Fin (r + e) → ℝ
  mass_pos : ∀ i, 0 < mass i
  ambientBaseDomain : PotentialDomain (Ambient r e)
  ambientPotential : SmoothPotentialOn ambientBaseDomain
  drag : Fin (r + e) → ℝ
  drag_nonneg : ∀ i, 0 ≤ drag i
  drive : GeneralizedForceLaw ambientBaseDomain.evolutionDomain
  witnessTime : ℝ
  witness : E r e
  witness_constraint : geometry.equations witness = 0
  witness_admitted : (witnessTime, witness) ∈ ambientBaseDomain.openSet

namespace MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

/-- The regular-level manifold constructed from the supplied rail and rod equations. -/
abbrev configuration : ConfigurationManifold.{0} :=
  P.geometry.configuration P.witness P.witness_constraint

/-- The actual embedding into ambient particle space. -/
abbrev constraint : HolonomicConstraint P.configuration (Ambient r e) :=
  P.geometry.constraint P.witness P.witness_constraint

/-- All rail and rod equations, with the proved combined regularity certificate. -/
abbrev constraints : ConstraintEquations P.constraint (r * 2 + e) :=
  P.geometry.constraintEquations P.witness P.witness_constraint

@[simp] theorem configuration_dim : P.configuration.dim = r + 2 * e :=
  P.geometry.configuration_dim P.witness P.witness_constraint

/-- The ambient witness lifts to the constructed configuration manifold. -/
def witnessConfiguration : P.configuration.Carrier :=
  (P.geometry.exists_configuration_of_equations P.witness P.witness_constraint
    P.witness P.witness_constraint).choose

@[simp] theorem witnessConfiguration_image :
    P.constraint.toFun P.witnessConfiguration = P.witness :=
  (P.geometry.exists_configuration_of_equations P.witness P.witness_constraint
    P.witness P.witness_constraint).choose_spec

/-- Constraint admission is nonempty because the supplied witness satisfies both conditions. -/
theorem admitted_nonempty :
    ∃ x : ℝ × P.configuration.Carrier, (x.1, P.constraint.toFun x.2) ∈
      P.ambientBaseDomain.openSet := by
  refine ⟨(P.witnessTime, P.witnessConfiguration), ?_⟩
  rw [P.witnessConfiguration_image]
  exact P.witness_admitted

/-- The inverse image of the supplied ambient base domain. -/
def baseDomain : PotentialDomain P.configuration :=
  P.constraint.pullbackBaseDomain P.ambientBaseDomain P.admitted_nonempty

/-- All tangent velocities over the admitted constrained time–position pairs. -/
abbrev domain := P.baseDomain.evolutionDomain

/-- All ambient velocities over the admitted ambient base points. -/
abbrev ambientDomain := P.ambientBaseDomain.evolutionDomain

/-- The embedded state uses the actual differential of the constraint inclusion. -/
def ambientState (z : P.domain.Point) : P.ambientDomain.Point :=
  P.constraint.admittedStateMap P.domain P.ambientDomain (fun w => w.property) z

/-- Embedded ambient particle positions. -/
def position (z : P.domain.Point) : E r e := P.constraint.toFun (P.domain.configuration z)

/-- Embedded ambient particle velocities. -/
def velocity (z : P.domain.Point) : E r e :=
  P.constraint.differential (P.domain.configuration z) (P.domain.velocity z)

/-- The ambient kinetic metric is constructed from the supplied positive masses. -/
def ambientMetric : MassMetric (Ambient r e) :=
  Particles.massMetric (r + e) 3 P.mass P.mass_pos

/-- Independently prescribed drive plus particlewise viscous drag. -/
def ambientResidual : GeneralizedForceLaw P.ambientDomain :=
  (Particles.dragLaw P.ambientDomain P.drag).add P.drive

/-- The applied force is assembled before any dynamics is constructed. -/
def ambientApplied : GeneralizedForceLaw P.ambientDomain :=
  P.ambientPotential.forceWithResidual P.ambientBaseDomain.covers_evolutionDomain
    P.ambientResidual

/-- The supplied data determine an ideal holonomic Newtonian model. -/
def mechanicalModel : HolonomicNewtonianModel 1 :=
  P.constraint.modelOfAmbient P.ambientMetric P.domain P.ambientDomain
    (fun z => z.property) P.ambientApplied.toFun P.ambientApplied.regular

/-- The intrinsic Newtonian model obtained by restriction to admissible motions. -/
def toNewtonianModel : NewtonianModel := P.mechanicalModel.toNewtonianModel

/-- The associated evolution model is derived from the certified model. -/
def toEvolutionModel : EvolutionModel := P.mechanicalModel.toEvolutionModel

/-- The constructed evolution obeys the position–velocity compatibility condition. -/
theorem toEvolutionModel_isSecondOrder :
    P.toEvolutionModel.IsSecondOrder P.configuration rfl :=
  P.mechanicalModel.toEvolutionModel_isSecondOrder

/-- Compatibility access to the configuration-motion interface. -/
abbrev model : MechanicalModel := P.mechanicalModel.model

/-- The same ambient residual is pulled back through the constraint embedding. -/
def residualModel : HolonomicNewtonianModel 1 :=
  P.constraint.modelOfAmbient P.ambientMetric P.domain P.ambientDomain
    (fun z => z.property) P.ambientResidual.toFun P.ambientResidual.regular

/-- The constrained nonconservative force retains both drag and drive. -/
abbrev residual : GeneralizedForceLaw P.domain := P.residualModel.inducedForce

/-- The potential is restricted to admitted constrained base points only. -/
def potential : SmoothPotentialOn P.baseDomain :=
  P.constraint.pullPotentialOn P.ambientPotential P.admitted_nonempty

/-- The required force decomposition follows from construction rather than an input hypothesis. -/
def potentialDecomposition : PotentialDecompositionOn P.mechanicalModel.inducedForce where
  domain := P.baseDomain
  covers := P.baseDomain.covers_evolutionDomain
  potential := P.potential.toPotential
  residual := P.residual
  equation z := by
    change (P.ambientApplied.toFun (P.ambientState z)).comp
      (P.constraint.differential (P.domain.configuration z)) =
      -P.potential.configurationDifferential (P.domain.time z) (P.domain.configuration z) +
        (P.ambientResidual.toFun (P.ambientState z)).comp
          (P.constraint.differential (P.domain.configuration z))
    erw [P.constraint.pullPotentialOn_differential P.ambientPotential
      P.admitted_nonempty (P.domain.time z) (P.domain.configuration z) z.property]
    change (-(show E r e →L[ℝ] ℝ from
      P.ambientPotential.configurationDifferential (P.domain.time z) (P.position z)) +
      (show E r e →L[ℝ] ℝ from P.ambientResidual.toFun (P.ambientState z))).comp
        (P.constraint.differential (P.domain.configuration z)) = _
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp]
    rfl

/-- Ideal constrained motions are exactly the motions of the associated evolution model. -/
theorem ideal_iff_evolution {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.toEvolutionModel.IsMotion γ.evolutionHistory :=
  P.mechanicalModel.ideal_iff_toEvolutionModel_motion γ

end MechanicalData
end AOCM.RodForest
