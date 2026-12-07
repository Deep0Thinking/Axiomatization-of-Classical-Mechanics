/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Potential
public import AOCM.Constraints.EvolutionModel
public import AOCM.Particles.AppliedForces

/-!
# Applied forces and the complete cart–pendulum model

Conservative forces are the negative differential of the displayed potential.
Linear drag and the horizontal periodic drive are independent applied forces.
The concrete holonomic model constructs an evolution model and proves
its second-order property on the specified configuration manifold.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Cartesian tangent and cotangent fibers have their native vector-space operations.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.CartChainBenchmark

local instance : ChartedSpace E Ambient.Carrier :=
  inferInstanceAs (ChartedSpace Ambient.ModelSpace Ambient.Carrier)

local instance : ChartedSpace Ambient.ModelSpace E :=
  inferInstanceAs (ChartedSpace E E)

namespace Parameters
variable (P : Parameters)

/-- The prescribed longitudinal drive on cart zero. -/
def drive (t : ℝ) : ℝ := P.driveAmplitude * Real.cos (P.driveFrequency * t)

/-- Drag plus drive, as an ambient covector acting on virtual displacements. -/
def ambientResidualValue (z : P.ambientDomain.Point) : E →L[ℝ] ℝ :=
  Particles.linearDrag P.drag (P.ambientDomain.velocity z) +
    Particles.harmonicDrive (coord 0 0) P.driveAmplitude P.driveFrequency (P.ambientDomain.time z)

theorem ambientResidualValue_smooth :
    ContMDiff Ambient.evolutionModel 𝓘(ℝ, E →L[ℝ] ℝ) ∞ P.ambientResidualValue :=
  (Particles.linearDrag_onStates_smooth P.ambientDomain P.drag).add
    (Particles.harmonicDrive_onStates_smooth P.ambientDomain
      (coord 0 0) P.driveAmplitude P.driveFrequency)

/-- The residual is smooth in the actual ambient cotangent bundle. -/
theorem ambientResidual_regular :
    ContMDiff Ambient.evolutionModel Ambient.cotangentModel ∞
      (fun z : P.ambientDomain.Point =>
        (⟨P.ambientDomain.configuration z, P.ambientResidualValue z⟩ : Ambient.CotangentBundle)) :=
  Particles.covector_regular P.ambientDomain le_rfl _ P.ambientResidualValue_smooth

/-- The complete ambient force, independently specified before constructing any dynamics. -/
def ambientAppliedValue (z : P.ambientDomain.Point) : E →L[ℝ] ℝ :=
  -(show E →L[ℝ] ℝ from P.ambientPotential.configurationDifferential
      (P.ambientDomain.time z) (P.ambientDomain.configuration z)) + P.ambientResidualValue z

/-- The complete applied force has the regularity required by holonomic models. -/
theorem ambientApplied_regular :
    ContMDiff Ambient.evolutionModel Ambient.cotangentModel ∞
      (fun z : P.ambientDomain.Point =>
        (⟨P.ambientDomain.configuration z, P.ambientAppliedValue z⟩ : Ambient.CotangentBundle)) :=
  covector_add_regular _ _
    (P.ambientPotential.conservativeForce_regular P.ambientBaseDomain.covers_evolutionDomain)
    P.ambientResidual_regular

/-- The concrete model contains all five masses, all seven constraints and all applied forces. -/
def mechanicalModel : HolonomicNewtonianModel :=
  P.constraint.modelOfAmbient P.ambientMetric P.domain P.ambientDomain
    (fun z => z.property) P.ambientAppliedValue P.ambientApplied_regular

/-- The evolution model constructed from the complete cart–pendulum model. -/
def toEvolutionModel : EvolutionModel := P.mechanicalModel.toEvolutionModel

/-- Cart–pendulum evolution satisfies the configuration-velocity condition. -/
theorem toEvolutionModel_isSecondOrder :
    P.toEvolutionModel.IsSecondOrder P.configuration rfl :=
  P.mechanicalModel.toEvolutionModel_isSecondOrder

/-- Compatibility access to the common evolution with its second-order certificate. -/
abbrev model : MechanicalModel := P.mechanicalModel.model

/-- A model used only to pull the residual covector back to the constraint manifold. -/
def residualModel : HolonomicNewtonianModel :=
  P.constraint.modelOfAmbient P.ambientMetric P.domain P.ambientDomain
    (fun z => z.property) P.ambientResidualValue P.ambientResidual_regular

/-- Drag and drive pulled back to the actual constraint velocities. -/
abbrev residual : GeneralizedForceLaw P.domain := P.residualModel.inducedForce

/-- The applied force acts by the displayed gravity/spring differential, drag and drive. -/
theorem applied_eq (z : P.domain.Point) :
    P.mechanicalModel.applied z = -P.potentialDifferential (P.position z) +
      P.ambientResidualValue (P.ambientState z) := by
  have h := P.ambientPotential_differential (P.domain.time z) (x := P.position z) z.property
  exact congrArg (fun α : E →L[ℝ] ℝ => -α + P.ambientResidualValue (P.ambientState z)) h

/-- Residual power is supplied driving power minus the sum of viscous losses. -/
theorem residual_power (z : P.domain.Point) :
    P.residual.power z = P.drive (P.domain.time z) * coord 0 0 (P.velocity z) -
      ∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2 := by
  change P.ambientResidualValue (P.ambientState z) (P.velocity z) = _
  change (Particles.linearDrag P.drag (P.velocity z) +
    Particles.harmonicDrive (coord 0 0) P.driveAmplitude P.driveFrequency (P.domain.time z))
      (P.velocity z) = _
  rw [add_apply, Particles.linearDrag_power, Particles.harmonicDrive_power]
  change -(∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2) +
    P.drive (P.domain.time z) * coord 0 0 (P.velocity z) = _
  ring

end Parameters
end AOCM.CartChainBenchmark
