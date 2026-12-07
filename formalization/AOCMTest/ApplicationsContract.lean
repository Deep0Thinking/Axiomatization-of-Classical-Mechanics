/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.ForestModel
public import AOCM.Applications.RodForest.Cartesian

/-!
# Cartesian and mechanical contracts for the assembled applications

The tests start from the physical specifications. They require the actual
Cartesian derivatives, the stated cart potential and the prescribed drive and
drag coefficients, without an assumed force formula or energy identity.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- The ambient particle spaces and their packaged tangent fibers are definitionally identical.
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.ApplicationsContract
open AOCM

/-- The constraint curvature is computed from the Jacobian of the original rod equations. -/
example {r e : ℕ} (P : RodForest.MechanicalData r e) (x u : RodForest.E r e) (j : Fin e) :
    fderiv ℝ (fun y : RodForest.E r e =>
      P.jacobian y u (RodForest.Geometry.indexEquiv (.inr j))) x u =
        ‖P.geometry.link j u‖ ^ 2 := by
  rw [P.jacobian_second_derivative]
  simp [RodForest.MechanicalData.curvature]

/-- Rail equations have no second-derivative constraint term. -/
example {r e : ℕ} (P : RodForest.MechanicalData r e) (x u : RodForest.E r e)
    (i : Fin r) (a : Fin 2) :
    fderiv ℝ (fun y : RodForest.E r e =>
      P.jacobian y u (RodForest.Geometry.indexEquiv (.inl (i, a)))) x u = 0 := by
  rw [P.jacobian_second_derivative]
  simp [RodForest.MechanicalData.curvature]

/-- The reconstructed reaction performs the transpose-Jacobian work in ambient coordinates. -/
example {r e : ℕ} (P : RodForest.MechanicalData r e) (z : P.domain.Point)
    (w : RodForest.E r e) :
    P.reaction z w =
      inner ℝ (WithLp.toLp 2 (P.multipliers z))
        (fderiv ℝ P.geometry.equations (P.position z) w) := by
  rw [P.reaction_cartesian, ContinuousLinearMap.adjoint_inner_left, P.jacobian_eq_fderiv]

open CartChainBenchmark

/-- The generic forest energy contains every original cart interaction, with its original coefficient. -/
example (P : Parameters) (z : P.forestData.domain.Point) :
    P.forestData.energy z =
      (1 / 2 : ℝ) * (∑ i, P.mass i * ‖pos i (P.forestData.velocity z)‖ ^ 2) +
      (P.uniformGravity * (∑ i, P.mass i * coord i 2 (P.forestData.position z)) +
        (∑ i : Fin 2, P.groundStiffness i / 2 *
          (coord (cart i) 0 (P.forestData.position z) - P.groundCenter i) ^ 2) +
        P.springStiffness / 2 *
          (‖separation 4 1 (P.forestData.position z)‖ - P.springLength) ^ 2 +
        ∑ ij ∈ pairs, -(P.gravitationalConstant * P.mass ij.1 * P.mass ij.2) /
          ‖separation ij.1 ij.2 (P.forestData.position z)‖) := by
  rw [P.forestData_energy]
  rfl

/-- The physical Cartesian velocities give precisely the prescribed driving power and viscous loss. -/
example (P : Parameters) {I : TimeInterval}
    (γ : AdmissibleHistory P.forestData.domain I)
    (hγ : P.forestData.mechanicalModel.IsIdealMotion γ) (t : I.Point) :
    TimeInterval.scalarDeriv (P.forestData.energy ∘ γ.stateHistory) t =
      P.driveAmplitude * Real.cos (P.driveFrequency * t.val) *
        coord 0 0 (IntervalCoordinates.velocity
          (P.forestData.constraint.mapHistory γ.history) t) -
      ∑ i, P.drag i * ‖pos i (IntervalCoordinates.velocity
        (P.forestData.constraint.mapHistory γ.history) t)‖ ^ 2 := by
  rw [P.forestData_energy_balance γ hγ t]
  rw [show IntervalCoordinates.velocity
    (P.forestData.constraint.mapHistory γ.history) t =
      P.forestData.velocity (γ.stateHistory t) from
        P.forestData.constraint.mapHistory_velocity γ.history t]

/-- Zero drive and drag alone imply constancy of the original physical cart energy. -/
example (P : Parameters) (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0)
    {I : TimeInterval} (γ : AdmissibleHistory P.forestData.domain I)
    (hγ : P.forestData.mechanicalModel.IsIdealMotion γ) (s t : I.Point) :
    ((1 / 2 : ℝ) * (∑ i, P.mass i *
      ‖pos i (P.forestData.velocity (γ.stateHistory s))‖ ^ 2) +
        P.potentialValue (P.forestData.position (γ.stateHistory s))) =
    ((1 / 2 : ℝ) * (∑ i, P.mass i *
      ‖pos i (P.forestData.velocity (γ.stateHistory t))‖ ^ 2) +
        P.potentialValue (P.forestData.position (γ.stateHistory t))) := by
  simpa only [P.forestData_energy] using
    P.forestData_energy_constant hA hη γ hγ s t

end AOCMTest.ApplicationsContract
