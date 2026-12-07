/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Model

/-!
# Energy and power of the assembled rod-forest system

The energy identity includes explicit time dependence of the supplied
potential. Nonnegative viscous coefficients alone do not imply decreasing
energy when the potential or drive supplies power.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

/-- Mechanical energy constructed from the induced mass metric and potential. -/
def energy (z : P.domain.Point) : ℝ :=
  P.potentialDecomposition.mechanicalEnergy P.mechanicalModel.metric z

/-- The energy is the sum of the actual particle kinetic energies and supplied potential. -/
theorem energy_formula (z : P.domain.Point) :
    P.energy z = (1 / 2 : ℝ) *
      (∑ i, P.mass i * ‖Particles.component (r + e) 3 i (P.velocity z)‖ ^ 2) +
      P.ambientPotential ⟨(P.domain.time z, P.position z), z.property⟩ := by
  change P.mechanicalModel.metric.kineticEnergy P.domain z +
    P.potential.toPotential.extend (P.domain.time z, P.domain.configuration z) = _
  rw [P.potential.toPotential.extend_at
    ⟨(P.domain.time z, P.domain.configuration z), z.property⟩]
  erw [P.constraint.pullPotentialOn_apply]
  change (1 / 2 : ℝ) * (P.constraint.inducedMetric P.ambientMetric).form
    (P.domain.configuration z) (P.domain.velocity z) (P.domain.velocity z) + _ = _
  rw [P.constraint.inducedMetric_apply]
  change (1 / 2 : ℝ) * (Particles.massMetric (r + e) 3 P.mass P.mass_pos).form
    (P.position z) (P.velocity z) (P.velocity z) + _ = _
  rw [Particles.massMetric_apply]
  simp only [real_inner_self_eq_norm_sq]
  rfl

/-- Residual power is the independently prescribed driving power minus viscous loss. -/
theorem residual_power (z : P.domain.Point) :
    P.residual.power z = P.drive.power (P.ambientState z) -
      ∑ i, P.drag i * ‖Particles.component (r + e) 3 i (P.velocity z)‖ ^ 2 := by
  change (Particles.linearDrag P.drag (P.velocity z) +
    (show E r e →L[ℝ] ℝ from P.drive.toFun (P.ambientState z))) (P.velocity z) = _
  rw [add_apply, Particles.linearDrag_power]
  change -(∑ i, P.drag i * ‖Particles.component (r + e) 3 i (P.velocity z)‖ ^ 2) +
    P.drive.power (P.ambientState z) = _
  ring

/-- Exact energy balance, including time-dependent potential and applied driving power. -/
theorem energy_balance (z : P.domain.Point) :
    P.model.law.observableRate P.energy z =
      P.ambientPotential.timeDerivative (P.domain.time z) (P.position z) +
        P.drive.power (P.ambientState z) -
          ∑ i, P.drag i * ‖Particles.component (r + e) 3 i (P.velocity z)‖ ^ 2 := by
  have h := P.potentialDecomposition.mechanicalEnergy_balance P.mechanicalModel.metric
    P.mechanicalModel.metric.leviCivita P.mechanicalModel.metric.leviCivita_compatible z
  change P.model.law.observableRate P.energy z =
    P.potential.timeDerivative (P.domain.time z) (P.domain.configuration z) +
      P.residual.power z at h
  erw [P.constraint.pullPotentialOn_timeDerivative P.ambientPotential
    P.admitted_nonempty (P.domain.time z) (P.domain.configuration z) z.property,
    P.residual_power] at h
  exact h.trans (by dsimp only [position]; ring)

/-- The field identity gives the actual energy derivative along every ideal motion. -/
theorem energy_balance_on_motion {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (t : I.Point) :
    TimeInterval.scalarDeriv (P.energy ∘ γ.stateHistory) t =
      P.ambientPotential.timeDerivative t.val (P.position (γ.stateHistory t)) +
        P.drive.power (P.ambientState (γ.stateHistory t)) -
          ∑ i, P.drag i * ‖Particles.component (r + e) 3 i
            (P.velocity (γ.stateHistory t))‖ ^ 2 := by
  rw [P.model.law.observableRate_on_motion P.energy
    (P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric)
    γ ((P.mechanicalModel.ideal_iff_intrinsic γ).2.mp hγ), P.energy_balance]
  rfl

/-- With no potential or driving power input, mechanical energy cannot increase. -/
theorem energy_rate_nonpos
    (hU : ∀ z : P.domain.Point,
      P.ambientPotential.timeDerivative (P.domain.time z) (P.position z) = 0)
    (hF : ∀ z : P.domain.Point, P.drive.power (P.ambientState z) = 0)
    (z : P.domain.Point) : P.model.law.observableRate P.energy z ≤ 0 := by
  rw [P.energy_balance]
  erw [hU z, hF z, zero_add, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg
    (fun i _ => mul_nonneg (P.drag_nonneg i) (sq_nonneg _)))

/-- Switching off dissipation and all power input gives a first integral. -/
theorem energy_conserved
    (hU : ∀ z : P.domain.Point,
      P.ambientPotential.timeDerivative (P.domain.time z) (P.position z) = 0)
    (hF : ∀ z : P.domain.Point, P.drive.power (P.ambientState z) = 0)
    (hη : ∀ i, P.drag i = 0) : P.model.law.IsFirstIntegral P.energy := by
  refine ⟨P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric, ?_⟩
  intro z
  rw [P.energy_balance]
  erw [hU z, hF z]
  simp [hη]

end AOCM.RodForest.MechanicalData
