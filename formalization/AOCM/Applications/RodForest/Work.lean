/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Dynamics
public import AOCM.Applications.RodForest.Energy
public import AOCM.Energy.Work

/-!
# Work accounting for driven and damped rod forests

A decomposition of the supplied ambient drive into input and output covectors
retains the potential's explicit time dependence and the actual viscous loss.
Fixed ideal support reactions contribute no work along admitted velocities.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Induced constraints retain the ambient tangent-space identifications.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

/-- The actual state embedding is smooth. -/
theorem ambientState_smooth :
    ContMDiff P.configuration.evolutionModel (Ambient r e).evolutionModel ∞ P.ambientState :=
  P.constraint.admittedStateMap_smooth P.domain P.ambientDomain (fun z => z.property)

/-- Work of a supplied ambient force on the actual constrained velocity. -/
def ambientWork (F : GeneralizedForceLaw P.ambientDomain) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (a b : I.Point) : ℝ :=
  I.integral (fun t => F.power (P.ambientState (γ.stateHistory t))) a b

/-- Viscous power lost by the actual particle velocities. -/
def dissipativePower (z : P.domain.Point) : ℝ :=
  ∑ i, P.drag i * ‖Particles.component (r + e) 3 i (P.velocity z)‖ ^ 2

/-- The prescribed nonnegative coefficients give nonnegative loss. -/
theorem dissipativePower_nonneg (z : P.domain.Point) : 0 ≤ P.dissipativePower z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (P.drag_nonneg i) (sq_nonneg _))

/-- The viscous loss is continuous on the admitted state domain. -/
theorem dissipativePower_continuous : Continuous P.dissipativePower := by
  have h : P.dissipativePower = fun z =>
      P.drive.power (P.ambientState z) - P.residual.power z := by
    funext z
    have h := P.residual_power z
    change P.residual.power z = P.drive.power (P.ambientState z) - P.dissipativePower z at h
    linarith
  rw [h]
  exact (P.drive.power_contMDiff.continuous.comp P.ambientState_smooth.continuous).sub
    P.residual.power_contMDiff.continuous

/-- Energy dissipated over a finite segment of an admitted history. -/
def dissipatedWork {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (a b : I.Point) : ℝ :=
  I.integral (P.dissipativePower ∘ γ.stateHistory) a b

/-- Constraint pullback retains the actual ambient parameter work. -/
theorem parameterWork_eq_ambient {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (a b : I.Point) :
    P.potentialDecomposition.parameterWork γ a b =
      I.integral (fun t => P.ambientPotential.timeDerivative t.val
        (P.position (γ.stateHistory t))) a b := by
  unfold PotentialDecompositionOn.parameterWork
  congr 1
  funext t
  change P.potential.timeDerivative (P.domain.time (γ.stateHistory t))
    (P.domain.configuration (γ.stateHistory t)) = _
  exact P.constraint.pullPotentialOn_timeDerivative P.ambientPotential P.admitted_nonempty
    (P.domain.time (γ.stateHistory t)) (P.domain.configuration (γ.stateHistory t))
    (γ.stateHistory t).property

/-- Finite-interval power accounting follows from the constructed ideal dynamics. -/
theorem work_balance (Fin Fout : GeneralizedForceLaw P.ambientDomain)
    (hsplit : ∀ z, P.drive.toFun z = Fin.toFun z - Fout.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (a b : I.Point) :
    P.ambientWork Fout γ a b = P.potentialDecomposition.parameterWork γ a b +
      P.ambientWork Fin γ a b + P.energy (γ.stateHistory a) -
      P.energy (γ.stateHistory b) - P.dissipatedWork γ a b := by
  let p : I.Point → ℝ := fun t => P.potential.toPotential.timeDerivative
    (P.domain.time (γ.stateHistory t)) (P.domain.configuration (γ.stateHistory t))
  let fi : I.Point → ℝ := fun t => Fin.power (P.ambientState (γ.stateHistory t))
  let fo : I.Point → ℝ := fun t => Fout.power (P.ambientState (γ.stateHistory t))
  let δ : I.Point → ℝ := P.dissipativePower ∘ γ.stateHistory
  have hp : Continuous p :=
    (P.potential.toPotential.timeDerivative_contMDiff
      P.baseDomain.covers_evolutionDomain).continuous.comp γ.stateHistory_contMDiff.continuous
  have hi : Continuous fi := Fin.power_contMDiff.continuous.comp
    (P.ambientState_smooth.continuous.comp γ.stateHistory_contMDiff.continuous)
  have ho : Continuous fo := Fout.power_contMDiff.continuous.comp
    (P.ambientState_smooth.continuous.comp γ.stateHistory_contMDiff.continuous)
  have hδ : Continuous δ := P.dissipativePower_continuous.comp
    γ.stateHistory_contMDiff.continuous
  have hbalance (t : I.Point) :
      TimeInterval.scalarDeriv (P.energy ∘ γ.stateHistory) t = (p t + fi t) - fo t - δ t := by
    rw [P.energy_balance_on_motion γ hγ t]
    have hforce := congrArg (fun f : (Ambient r e).Covector
        (P.ambientDomain.configuration (P.ambientState (γ.stateHistory t))) =>
      f (P.ambientDomain.velocity (P.ambientState (γ.stateHistory t))))
        (hsplit (P.ambientState (γ.stateHistory t)))
    change P.drive.power (P.ambientState (γ.stateHistory t)) = fi t - fo t at hforce
    have hparam : p t = P.ambientPotential.timeDerivative t.val
        (P.position (γ.stateHistory t)) := by
      change P.potential.timeDerivative (P.domain.time (γ.stateHistory t))
        (P.domain.configuration (γ.stateHistory t)) = _
      exact P.constraint.pullPotentialOn_timeDerivative P.ambientPotential P.admitted_nonempty
        (P.domain.time (γ.stateHistory t)) (P.domain.configuration (γ.stateHistory t))
        (γ.stateHistory t).property
    rw [hforce, ← hparam]
    change p t + (fi t - fo t) - δ t = _
    ring
  have h := TimeInterval.work_balance (P.energy ∘ γ.stateHistory)
    (fun t => p t + fi t) fo δ
    ((P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric).comp
      γ.stateHistory_contMDiff)
    (hp.add hi) ho hδ hbalance a b
  rw [TimeInterval.integral_add p fi hp hi a b] at h
  exact h

/-- Output work cannot exceed supplied work plus released stored energy. -/
theorem work_le_input_add_energy_drop (Fin Fout : GeneralizedForceLaw P.ambientDomain)
    (hsplit : ∀ z, P.drive.toFun z = Fin.toFun z - Fout.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (a b : I.Point) (hab : a.val ≤ b.val) :
    P.ambientWork Fout γ a b ≤ P.potentialDecomposition.parameterWork γ a b +
      P.ambientWork Fin γ a b + P.energy (γ.stateHistory a) -
      P.energy (γ.stateHistory b) := by
  rw [P.work_balance Fin Fout hsplit γ hγ a b]
  exact sub_le_self _ (TimeInterval.integral_nonneg _
    (fun t => P.dissipativePower_nonneg (γ.stateHistory t)) a b hab)

/-- A stored-energy cycle cannot export more work than the drive and parameter inputs. -/
theorem work_le_input_of_energy_eq (Fin Fout : GeneralizedForceLaw P.ambientDomain)
    (hsplit : ∀ z, P.drive.toFun z = Fin.toFun z - Fout.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (a b : I.Point) (hab : a.val ≤ b.val)
    (hreturn : P.energy (γ.stateHistory a) = P.energy (γ.stateHistory b)) :
    P.ambientWork Fout γ a b ≤ P.potentialDecomposition.parameterWork γ a b +
      P.ambientWork Fin γ a b := by
  simpa only [hreturn, add_sub_cancel_right] using
    P.work_le_input_add_energy_drop Fin Fout hsplit γ hγ a b hab

/-- Reconstructed ideal reactions perform zero work on every admitted finite segment. -/
theorem reaction_work_zero {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (a b : I.Point) :
    I.integral (fun t => P.reaction (γ.stateHistory t) (P.velocity (γ.stateHistory t))) a b = 0 := by
  simp [TimeInterval.integral, TimeInterval.extend, P.reaction_power_zero]

/-- On a stored-energy cycle, net exported ambient force work is bounded by parameter work. -/
theorem net_work_le_parameter_of_energy_eq
    (Fin Fout : GeneralizedForceLaw P.ambientDomain)
    (hsplit : ∀ z, P.drive.toFun z = Fin.toFun z - Fout.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (a b : I.Point) (hab : a.val < b.val)
    (hreturn : P.energy (γ.stateHistory a) = P.energy (γ.stateHistory b)) :
    I.integral (fun t =>
      (Fout.toFun (P.ambientState (γ.stateHistory t)) -
        Fin.toFun (P.ambientState (γ.stateHistory t)))
        (P.velocity (γ.stateHistory t))) a b ≤
      I.integral (fun t => P.ambientPotential.timeDerivative t.val
        (P.position (γ.stateHistory t))) a b := by
  have h := P.work_le_input_of_energy_eq Fin Fout hsplit γ hγ a b hab.le hreturn
  rw [P.parameterWork_eq_ambient γ a b] at h
  have hi : Continuous (fun t => Fin.power (P.ambientState (γ.stateHistory t))) :=
    Fin.power_contMDiff.continuous.comp
      (P.ambientState_smooth.continuous.comp γ.stateHistory_contMDiff.continuous)
  have ho : Continuous (fun t => Fout.power (P.ambientState (γ.stateHistory t))) :=
    Fout.power_contMDiff.continuous.comp
      (P.ambientState_smooth.continuous.comp γ.stateHistory_contMDiff.continuous)
  change I.integral (fun t => Fout.power (P.ambientState (γ.stateHistory t)) -
    Fin.power (P.ambientState (γ.stateHistory t))) a b ≤ _
  rw [TimeInterval.integral_sub _ _ ho hi a b]
  change P.ambientWork Fout γ a b - P.ambientWork Fin γ a b ≤ _
  linarith

end AOCM.RodForest.MechanicalData
