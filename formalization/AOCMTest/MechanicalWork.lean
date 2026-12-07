/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Work
public import AOCM.Force.NewtonianModel

/-!
# Manuscript contracts for mechanical work

These statements use native Newtonian and ideal holonomic motions and the actual
force covectors. They retain parameter work, compare the original stored energy,
and state the rod-forest bound as a net ambient work integral.
-/

@[expose] public section

noncomputable section
open AOCM
open scoped Manifold ContDiff

-- Covariant Newton's law supplies the motion hypothesis; the finite-work theorem
-- requires neither a globally defined potential nor a global-in-time motion.
example (P : NewtonianModel) (V : PotentialDecompositionOn P.force)
    (hmetric : P.connection.IsMetricCompatible P.massMetric)
    (Fin Fout Fd : GeneralizedForceLaw P.domain)
    (hsplit : ∀ z, V.residual.toFun z = Fin.toFun z - Fout.toFun z + Fd.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : P.IsMotion γ)
    (a b : I.Point) :
    I.integral (fun t => Fout.toFun (γ.stateHistory t) (γ.history.velocity t)) a b =
      I.integral (fun t => Fin.toFun (γ.stateHistory t) (γ.history.velocity t)) a b +
      I.integral (fun t => V.potential.timeDerivative t.val (γ.history t)) a b +
      V.mechanicalEnergy P.massMetric (γ.stateHistory a) -
      V.mechanicalEnergy P.massMetric (γ.stateHistory b) -
      I.integral (fun t => -Fd.toFun (γ.stateHistory t) (γ.history.velocity t)) a b := by
  have hm : γ.IsMotion (P.massMetric.lawOfForce P.connection P.force) :=
    (P.isMotion_iff_Newton γ).mpr hγ
  have h := V.work_balance P.massMetric P.connection hmetric Fin Fout Fd hsplit γ hm a b
  have hneg : I.integral
      (fun t => -Fd.toFun (γ.stateHistory t) (γ.history.velocity t)) a b = -Fd.work γ a b := by
    unfold TimeInterval.integral GeneralizedForceLaw.work
    have he : I.extend (fun t => -Fd.toFun (γ.stateHistory t) (γ.history.velocity t)) =
        fun t => -(I.extend (Fd.power ∘ γ.stateHistory) t) := by
      funext t
      simp only [TimeInterval.extend]
      split <;> rfl
    rw [he, intervalIntegral.integral_neg]
    rfl
  rw [hneg]
  change Fout.work γ a b = Fin.work γ a b + V.parameterWork γ a b +
    V.mechanicalEnergy P.massMetric (γ.stateHistory a) -
    V.mechanicalEnergy P.massMetric (γ.stateHistory b) - (-Fd.work γ a b)
  rw [h]
  ring

-- The constructed forest's work identity is expressed directly in the original
-- ambient drive covectors, potential and particle velocities.
example {r e : ℕ} (P : RodForest.MechanicalData r e)
    (Fin Fout : GeneralizedForceLaw P.ambientDomain)
    (hsplit : ∀ z, P.drive.toFun z = Fin.toFun z - Fout.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (a b : I.Point) :
    I.integral (fun t => Fout.toFun (P.ambientState (γ.stateHistory t))
      (P.velocity (γ.stateHistory t))) a b =
    I.integral (fun t => Fin.toFun (P.ambientState (γ.stateHistory t))
      (P.velocity (γ.stateHistory t))) a b +
    I.integral (fun t => P.ambientPotential.timeDerivative t.val
      (P.position (γ.stateHistory t))) a b +
    P.energy (γ.stateHistory a) - P.energy (γ.stateHistory b) -
    I.integral (fun t => ∑ i, P.drag i *
      ‖Particles.component (r + e) 3 i (P.velocity (γ.stateHistory t))‖ ^ 2) a b := by
  have h := P.work_balance Fin Fout hsplit γ hγ a b
  rw [P.parameterWork_eq_ambient γ a b] at h
  change P.ambientWork Fout γ a b = P.ambientWork Fin γ a b +
    I.integral (fun t => P.ambientPotential.timeDerivative t.val
      (P.position (γ.stateHistory t))) a b +
    P.energy (γ.stateHistory a) - P.energy (γ.stateHistory b) - P.dissipatedWork γ a b
  rw [h]
  ring

-- The paper's cyclic inequality uses the net output covector, not a new choice
-- of state lift or an assumption that zero position change restores the energy.
example {r e : ℕ} (P : RodForest.MechanicalData r e)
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
