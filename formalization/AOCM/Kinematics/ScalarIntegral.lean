/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.ScalarDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-interval integration and work accounting

Scalar histories are integrated between two admitted times. The entire closed
segment lies in the open time interval; values of the auxiliary extension
outside that interval do not enter the integral. A differential energy balance
gives an integrated identity and a passive work bound without a lower energy bound.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open MeasureTheory

namespace AOCM.TimeInterval

variable {I : TimeInterval}

/-- The signed integral of a scalar history between two admitted times. -/
def integral (f : I.Point → ℝ) (a b : I.Point) : ℝ :=
  ∫ t in a.val..b.val, I.extend f t

/-- A continuous history remains continuous on its original interval after extension. -/
theorem continuousOn_extend (f : I.Point → ℝ) (hf : Continuous f) :
    ContinuousOn (I.extend f) (I.openSet : Set ℝ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  simpa only [Set.domRestrict_def, I.extend_apply] using hf

/-- Every continuous scalar history is integrable between admitted times. -/
theorem intervalIntegrable_extend (f : I.Point → ℝ) (hf : Continuous f)
    (a b : I.Point) : IntervalIntegrable (I.extend f) volume a.val b.val :=
  ((continuousOn_extend f hf).mono
    (I.ordConnected.uIcc_subset a.property b.property)).intervalIntegrable

/-- Integration is additive for continuous scalar histories. -/
theorem integral_add (f g : I.Point → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : I.Point) :
    I.integral (fun t => f t + g t) a b = I.integral f a b + I.integral g a b := by
  unfold integral
  have he : I.extend (fun t => f t + g t) = fun t => I.extend f t + I.extend g t := by
    funext t
    simp only [extend]
    split <;> rfl
  rw [he, intervalIntegral.integral_add
    (intervalIntegrable_extend f hf a b) (intervalIntegrable_extend g hg a b)]

/-- Integration respects subtraction of continuous scalar histories. -/
theorem integral_sub (f g : I.Point → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : I.Point) :
    I.integral (fun t => f t - g t) a b = I.integral f a b - I.integral g a b := by
  unfold integral
  have he : I.extend (fun t => f t - g t) = fun t => I.extend f t - I.extend g t := by
    funext t
    simp only [extend]
    split <;> rfl
  rw [he, intervalIntegral.integral_sub
    (intervalIntegrable_extend f hf a b) (intervalIntegrable_extend g hg a b)]

/-- A nonnegative scalar history has nonnegative forward integral. -/
theorem integral_nonneg (f : I.Point → ℝ) (hf : ∀ t, 0 ≤ f t)
    (a b : I.Point) (hab : a.val ≤ b.val) : 0 ≤ I.integral f a b := by
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  let u : I.Point := ⟨t, I.ordConnected.out a.property b.property ht⟩
  simpa only [show t = u.val from rfl, I.extend_apply] using hf u

/-- A prescribed continuous scalar derivative integrates to the endpoint increment. -/
theorem integral_eq_sub_of_scalarDeriv (E P : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E) (hP : Continuous P)
    (hderiv : ∀ t, scalarDeriv E t = P t) (a b : I.Point) :
    I.integral P a b = E b - E a := by
  have hd (t : I.Point) : HasDerivAt (I.extend E) (P t) t.val := by
    have hreg := ((I.contMDiffAt_extend_iff E t).mpr (hE t)).contDiffAt
    have heq : deriv (I.extend E) t.val = scalarDeriv E t := by
      unfold scalarDeriv
      rw [← I.mfderiv_extend E t (hE t), mfderiv_eq_fderiv]
      rfl
    simpa only [heq, hderiv t] using
      (hreg.differentiableAt (by norm_num)).hasDerivAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := I.extend E) (f' := I.extend P) (a := a.val) (b := b.val)
    (fun t ht => by
      let u : I.Point := ⟨t, I.ordConnected.uIcc_subset a.property b.property ht⟩
      simpa only [show t = u.val from rfl, I.extend_apply] using hd u)
    (intervalIntegrable_extend P hP a b)
  simpa only [integral, I.extend_apply] using h

/-- Integrated input, output and dissipative powers account for the energy change. -/
theorem work_balance (E Pin Pout δ : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ t, scalarDeriv E t = Pin t - Pout t - δ t)
    (a b : I.Point) :
    I.integral Pout a b = I.integral Pin a b + E a - E b - I.integral δ a b := by
  have h := integral_eq_sub_of_scalarDeriv E (fun t => Pin t - Pout t - δ t)
    hE ((hPin.sub hPout).sub hδ) hbalance a b
  rw [integral_sub (fun t => Pin t - Pout t) δ (hPin.sub hPout) hδ a b,
    integral_sub Pin Pout hPin hPout a b] at h
  linarith

/-- Output work is bounded by input work plus the drop in stored energy. -/
theorem work_le_input_add_energy_drop (E Pin Pout δ : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ t, scalarDeriv E t = Pin t - Pout t - δ t)
    (hnonneg : ∀ t, 0 ≤ δ t) (a b : I.Point) (hab : a.val ≤ b.val) :
    I.integral Pout a b ≤ I.integral Pin a b + E a - E b := by
  rw [work_balance E Pin Pout δ hE hPin hPout hδ hbalance a b]
  exact sub_le_self _ (integral_nonneg δ hnonneg a b hab)

/-- A stored-energy cycle cannot export more work than its accounted input. -/
theorem work_le_input_of_energy_eq (E Pin Pout δ : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ t, scalarDeriv E t = Pin t - Pout t - δ t)
    (hnonneg : ∀ t, 0 ≤ δ t) (a b : I.Point) (hab : a.val ≤ b.val)
    (hreturn : E a = E b) : I.integral Pout a b ≤ I.integral Pin a b := by
  simpa only [hreturn, add_sub_cancel_right] using
    work_le_input_add_energy_drop E Pin Pout δ hE hPin hPout hδ hbalance hnonneg a b hab

end AOCM.TimeInterval
