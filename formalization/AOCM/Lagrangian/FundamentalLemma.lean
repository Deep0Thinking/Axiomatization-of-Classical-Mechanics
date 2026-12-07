/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Local polynomial tests for the variational equation

Positive endpoint-zero quadratic polynomials detect a nonzero continuous
residual on a sufficiently small interval. Integration by parts then recovers
the differential equation from its scalar first-variation identity.
-/

@[expose] public section

noncomputable section
open scoped ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM

/-- Zero integrals against every positive endpoint-zero quadratic test exclude a positive continuous residual. -/
theorem le_zero_of_integral_polynomial_tests {r : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hr : ContinuousOn r S)
    (hint : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ S →
      (∫ t in a..b, r t * ((t-a)*(b-t))) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    r t₀ ≤ 0 := by
  by_contra! hpos
  have hnhds : S ∩ {t | 0 < r t} ∈ 𝓝 t₀ :=
    Filter.inter_mem (hS.mem_nhds ht₀)
      ((hr t₀ ht₀).continuousAt (hS.mem_nhds ht₀) (isOpen_Ioi.mem_nhds hpos))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let a := t₀ - δ/2
  let b := t₀ + δ/2
  have hat : a < t₀ := by dsimp [a]; linarith
  have htb : t₀ < b := by dsimp [b]; linarith
  have hab : a < b := hat.trans htb
  have hK : Set.Icc a b ⊆ S ∩ {t | 0 < r t} := by
    intro t ht
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a,b] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hcont : ContinuousOn (fun t => r t * ((t-a)*(b-t))) (Set.Icc a b) :=
    (hr.mono (fun _ ht => (hK ht).1)).mul
      ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)).continuousOn
  have hlt : 0 < ∫ t in a..b, r t * ((t-a)*(b-t)) := by
    apply intervalIntegral.integral_pos hab hcont
    · intro t ht
      exact mul_nonneg (hK ⟨ht.1.le,ht.2⟩).2.le
        (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2))
    · exact ⟨t₀,⟨hat.le,htb.le⟩,mul_pos hpos
        (mul_pos (sub_pos.mpr hat) (sub_pos.mpr htb))⟩
  rw [hint a b hab (fun _ ht => (hK ht).1)] at hlt
  exact lt_irrefl 0 hlt

/-- A continuous residual vanishes if its integral against every local endpoint-zero quadratic test vanishes. -/
theorem eq_zero_of_integral_polynomial_tests {r : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hr : ContinuousOn r S)
    (hint : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ S →
      (∫ t in a..b, r t * ((t-a)*(b-t))) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ S) :
    r t₀ = 0 := by
  have hle := le_zero_of_integral_polynomial_tests hS hr hint ht₀
  have hge := le_zero_of_integral_polynomial_tests hS hr.neg (r := fun t => -r t)
    (fun a b hab hK => by
      simp only [neg_mul,intervalIntegral.integral_neg,hint a b hab hK,neg_zero]) ht₀
  linarith

/-- Integration by parts and local polynomial tests recover the differential equation from all endpoint-zero first variations. -/
theorem deriv_eq_of_integral_variations {P B : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hP : ∀ t ∈ S, ContDiffAt ℝ 1 P t) (hB : ContinuousOn B S)
    (hint : ∀ a b : ℝ, a < b → Set.Icc a b ⊆ S →
      ∀ η : ℝ → ℝ, ContDiff ℝ 2 η → η a = 0 → η b = 0 →
        (∫ t in a..b, B t * η t + P t * deriv η t) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) : deriv P t₀ = B t₀ := by
  have hPc : ContinuousOn P S := fun t ht => (hP t ht).continuousAt.continuousWithinAt
  have hPd : ContinuousOn (deriv P) S := by
    intro t ht
    change ContinuousWithinAt (fun x => fderiv ℝ P x (1 : ℝ)) S t
    exact (((hP t ht).fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hres : deriv P t₀ - B t₀ = 0 := by
    apply eq_zero_of_integral_polynomial_tests hS (hPd.sub hB) (t₀ := t₀) (ht₀ := ht₀)
    intro a b hab hK
    let η : ℝ → ℝ := fun t => (t-a)*(b-t)
    have hη : ContDiff ℝ 2 η :=
      (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
    have ha : η a = 0 := by simp [η]
    have hb : η b = 0 := by simp [η]
    have hηd : ContinuousOn (deriv η) (Set.Icc a b) := by
      intro t ht
      change ContinuousWithinAt (fun x => fderiv ℝ η x (1 : ℝ)) (Set.Icc a b) t
      exact ((hη.contDiffAt.fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    have hpint := (hPd.mono hK).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
    have hηint := hηd.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := P) (u' := deriv P) (v := η) (v' := deriv η) (a := a) (b := b)
      (fun t ht => ((hP t (hK (by simpa [Set.uIcc_of_le hab.le] using ht))).differentiableAt
        (by norm_num)).hasDerivAt)
      (fun t _ => (hη.contDiffAt.differentiableAt (by norm_num)).hasDerivAt) hpint hηint
    simp only [ha,hb,mul_zero,sub_self,zero_sub] at hparts
    have hBη := ((hB.mono hK).mul hη.continuous.continuousOn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
    have hPηd := ((hPc.mono hK).mul hηd).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
    have hPdη := ((hPd.mono hK).mul hη.continuous.continuousOn).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
    change IntervalIntegrable (fun t => B t * η t) MeasureTheory.volume a b at hBη
    change IntervalIntegrable (fun t => P t * deriv η t) MeasureTheory.volume a b at hPηd
    change IntervalIntegrable (fun t => deriv P t * η t) MeasureTheory.volume a b at hPdη
    have hz := hint a b hab hK η hη ha hb
    rw [intervalIntegral.integral_add hBη hPηd, hparts] at hz
    change (∫ t in a..b, (deriv P t - B t) * η t) = 0
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hPdη hBη]
    linarith
  exact sub_eq_zero.mp hres

end AOCM