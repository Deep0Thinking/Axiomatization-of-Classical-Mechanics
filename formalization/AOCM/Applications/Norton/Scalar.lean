/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Norton delayed solutions
-/


@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff Topology
open scoped NNReal
open Set Filter

namespace AOCM

namespace Norton
/-- Continuous acceleration with explicit nonunique classical motions.
The raw field in `NortonEvolution` therefore cannot define a deterministic evolution model. -/
def acceleration (x : ℝ) : ℝ := Real.sqrt |x|

theorem acceleration_continuous : Continuous acceleration := by
  exact Real.continuous_sqrt.comp continuous_abs

theorem not_locally_lipschitz : ¬ ∃ (ε : ℝ) (K : ℝ≥0),
    0 < ε ∧ LipschitzOnWith K acceleration (Set.Ioo (-ε) ε) := by
  rintro ⟨ε, K, hε, hK⟩
  have hk : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨r, hr, hrb⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
    (lt_min hε (one_div_pos.mpr hk)))
  have hr1 : r < 1 := (lt_min_iff.mp hrb).1
  have hre : r < ε := (lt_min_iff.mp (lt_min_iff.mp hrb).2).1
  have hri : r < 1 / ((K : ℝ) + 1) := (lt_min_iff.mp (lt_min_iff.mp hrb).2).2
  have hkr : (K : ℝ) * r < 1 := by
    have := (lt_div_iff₀ hk).mp hri
    nlinarith
  have hsq : r ^ 2 ∈ Ioo (-ε) ε := by
    constructor
    · nlinarith [sq_nonneg r]
    · nlinarith
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have h := hK.dist_le_mul (r ^ 2) hsq 0 hz
  simp only [acceleration, Real.sqrt_sq hr.le,
    abs_zero, Real.sqrt_zero, Real.dist_eq, sub_zero, abs_of_pos hr,
    abs_of_nonneg (sq_nonneg r)] at h
  nlinarith [mul_pos hr (sub_pos.mpr hkr)]

def delayed (T t : ℝ) : ℝ := if t ≤ T then 0 else (t - T)^4 / 144

/-- Powers at least two of the positive part have matching derivatives at the waiting time. -/
theorem hasDerivAt_waiting_power (n : ℕ) (T t : ℝ) :
    HasDerivAt (fun s : ℝ => (max (s - T) 0) ^ (n + 2))
      ((n + 2 : ℕ) * (max (t - T) 0) ^ (n + 1)) t := by
  rcases lt_trichotomy t T with h | heq | h
  · have he : (fun s : ℝ => (max (s - T) 0) ^ (n + 2)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      change s < T at hs
      simp [max_eq_right (sub_nonpos.mpr hs.le)]
    simpa [max_eq_right (sub_nonpos.mpr h.le)] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he
  · subst t
    have hl : HasDerivWithinAt (fun s : ℝ => (max (s - T) 0) ^ (n + 2)) 0 (Iic T) T := by
      apply (hasDerivWithinAt_const T (Iic T) (0 : ℝ)).congr_of_mem
      · intro s hs
        change s ≤ T at hs
        simp [max_eq_right (sub_nonpos.mpr hs)]
      · exact self_mem_Iic
    have hp : HasDerivAt (fun s : ℝ => (s - T) ^ (n + 2)) 0 T := by
      simpa using HasDerivAt.fun_pow (HasDerivAt.sub_const T (hasDerivAt_id T)) (n + 2)
    have hr : HasDerivWithinAt (fun s : ℝ => (max (s - T) 0) ^ (n + 2)) 0 (Ici T) T := by
      apply hp.hasDerivWithinAt.congr_of_mem
      · intro s hs
        change T ≤ s at hs
        simp [max_eq_left (sub_nonneg.mpr hs)]
      · exact self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, sub_self, max_self,
      zero_pow (Nat.succ_ne_zero n), mul_zero] using hl.union hr
  · have he : (fun s : ℝ => (max (s - T) 0) ^ (n + 2)) =ᶠ[𝓝 t]
        fun s => (s - T) ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      change T < s at hs
      simp [max_eq_left (sub_nonneg.mpr hs.le)]
    have hp := (HasDerivAt.fun_pow (HasDerivAt.sub_const T (hasDerivAt_id t)) (n + 2)).congr_of_eventuallyEq he
    simpa [max_eq_left (sub_nonneg.mpr h.le), Nat.cast_add, Nat.cast_ofNat] using hp

/-- The original piecewise history equals a scaled power of the positive part. -/
theorem delayed_eq_waiting_power (T t : ℝ) :
    delayed T t = (max (t - T) 0) ^ 4 / 144 := by
  by_cases h : t ≤ T
  · simp [delayed, h]
  · simp [delayed, h, max_eq_left (sub_nonneg.mpr (not_le.mp h).le)]

/-- The first derivative exists also at the waiting time. -/
theorem hasDerivAt_delayed (T t : ℝ) :
    HasDerivAt (delayed T) ((max (t - T) 0) ^ 3 / 36) t := by
  have h := (hasDerivAt_waiting_power 2 T t).div_const 144
  convert! h using 1
  · ext s
    exact delayed_eq_waiting_power T s
  · norm_num
    ring

/-- The exact velocity of every delayed history. -/
theorem deriv_delayed (T : ℝ) :
    deriv (delayed T) = fun t => (max (t - T) 0) ^ 3 / 36 :=
  funext fun t => (hasDerivAt_delayed T t).deriv

/-- The velocity is differentiable also at the waiting time. -/
theorem hasDerivAt_deriv_delayed (T t : ℝ) :
    HasDerivAt (deriv (delayed T)) ((max (t - T) 0) ^ 2 / 12) t := by
  rw [deriv_delayed]
  convert! (hasDerivAt_waiting_power 1 T t).div_const 36 using 1
  norm_num
  ring

/-- The exact acceleration of every delayed history. -/
theorem deriv_deriv_delayed (T : ℝ) :
    deriv (deriv (delayed T)) = fun t => (max (t - T) 0) ^ 2 / 12 :=
  funext fun t => (hasDerivAt_deriv_delayed T t).deriv

theorem delayed_regular (T : ℝ) : ContDiff ℝ 2 (delayed T) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_delayed T t).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_deriv_delayed T t).differentiableAt, ?_⟩
  rw [deriv_deriv_delayed]
  exact (((continuous_id.sub continuous_const).max continuous_const).pow 2).div_const 12

theorem delayed_equation (T t : ℝ) : deriv (deriv (delayed T)) t = acceleration (delayed T t) := by
  rw [deriv_deriv_delayed, delayed_eq_waiting_power, acceleration]
  have hp : 0 ≤ (max (t - T) 0) ^ 4 / (144 : ℝ) := by positivity
  rw [abs_of_nonneg hp]
  have he : (max (t - T) 0) ^ 4 / (144 : ℝ) = ((max (t - T) 0) ^ 2 / 12) ^ 2 := by ring
  rw [he, Real.sqrt_sq (by positivity)]

theorem delayed_initial (T : ℝ) (hT : 0 ≤ T) : delayed T 0 = 0 ∧ deriv (delayed T) 0 = 0 := by
  rw [deriv_delayed]
  simp [delayed, hT]

theorem distinct_delays {S T : ℝ} (h : S < T) : delayed S ≠ delayed T := by
  intro he
  have hv := congrFun he T
  have hpos : 0 < (T-S)^4/144 := div_pos (pow_pos (sub_pos.mpr h) _) (by norm_num)
  have hn : ¬ T ≤ S := not_le.mpr h
  simp only [delayed, hn, ite_false, le_refl, ite_true] at hv
  linarith

/-- Norton nonuniqueness: the delays zero and one differ on every open neighborhood of zero. -/
theorem exists_delayed_ne_of_isOpen (I : Set ℝ) (hI : IsOpen I) (h0 : 0 ∈ I) :
    ∃ t ∈ I, delayed 0 t ≠ delayed 1 t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI 0 h0
  obtain ⟨t, ht, htb⟩ := exists_between (lt_min hε (by norm_num : (0 : ℝ) < 1))
  refine ⟨t, hball ?_, ?_⟩
  · simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using
      (lt_min_iff.mp htb).1
  · have ht1 : t ≤ 1 := (lt_min_iff.mp htb).2.le
    simp only [delayed, not_le.mpr ht, ite_false, sub_zero, ht1, ite_true]
    exact ne_of_gt (div_pos (pow_pos ht 4) (by norm_num))

/-- Norton nonuniqueness: two distinct global C² solutions share the same initial data. -/
theorem nonunique : ∃ x y : ℝ → ℝ,
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧ x ≠ y ∧
    x 0 = 0 ∧ deriv x 0 = 0 ∧ y 0 = 0 ∧ deriv y 0 = 0 ∧
    (∀ t, deriv (deriv x) t = acceleration (x t)) ∧
    (∀ t, deriv (deriv y) t = acceleration (y t)) := by
  exact ⟨delayed 0, delayed 1, delayed_regular 0, delayed_regular 1,
    distinct_delays (by norm_num), (delayed_initial 0 le_rfl).1,
    (delayed_initial 0 le_rfl).2, (delayed_initial 1 (by norm_num)).1,
    (delayed_initial 1 (by norm_num)).2, delayed_equation 0, delayed_equation 1⟩
end Norton

end AOCM
