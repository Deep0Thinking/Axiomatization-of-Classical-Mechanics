/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Scalar quadratic drag

The signed square is C¹, including at zero, but not C². Multiplication by a
nonzero drag coefficient preserves this distinction. This elementary module
does not import an application or assume an equation of motion.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
-- Identify the equivalent real scalar-module instances in derivative gluing.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.QuadraticDrag

/-- The signed square of scalar velocity. -/
def signedSquare (v : ℝ) : ℝ := v * |v|

/-- The derivative is continuous at rest, where both one-sided derivatives vanish. -/
theorem hasDerivAt_signedSquare (v : ℝ) :
    HasDerivAt signedSquare (2 * |v|) v := by
  rcases lt_trichotomy v 0 with hn | hz | hp
  · convert! (hasDerivAt_id v).mul (hasDerivAt_abs_neg hn) using 1
    simp [abs_of_neg hn]
    ring
  · subst v
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      convert! (hasDerivAt_id (0 : ℝ)).fun_pow 2 using 1
      norm_num
    have hl : HasDerivWithinAt signedSquare 0 (Iic 0) 0 := by
      have hn : HasDerivAt (fun s : ℝ => -(s ^ 2)) 0 0 := by
        simpa only [neg_one_mul, mul_zero] using hpow.const_mul (-1)
      apply hn.hasDerivWithinAt.congr_of_mem
      · intro s hs
        change s ≤ 0 at hs
        simp only [signedSquare, abs_of_nonpos hs]
        ring
      · exact self_mem_Iic
    have hr : HasDerivWithinAt signedSquare 0 (Ici 0) 0 := by
      apply hpow.hasDerivWithinAt.congr_of_mem
      · intro s hs
        change 0 ≤ s at hs
        simp only [signedSquare, abs_of_nonneg hs]
        ring
      · exact self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, abs_zero, mul_zero]
      using hl.union hr
  · convert! (hasDerivAt_id v).mul (hasDerivAt_abs_pos hp) using 1
    simp [abs_of_pos hp]
    ring

/-- The ordinary derivative of the signed square. -/
theorem deriv_signedSquare : deriv signedSquare = fun v => 2 * |v| :=
  funext fun v => (hasDerivAt_signedSquare v).deriv

/-- Quadratic drag has the regularity required by the second-order core. -/
theorem signedSquare_contDiff : ContDiff ℝ 1 signedSquare := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun v => (hasDerivAt_signedSquare v).differentiableAt, ?_⟩
  rw [deriv_signedSquare]
  exact continuous_const.mul continuous_abs

/-- The corner in its derivative prevents C² regularity across zero. -/
theorem signedSquare_not_contDiff_two : ¬ ContDiff ℝ 2 signedSquare := by
  intro h
  have hd : ContDiff ℝ 1 (deriv signedSquare) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1 : ℕ∞ω) signedSquare from h)).2.2
  rw [deriv_signedSquare] at hd
  have hhalf := (hd.differentiable (by simp) 0).const_mul (1 / 2 : ℝ)
  apply not_differentiableAt_abs_zero
  convert! hhalf using 1
  ext v
  ring

/-- Scalar drag; positivity of `c` is needed for dissipation, not regularity. -/
def force (c v : ℝ) : ℝ := -c * signedSquare v

/-- The actual scalar force is C¹ for every coefficient. -/
theorem force_contDiff (c : ℝ) : ContDiff ℝ 1 (force c) :=
  contDiff_const.mul signedSquare_contDiff

/-- A nonzero drag coefficient does not remove the loss of C² regularity. -/
theorem force_not_contDiff_two (c : ℝ) (hc : c ≠ 0) :
    ¬ ContDiff ℝ 2 (force c) := by
  intro h
  apply signedSquare_not_contDiff_two
  have hh := (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (-c)⁻¹)).mul h
  convert! hh using 1
  ext v
  simp [force, ← mul_assoc, hc]

/-- The power loss is cubic in the speed. -/
theorem power (c v : ℝ) : force c v * v = -c * |v| ^ 3 := by
  calc
    force c v * v = -c * (v ^ 2 * |v|) := by unfold force signedSquare; ring
    _ = -c * |v| ^ 3 := by rw [← sq_abs]; ring

/-- Nonnegative drag cannot supply mechanical power. -/
theorem power_nonpos (c : ℝ) (hc : 0 ≤ c) (v : ℝ) : force c v * v ≤ 0 := by
  rw [power]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (pow_nonneg (abs_nonneg _) _)

/-- Positive drag dissipates power at every nonzero scalar velocity. -/
theorem power_neg (c : ℝ) (hc : 0 < c) (v : ℝ) (hv : v ≠ 0) :
    force c v * v < 0 := by
  rw [power]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (pow_pos (abs_pos.mpr hv) _)

/-- With positive drag, zero power loss identifies rest. -/
theorem power_eq_zero_iff (c : ℝ) (hc : 0 < c) (v : ℝ) :
    force c v * v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (ne_of_lt (power_neg c hc v hv)) h
  · intro h
    simp [h]

end AOCM.QuadraticDrag
