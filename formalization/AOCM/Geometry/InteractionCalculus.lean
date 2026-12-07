/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives of elementary mechanical interactions

The displacement map is any continuous linear map. Inverse-distance potentials
and springs with nonzero rest length are used only where that displacement is
nonzero. No regularity through a collision is asserted.
-/

@[expose] public section

noncomputable section
open scoped ContDiff

namespace AOCM.Interaction

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The differential of a nonzero linear displacement's length. -/
theorem norm_hasFDerivAt (A : E →L[ℝ] V) {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (fun y => ‖A y‖)
      (‖A x‖⁻¹ • (innerSL ℝ (A x)).comp A) x := by
  have h := (A.hasFDerivAt.norm_sq).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, two_smul, add_apply]
  field_simp
  ring

/-- The inverse-distance potential with a specified coupling coefficient. -/
def inverseDistance (A : E →L[ℝ] V) (κ : ℝ) (x : E) : ℝ := -κ / ‖A x‖

/-- Smoothness is required only away from the excluded zero displacement. -/
theorem inverseDistance_contDiffAt (A : E →L[ℝ] V) (κ : ℝ)
    {x : E} (hx : A x ≠ 0) : ContDiffAt ℝ ∞ (inverseDistance A κ) x :=
  contDiffAt_const.div (A.contDiff.contDiffAt.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- Differentiating the potential gives the inverse-square radial force coefficient. -/
theorem inverseDistance_hasFDerivAt (A : E →L[ℝ] V) (κ : ℝ)
    {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (inverseDistance A κ)
      ((κ / ‖A x‖ ^ 3) • (innerSL ℝ (A x)).comp A) x := by
  have h := ((hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).const_mul (-κ)).comp_hasFDerivAt x
    (norm_hasFDerivAt A hx)
  simp only [Function.comp_def, ← div_eq_mul_inv] at h
  convert! h using 1
  rw [smul_smul]
  congr 1
  field_simp

/-- A spring potential in a scalar displacement coordinate. -/
def quadratic (A : E →L[ℝ] ℝ) (k a : ℝ) (x : E) : ℝ := k / 2 * (A x - a) ^ 2

/-- Scalar spring potentials are smooth on the entire ambient vector space. -/
theorem quadratic_contDiff (A : E →L[ℝ] ℝ) (k a : ℝ) :
    ContDiff ℝ ∞ (quadratic A k a) :=
  contDiff_const.mul ((A.contDiff.sub contDiff_const).pow 2)

/-- The scalar spring differential. -/
theorem quadratic_hasFDerivAt (A : E →L[ℝ] ℝ) (k a : ℝ) (x : E) :
    HasFDerivAt (quadratic A k a) ((k * (A x - a)) • A) x := by
  convert! ((A.hasFDerivAt.sub_const a).pow 2).const_mul (k / 2) using 1
  ext w
  simp only [smul_apply, smul_eq_mul]
  ring

/-- A central spring potential with a specified rest length. -/
def centralSpring (A : E →L[ℝ] V) (k l : ℝ) (x : E) : ℝ :=
  k / 2 * (‖A x‖ - l) ^ 2

/-- A central spring is smooth at every nonzero displacement. -/
theorem centralSpring_contDiffAt (A : E →L[ℝ] V) (k l : ℝ)
    {x : E} (hx : A x ≠ 0) : ContDiffAt ℝ ∞ (centralSpring A k l) x :=
  contDiffAt_const.mul (((A.contDiff.contDiffAt.norm ℝ hx).sub contDiffAt_const).pow 2)

/-- The central spring differential includes the rest-length correction. -/
theorem centralSpring_hasFDerivAt (A : E →L[ℝ] V) (k l : ℝ)
    {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (centralSpring A k l)
      ((k * (1 - l / ‖A x‖)) • (innerSL ℝ (A x)).comp A) x := by
  convert! (((norm_hasFDerivAt A hx).sub_const l).pow 2).const_mul (k / 2) using 1
  ext w
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  field_simp
  ring

/-- The squared-distance equation for a rigid rod. -/
def rod (A : E →L[ℝ] V) (l : ℝ) (x : E) : ℝ := (‖A x‖ ^ 2 - l ^ 2) / 2

/-- The rod equation itself is smooth even at zero displacement. -/
theorem rod_contDiff (A : E →L[ℝ] V) (l : ℝ) : ContDiff ℝ ∞ (rod A l) :=
  (((contDiff_norm_sq ℝ).comp A.contDiff).sub contDiff_const).div_const 2

/-- The rod differential acts on the relative virtual displacement. -/
theorem rod_hasFDerivAt (A : E →L[ℝ] V) (l : ℝ) (x : E) :
    HasFDerivAt (rod A l) ((innerSL ℝ (A x)).comp A) x := by
  have h := (((hasStrictFDerivAt_norm_sq (A x)).hasFDerivAt.comp x
    A.hasFDerivAt).sub_const (l ^ 2)).mul_const (1 / 2 : ℝ)
  convert! h using 1
  · funext y
    change (‖A y‖ ^ 2 - l ^ 2) / 2 = (‖A y‖ ^ 2 - l ^ 2) * (1 / 2)
    ring
  · ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, two_smul,
      add_apply, innerSL_apply_apply, smul_eq_mul]
    ring

end AOCM.Interaction
