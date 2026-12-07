/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Rayleigh

/-!
# Quadratic Rayleigh dissipation

For a symmetric positive-semidefinite bilinear form, half its diagonal is a
nonnegative dissipation potential. Its negative differential is the linear drag
covector, and drag power is minus twice the dissipation potential. Zero and
degenerate damping are admitted; positive definiteness is not required.
-/

@[expose] public section

noncomputable section
open scoped ContDiff

namespace AOCM.RayleighQuadratic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : E →L[ℝ] E →L[ℝ] ℝ)

/-- Half the quadratic damping form. -/
def potential (v : E) : ℝ := (1 / 2 : ℝ) * B v v

/-- The quadratic potential is smooth, including at zero velocity. -/
theorem potential_contDiff : ContDiff ℝ ∞ (potential B) :=
  contDiff_const.mul (B.contDiff.clm_apply contDiff_id)

/-- Symmetry identifies the actual velocity derivative with the damping form. -/
theorem potential_hasFDerivAt (hs : ∀ v w, B v w = B w v) (v : E) :
    HasFDerivAt (potential B) (B v) v := by
  have h := (B.hasFDerivAt.clm_apply (hasFDerivAt_id v)).const_mul (1 / 2 : ℝ)
  convert! h using 1
  ext w
  change B v w = (1 / 2 : ℝ) * (B v w + B w v)
  rw [hs w v]
  ring

/-- Positive semidefiniteness gives nonnegative dissipation. -/
theorem potential_nonnegative (hp : ∀ v, 0 ≤ B v v) (v : E) :
    0 ≤ potential B v := mul_nonneg (by norm_num) (hp v)

/-- The force is defined by the negative actual differential, not by an assumed power law. -/
def force (v : E) : E →L[ℝ] ℝ := -fderiv ℝ (potential B) v

/-- Quadratic Rayleigh force is linear viscous damping. -/
theorem force_eq (hs : ∀ v w, B v w = B w v) (v : E) :
    force B v = -B v := by
  rw [force, (potential_hasFDerivAt B hs v).fderiv]

/-- Rayleigh's factor of two in the quadratic power identity. -/
theorem force_power (hs : ∀ v w, B v w = B w v) (v : E) :
    force B v v = -2 * potential B v := by
  rw [force_eq B hs]
  change -(B v v) = -2 * ((1 / 2 : ℝ) * B v v)
  ring

/-- Nonnegative quadratic dissipation cannot supply mechanical power. -/
theorem force_power_nonpos (hs : ∀ v w, B v w = B w v)
    (hp : ∀ v, 0 ≤ B v v) (v : E) : force B v v ≤ 0 := by
  rw [force_power B hs]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (potential_nonnegative B hp v)

end AOCM.RayleighQuadratic
