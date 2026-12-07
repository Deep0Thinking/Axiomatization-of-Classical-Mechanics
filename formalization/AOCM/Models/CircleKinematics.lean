/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Motion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar circle kinematics for arbitrary angular histories

The sine-cosine parameterization has unit tangent and explicit first and second
derivatives. Composition with any C² angular history gives its actual velocity,
speed and acceleration on the original open time interval. No angular chart or
choice of a global lift is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.CircleKinematics
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit position with zero angle at the bottom of the circle. -/
def position (a : ℝ) : Plane :=
  Real.sin a • EuclideanSpace.single 0 1 - Real.cos a • EuclideanSpace.single 1 1

/-- The unit tangent in the direction of increasing angle. -/
def tangent (a : ℝ) : Plane :=
  Real.cos a • EuclideanSpace.single 0 1 + Real.sin a • EuclideanSpace.single 1 1

theorem position_eq (a : ℝ) : position a = WithLp.toLp 2 ![Real.sin a, -Real.cos a] := by
  ext i
  fin_cases i <;> simp [position]

theorem tangent_eq (a : ℝ) : tangent a = WithLp.toLp 2 ![Real.cos a, Real.sin a] := by
  ext i
  fin_cases i <;> simp [tangent]

theorem hasDerivAt_position (a : ℝ) : HasDerivAt position (tangent a) a := by
  convert! ((Real.hasDerivAt_sin a).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).sub
    ((Real.hasDerivAt_cos a).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) using 1
  simp [tangent]

theorem hasDerivAt_tangent (a : ℝ) : HasDerivAt tangent (-position a) a := by
  convert! ((Real.hasDerivAt_cos a).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_sin a).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) using 1
  simp only [position, neg_smul]
  module

theorem position_contDiff : ContDiff ℝ ∞ position :=
  (Real.contDiff_sin.smul contDiff_const).sub (Real.contDiff_cos.smul contDiff_const)

theorem tangent_contDiff : ContDiff ℝ ∞ tangent :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem tangent_norm_sq (a : ℝ) : ‖tangent a‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, tangent_eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq a]

theorem tangent_ne_zero (a : ℝ) : tangent a ≠ 0 := by
  intro hz
  have h := tangent_norm_sq a
  rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
  norm_num at h

/-- The vertical unit vector projects to sin(angle) times the unit tangent. -/
theorem projected_vertical (a : ℝ) :
    (EuclideanSpace.single 1 1 : Plane) -
      inner ℝ (position a) (EuclideanSpace.single 1 1) • position a = Real.sin a • tangent a := by
  rw [position_eq, tangent_eq]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_right] <;> nlinarith [Real.sin_sq_add_cos_sq a]

variable {I : TimeInterval} (θ : IntervalCoordinates.History I ℝ)

theorem rate_position (t : I.Point) :
    IntervalCoordinates.rate (fun s => position (θ s)) t =
      IntervalCoordinates.velocity θ t • tangent (θ t) := by
  have h := (hasDerivAt_position (θ t)).hasFDerivAt.hasMFDerivAt
  have hd := mfderiv_comp_apply t h.mdifferentiableAt
    (θ.contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
  rw [h.mfderiv] at hd
  exact hd

theorem rate_tangent (t : I.Point) :
    IntervalCoordinates.rate (fun s => tangent (θ s)) t =
      -(IntervalCoordinates.velocity θ t) • position (θ t) := by
  have h := (hasDerivAt_tangent (θ t)).hasFDerivAt.hasMFDerivAt
  have hd := mfderiv_comp_apply t h.mdifferentiableAt
    (θ.contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
  rw [h.mfderiv] at hd
  change IntervalCoordinates.rate (fun s => tangent (θ s)) t =
    IntervalCoordinates.velocity θ t • (-position (θ t)) at hd
  simpa only [smul_neg, neg_smul] using hd

/-- The planar circle history induced by the supplied C² angle. -/
def history : IntervalCoordinates.History I Plane :=
  ⟨fun t => position (θ t),
    (position_contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ from
      WithTop.coe_le_coe.mpr le_top)).contMDiff.comp θ.contMDiff⟩

/-- The actual velocity is angular velocity times unit tangent. -/
theorem history_velocity (t : I.Point) :
    IntervalCoordinates.velocity (history θ) t =
      IntervalCoordinates.velocity θ t • tangent (θ t) := rate_position θ t

/-- The squared speed is the square of angular velocity. -/
theorem history_speed_sq (t : I.Point) :
    ‖IntervalCoordinates.velocity (history θ) t‖ ^ 2 = (IntervalCoordinates.velocity θ t) ^ 2 := by
  rw [history_velocity, norm_smul, mul_pow, tangent_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]

/-- The acceleration splits into tangential and inward normal components. -/
theorem history_acceleration (t : I.Point) :
    IntervalCoordinates.acceleration (history θ) t =
      IntervalCoordinates.acceleration θ t • tangent (θ t) -
        (IntervalCoordinates.velocity θ t) ^ 2 • position (θ t) := by
  have hv : IntervalCoordinates.velocity (history θ) =
      fun s => IntervalCoordinates.velocity θ s • tangent (θ s) := funext (history_velocity θ)
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) 1 (fun s => tangent (θ s)) :=
    (tangent_contDiff.contMDiff.of_le (by simp)).comp (θ.contMDiff.of_le (by norm_num))
  have hd := IntervalCoordinates.rate_bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (IntervalCoordinates.velocity θ) (fun s => tangent (θ s))
    (IntervalCoordinates.velocity_contMDiff θ) ht t
  change IntervalCoordinates.rate (fun s => IntervalCoordinates.velocity θ s • tangent (θ s)) t =
    IntervalCoordinates.acceleration θ t • tangent (θ t) +
      IntervalCoordinates.velocity θ t • IntervalCoordinates.rate (fun s => tangent (θ s)) t at hd
  change IntervalCoordinates.rate (IntervalCoordinates.velocity (history θ)) t = _
  rw [hv, hd, rate_tangent]
  module

end AOCM.CircleKinematics
