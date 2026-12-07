/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Basic
public import AOCM.Kinematics.TimeInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinate histories on open time intervals

The physical history has domain I. Auxiliary total extensions are used only
to apply the real-derivative API, and their derivatives are identified with
the intrinsic derivatives on I before stating the coordinate formulas.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.IntervalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : TimeInterval}

abbrev History (I : TimeInterval) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContMDiffMap 𝓘(ℝ, ℝ) 𝓘(ℝ, E) I.Point E 2

def velocity (ξ : History I E) (t : I.Point) : E :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ξ t (1 : ℝ)

def acceleration (ξ : History I E) (t : I.Point) : E :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (velocity ξ) t (1 : ℝ)

theorem extend_contDiffAt (ξ : History I E) (t : I.Point) :
    ContDiffAt ℝ 2 (I.extend ξ) (t : ℝ) :=
  ((I.contMDiffAt_extend_iff ξ t).mpr (ξ.contMDiff t)).contDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem velocity_eq_deriv (ξ : History I E) (t : I.Point) :
    velocity ξ t = deriv (I.extend ξ) (t : ℝ) := by
  unfold velocity
  rw [← I.mfderiv_extend ξ t (ξ.contMDiff.of_le (by norm_num) t)]
  rw [mfderiv_eq_fderiv]
  rfl

theorem velocity_contMDiff (ξ : History I E) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (velocity ξ) := by
  have he : velocity ξ = fun t : I.Point => deriv (I.extend ξ) (t : ℝ) :=
    funext (velocity_eq_deriv ξ)
  rw [he]
  intro t
  apply contMDiffAt_subtype_iff.mpr
  exact ((extend_contDiffAt ξ t).derivWithin (by norm_num)).contMDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem acceleration_eq_deriv (ξ : History I E) (t : I.Point) :
    acceleration ξ t = deriv (deriv (I.extend ξ)) (t : ℝ) := by
  have he : I.extend (velocity ξ) =ᶠ[nhds (t : ℝ)] deriv (I.extend ξ) := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    change I.extend (velocity ξ) (⟨s, hs⟩ : I.Point) = _
    rw [I.extend_apply, velocity_eq_deriv]
  unfold acceleration
  rw [← I.mfderiv_extend (velocity ξ) t (velocity_contMDiff ξ t), mfderiv_eq_fderiv]
  exact he.deriv_eq

/-- A C² coordinate history has continuous acceleration on its open time interval. -/
theorem acceleration_continuous (ξ : History I E) : Continuous (acceleration ξ) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 0 (acceleration ξ) := by
    rw [show acceleration ξ = fun t : I.Point => deriv (deriv (I.extend ξ)) t.val from
      funext (acceleration_eq_deriv ξ)]
    intro t
    apply contMDiffAt_subtype_iff.mpr
    exact (((extend_contDiffAt ξ t).derivWithin
      (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).derivWithin
        (show (0 : ℕ∞ω) + 1 ≤ 1 by norm_num)).contMDiffAt
  exact h.continuous

def stateHistory (ξ : History I E) (t : I.Point) : Coordinates.State E :=
  (t.val, (ξ t, velocity ξ t))

/-- The coordinate-state criterion on the original, possibly unbounded, interval. -/
theorem motion_iff_secondOrder (ξ : History I E) (a : Coordinates.State E → E) :
    (∀ t : I.Point, HasDerivAt (Coordinates.stateHistory (I.extend ξ))
      (Coordinates.field a (stateHistory ξ t)) (t : ℝ)) ↔
    ∀ t : I.Point, acceleration ξ t = a (stateHistory ξ t) := by
  have hs (t : I.Point) : Coordinates.stateHistory (I.extend ξ) t = stateHistory ξ t := by
    simp only [Coordinates.stateHistory, stateHistory, I.extend_apply, velocity_eq_deriv]
  simp_rw [acceleration_eq_deriv, ← hs]
  exact forall_congr' (fun t => Coordinates.motion_iff_secondOrder_of_contDiffAt
    (extend_contDiffAt ξ t) a)

def expHistory (ξ : History I ℝ) : History I ℝ :=
  ⟨fun t => Real.exp (ξ t), Real.contDiff_exp.contMDiff.comp ξ.contMDiff⟩

theorem extend_exp (ξ : History I ℝ) :
    I.extend (expHistory ξ) = fun s => Real.exp (I.extend ξ s) := by
  funext s
  classical
  simp only [TimeInterval.extend, expHistory, ContMDiffMap.coeFn_mk]
  split <;> rfl

/-- Coordinate covariance: exponential-coordinate velocity on an admitted time interval. -/
theorem exponential_velocity (ξ : History I ℝ) (t : I.Point) :
    velocity (expHistory ξ) t = Real.exp (ξ t) * velocity ξ t := by
  rw [velocity_eq_deriv, extend_exp,
    Coordinates.exponential_velocity_at (extend_contDiffAt ξ t), I.extend_apply,
    velocity_eq_deriv]

/-- Coordinate covariance: the nonlinear acceleration term on an open time interval. -/
theorem exponential_acceleration (ξ : History I ℝ) (t : I.Point) :
    acceleration (expHistory ξ) t =
      Real.exp (ξ t) * (velocity ξ t) ^ 2 + Real.exp (ξ t) * acceleration ξ t := by
  rw [acceleration_eq_deriv, extend_exp,
    Coordinates.exponential_acceleration_at (extend_contDiffAt ξ t), I.extend_apply,
    velocity_eq_deriv, acceleration_eq_deriv]

/-- Coordinate covariance: the free and transformed equations describe the same histories. -/
theorem exponential_free_iff (ξ : History I ℝ) :
    (∀ t, acceleration ξ t = 0) ↔
      ∀ t, acceleration (expHistory ξ) t = (velocity (expHistory ξ) t) ^ 2 / Real.exp (ξ t) := by
  simp_rw [acceleration_eq_deriv, velocity_eq_deriv, extend_exp,
    ← I.extend_apply ξ]
  exact forall_congr' (fun t => Coordinates.exponential_free_iff_at (extend_contDiffAt ξ t))

/-- The exponential map is a smooth coordinate chart with smooth inverse on its target. -/
theorem exponential_chart_smooth :
    ContDiffOn ℝ ∞ Real.expPartialHomeomorph Real.expPartialHomeomorph.source ∧
    ContDiffOn ℝ ∞ Real.expPartialHomeomorph.symm Real.expPartialHomeomorph.target := by
  refine ⟨Real.contDiff_exp.contDiffOn, ?_⟩
  intro x hx
  exact (Real.contDiffAt_log.mpr (ne_of_gt hx)).contDiffWithinAt

/-- The example's history γ(t)=t, defined on the chosen time interval. -/
def identityHistory (I : TimeInterval) : History I ℝ := ⟨Subtype.val, contMDiff_subtype_val⟩

set_option backward.isDefEq.respectTransparency false in
theorem identity_velocity (t : I.Point) : velocity (identityHistory I) t = 1 := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I.Point → ℝ) t (1 : ℝ) = (1 : ℝ)
  rw [(I.hasMFDerivAt_val t).mfderiv]
  rfl

theorem identity_acceleration (t : I.Point) : acceleration (identityHistory I) t = 0 := by
  have hv : velocity (identityHistory I) = fun _ => (1 : ℝ) := funext identity_velocity
  unfold acceleration
  rw [hv, mfderiv_const]
  rfl

/-- A straight coordinate history with prescribed constant velocity. -/
def linearHistory (I : TimeInterval) (u : E) : History I E :=
  ⟨fun t => t.val • u, contMDiff_subtype_val.smul contMDiff_const⟩

theorem linearHistory_velocity (u : E) (t : I.Point) :
    velocity (linearHistory I u) t = u := by
  rw [velocity_eq_deriv]
  have he : I.extend (linearHistory I u) =ᶠ[nhds t.val] (fun s : ℝ => s • u) := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    change I.extend (linearHistory I u) (⟨s, hs⟩ : I.Point) = _
    rw [I.extend_apply]
    rfl
  rw [he.deriv_eq]
  simpa only [id_eq, one_smul] using! ((hasDerivAt_id t.val).smul_const u).deriv

theorem linearHistory_acceleration (u : E) (t : I.Point) :
    acceleration (linearHistory I u) t = 0 := by
  unfold acceleration
  rw [show velocity (linearHistory I u) = fun _ => u from funext (linearHistory_velocity u),
    mfderiv_const]
  rfl

/-- A quadratic coordinate history, used for explicit constant-acceleration motions. -/
def quadraticHistory (I : TimeInterval) (u : E) : History I E :=
  ⟨fun t => t.val ^ 2 • u,
    (((contDiff_id.pow 2 : ContDiff ℝ 2 (fun s : ℝ => s ^ 2)).contMDiff).comp
      contMDiff_subtype_val).smul contMDiff_const⟩

theorem quadraticHistory_velocity (u : E) (t : I.Point) :
    velocity (quadraticHistory I u) t = (2 * t.val) • u := by
  rw [velocity_eq_deriv]
  have he : I.extend (quadraticHistory I u) =ᶠ[nhds t.val] (fun s : ℝ => s ^ 2 • u) := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    change I.extend (quadraticHistory I u) (⟨s, hs⟩ : I.Point) = _
    rw [I.extend_apply]
    rfl
  rw [he.deriv_eq]
  simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    (((hasDerivAt_id t.val).pow 2).smul_const u).deriv

theorem quadraticHistory_acceleration (u : E) (t : I.Point) :
    acceleration (quadraticHistory I u) t = (2 : ℝ) • u := by
  rw [acceleration_eq_deriv]
  have he : I.extend (quadraticHistory I u) =ᶠ[nhds t.val] (fun s : ℝ => s ^ 2 • u) := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    change I.extend (quadraticHistory I u) (⟨s, hs⟩ : I.Point) = _
    rw [I.extend_apply]
    rfl
  rw [he.deriv.deriv_eq]
  have hd : deriv (fun s : ℝ => s ^ 2 • u) = fun s => (2 * s) • u := by
    funext s
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      (((hasDerivAt_id s).pow 2).smul_const u).deriv
  rw [hd]
  simpa only [id_eq, mul_one] using! (((hasDerivAt_id t.val).const_mul 2).smul_const u).deriv

/-- In the exponential chart the same identity history has acceleration eᵗ. -/
theorem identity_exponential_acceleration (t : I.Point) :
    acceleration (expHistory (identityHistory I)) t = Real.exp t.val := by
  rw [exponential_acceleration, identity_velocity, identity_acceleration]
  simp only [one_pow, mul_one, mul_zero, add_zero]
  rfl

/-- Actual time derivative of a vector-valued history on its open domain. -/
def rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : TimeInterval}
    (f : I.Point → E) (t : I.Point) : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ)

end AOCM.IntervalCoordinates
