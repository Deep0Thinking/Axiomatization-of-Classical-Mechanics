/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-!
# Coordinate equations

This module proves the calculus used in the coordinate-field and coordinate-motion
propositions (`prop:coordinate-law`, `prop:coordinate-motion`) and the
coordinate-change example. The general manifold correspondence is proved in
`AOCM.Coordinates.Dynamics` and `AOCM.Coordinates.Motion`. All derivatives below are
mathlib derivatives, not independently supplied velocity variables.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace AOCM.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev State (E : Type*) := ℝ × (E × E)

/-- The coordinate state lift of a configuration curve. -/
def stateHistory (ξ : ℝ → E) (t : ℝ) : State E := (t, (ξ t, deriv ξ t))

/-- The state-space field associated to a prescribed acceleration law. -/
def field (a : State E → E) (z : State E) : State E := (1, (z.2.2, a z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem field_time (a : State E → E) (z : State E) : (field a z).1 = 1 := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem field_configuration (a : State E → E) (z : State E) :
    (field a z).2.1 = z.2.2 := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The pointwise algebraic characterization of a second-order coordinate field. -/
theorem existsUnique_acceleration_iff (V : State E → State E) :
    (∀ z, (V z).1 = 1 ∧ (V z).2.1 = z.2.2) ↔ ∃! a, V = field a := by
  constructor
  · intro h
    refine ⟨fun z => (V z).2.2, ?_, ?_⟩
    · funext z
      exact Prod.ext (h z).1 (Prod.ext (h z).2 rfl)
    · intro b hb
      funext z
      exact (congrArg (fun f => (f z).2.2) hb).symm
  · rintro ⟨a, rfl, _⟩ z
    exact ⟨rfl, rfl⟩

theorem field_contDiff {a : State E → E} {n : ℕ∞ω} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (field a) :=
  contDiff_const.prodMk ((contDiff_snd.snd).prodMk ha)

/-- Local C² regularity suffices for the state-lift derivative. -/
theorem stateHistory_hasDerivAt_of_contDiffAt {ξ : ℝ → E} {t : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ t) :
    HasDerivAt (stateHistory ξ) (1, (deriv ξ t, deriv (deriv ξ) t)) t := by
  have h₁ := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have hv : ContDiffAt ℝ 1 (deriv ξ) t := hξ.derivWithin (by norm_num)
  have h₂ := (hv.differentiableAt (by norm_num)).hasDerivAt
  exact (hasDerivAt_id t).prodMk (h₁.prodMk h₂)

/-- The coordinate motion criterion is local in time. -/
theorem motion_iff_secondOrder_of_contDiffAt {ξ : ℝ → E} {t : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ t) (a : State E → E) :
    HasDerivAt (stateHistory ξ) (field a (stateHistory ξ t)) t ↔
      deriv (deriv ξ) t = a (stateHistory ξ t) := by
  constructor
  · intro h
    exact congrArg (fun z => z.2.2) ((stateHistory_hasDerivAt_of_contDiffAt hξ).unique h)
  · intro h
    simpa only [h, field, stateHistory] using stateHistory_hasDerivAt_of_contDiffAt hξ

/-- A C² configuration curve has the expected state-space derivative. -/
theorem stateHistory_hasDerivAt {ξ : ℝ → E} (hξ : ContDiff ℝ 2 ξ) (t : ℝ) :
    HasDerivAt (stateHistory ξ) (1, (deriv ξ t, deriv (deriv ξ) t)) t := by
  have h₁ := (hξ.differentiable (by norm_num) t).hasDerivAt
  have hv : ContDiff ℝ 1 (deriv ξ) := hξ.deriv'
  have h₂ := (hv.differentiable (by norm_num) t).hasDerivAt
  exact (hasDerivAt_id t).prodMk (h₁.prodMk h₂)

/-- Coordinate form of the motion condition: one first-order state equation
is equivalent to the second-order configuration equation. -/
theorem motion_iff_secondOrder {ξ : ℝ → E} (hξ : ContDiff ℝ 2 ξ)
    (a : State E → E) (t : ℝ) :
    HasDerivAt (stateHistory ξ) (field a (stateHistory ξ t)) t ↔
      deriv (deriv ξ) t = a (stateHistory ξ t) := by
  constructor
  · intro h
    exact congrArg (fun z => z.2.2) ((stateHistory_hasDerivAt hξ t).unique h)
  · intro h
    simpa only [h, field, stateHistory] using stateHistory_hasDerivAt hξ t

/-- Coordinate covariance: the exponential coordinate has the chain-rule velocity. -/
theorem exponential_coordinate_velocity {ξ : ℝ → ℝ} (hξ : ContDiff ℝ 2 ξ) (t : ℝ) :
    deriv (fun s => Real.exp (ξ s)) t = Real.exp (ξ t) * deriv ξ t := by
  exact ((hξ.differentiable (by norm_num) t).hasDerivAt.exp).deriv

/-- Coordinate covariance: exponential coordinates add a quadratic velocity term to acceleration. -/
theorem exponential_coordinate_acceleration {ξ : ℝ → ℝ} (hξ : ContDiff ℝ 2 ξ) (t : ℝ) :
    deriv (deriv (fun s => Real.exp (ξ s))) t =
      Real.exp (ξ t) * (deriv ξ t) ^ 2 + Real.exp (ξ t) * deriv (deriv ξ) t := by
  have hv : ContDiff ℝ 1 (deriv ξ) := hξ.deriv'
  have h₁ := (hξ.differentiable (by norm_num) t).hasDerivAt
  have h₂ := (hv.differentiable (by norm_num) t).hasDerivAt
  have hfun : deriv (fun s => Real.exp (ξ s)) = fun s => Real.exp (ξ s) * deriv ξ s :=
    funext (exponential_coordinate_velocity hξ)
  rw [hfun]
  calc
    _ = (Real.exp (ξ t) * deriv ξ t) * deriv ξ t +
        Real.exp (ξ t) * deriv (deriv ξ) t := by
      convert! (h₁.exp.mul h₂).deriv using 1
    _ = _ := by ring

/-- The transformed free-particle law: zeta'' = (zeta')² / zeta. -/
theorem exponential_free_motion {ξ : ℝ → ℝ} (hξ : ContDiff ℝ 2 ξ) (t : ℝ)
    (hfree : deriv (deriv ξ) t = 0) :
    deriv (deriv (fun s => Real.exp (ξ s))) t =
      (deriv (fun s => Real.exp (ξ s)) t) ^ 2 / Real.exp (ξ t) := by
  rw [exponential_coordinate_acceleration hξ, exponential_coordinate_velocity hξ, hfree]
  field_simp
  ring

/-- Local chain-rule velocity in the exponential coordinate. -/
theorem exponential_velocity_at {ξ : ℝ → ℝ} {t : ℝ} (hξ : ContDiffAt ℝ 2 ξ t) :
    deriv (fun s => Real.exp (ξ s)) t = Real.exp (ξ t) * deriv ξ t :=
  ((hξ.differentiableAt (by norm_num)).hasDerivAt.exp).deriv

/-- Local chain-rule acceleration; no extension of the physical history is assumed. -/
theorem exponential_acceleration_at {ξ : ℝ → ℝ} {t : ℝ} (hξ : ContDiffAt ℝ 2 ξ t) :
    deriv (deriv (fun s => Real.exp (ξ s))) t =
      Real.exp (ξ t) * (deriv ξ t) ^ 2 + Real.exp (ξ t) * deriv (deriv ξ) t := by
  have hv : ContDiffAt ℝ 1 (deriv ξ) t := hξ.derivWithin (by norm_num)
  have h₁ := (hξ.differentiableAt (by norm_num)).hasDerivAt
  have h₂ := (hv.differentiableAt (by norm_num)).hasDerivAt
  have he : deriv (fun s => Real.exp (ξ s)) =ᶠ[nhds t]
      (fun s => Real.exp (ξ s) * deriv ξ s) := by
    filter_upwards [hξ.eventually (by norm_num)] with s hs
    exact exponential_velocity_at hs
  rw [he.deriv_eq]
  calc
    _ = (Real.exp (ξ t) * deriv ξ t) * deriv ξ t +
        Real.exp (ξ t) * deriv (deriv ξ) t := by
      convert! (h₁.exp.mul h₂).deriv using 1
    _ = _ := by ring

/-- The free law transforms equivalently in either direction. -/
theorem exponential_free_iff_at {ξ : ℝ → ℝ} {t : ℝ} (hξ : ContDiffAt ℝ 2 ξ t) :
    deriv (deriv ξ) t = 0 ↔
      deriv (deriv (fun s => Real.exp (ξ s))) t =
        (deriv (fun s => Real.exp (ξ s)) t) ^ 2 / Real.exp (ξ t) := by
  rw [exponential_acceleration_at hξ, exponential_velocity_at hξ]
  have he : Real.exp (ξ t) ≠ 0 := Real.exp_ne_zero _
  field_simp
  constructor <;> intro h
  · rw [h]
    ring
  · have : Real.exp (ξ t) ^ 2 * deriv (deriv ξ) t = 0 := by nlinarith [h]
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ he)

end AOCM.Coordinates
