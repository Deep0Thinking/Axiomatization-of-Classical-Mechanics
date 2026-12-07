/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conservative periodic oscillator motion

A nonconstant sinusoidal solution returns its position–velocity state and
conserves energy. Nonnegative loss alone cannot give a strict-decay conclusion.
-/

@[expose] public section

noncomputable section
open scoped ContDiff

namespace AOCM.Oscillator

/-- Semidefinite loss allows a nonconstant periodic oscillator. The state returning after
one period is the position–velocity pair, not the time-extended state. -/
theorem periodic_motion_with_constant_energy : ∃ q : ℝ → ℝ, ContDiff ℝ 2 q ∧
    (∀ t, HasDerivAt (Coordinates.stateHistory q)
      (Coordinates.field (fun z => -z.2.1) (Coordinates.stateHistory q t)) t) ∧
    Function.Periodic (fun t => (q t, deriv q t)) (2 * Real.pi) ∧
    (∀ t, (1 / 2 : ℝ) * ((q t) ^ 2 + (deriv q t) ^ 2) = 1 / 2) ∧
    q (Real.pi / 2) ≠ q 0 := by
  refine ⟨Real.sin, Real.contDiff_sin, ?_, ?_, ?_, ?_⟩
  · intro t
    apply (Coordinates.motion_iff_secondOrder Real.contDiff_sin _ t).mpr
    simp [Coordinates.stateHistory, Real.deriv_sin, Real.deriv_cos]
  · intro t
    simp only [Real.deriv_sin, Real.sin_periodic t, Real.cos_periodic t]
  · intro t
    rw [Real.deriv_sin, Real.sin_sq_add_cos_sq]
    norm_num
  · simp

end AOCM.Oscillator
