/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Basic
public import AOCM.Kinematics.ScalarIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Position return and balanced work counterexamples

The diagnostics retain actual derivatives and Newton's coordinate motion
equation. Position return does not imply energy return, and balanced drive
and load forces can transfer work while kinetic energy remains constant.
-/

@[expose] public section

noncomputable section

namespace AOCM.WorkCounterexamples

open AOCM

/-- A unit-mass particle can return to its position with different kinetic energy. -/
theorem position_return_without_energy_return : ∃ q : ℝ → ℝ, ContDiff ℝ 2 q ∧
    (∀ t, HasDerivAt (Coordinates.stateHistory q)
      (Coordinates.field (fun z => -4 + 6 * z.1) (Coordinates.stateHistory q t)) t) ∧
    q 0 = q 1 ∧
    (1 / 2 : ℝ) * (deriv q 0) ^ 2 = 1 / 2 ∧
    (1 / 2 : ℝ) * (deriv q 1) ^ 2 = 0 := by
  let q : ℝ → ℝ := fun t => t * (1 - t) ^ 2
  have hq : ContDiff ℝ 2 q :=
    contDiff_id.mul ((contDiff_const.sub contDiff_id).pow 2)
  have hv : deriv q = fun t => (1 - t) ^ 2 - 2 * t * (1 - t) := by
    funext t
    have h := (hasDerivAt_id t).mul
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2)
    change HasDerivAt q _ t at h
    rw [h.deriv]
    dsimp
    ring
  have ha (t : ℝ) : deriv (deriv q) t = -4 + 6 * t := by
    rw [hv]
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).sub
      (((hasDerivAt_id t).const_mul 2).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)))
    change HasDerivAt (fun s : ℝ => (1 - s) ^ 2 - 2 * s * (1 - s)) _ t at h
    rw [h.deriv]
    dsimp
    ring
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (Coordinates.motion_iff_secondOrder hq _ t).mpr (ha t)
  · norm_num [q]
  · norm_num [hv]
  · norm_num [hv]

/-- A unit drive balances a unit resisting load along a unit-speed Newtonian motion. -/
theorem balanced_drive_load_constant_energy :
    (∀ t : ℝ, HasDerivAt (Coordinates.stateHistory (fun s : ℝ => s))
      (Coordinates.field (fun _ => (1 : ℝ) - 1)
        (Coordinates.stateHistory (fun s : ℝ => s) t)) t) ∧
    (∀ t : ℝ, (1 : ℝ) * deriv (fun s : ℝ => s) t = 1) ∧
    (∀ t : ℝ, (1 / 2 : ℝ) * (deriv (fun s : ℝ => s) t) ^ 2 = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    apply (Coordinates.motion_iff_secondOrder contDiff_id _ t).mpr
    simp
  · intro t
    simp
  · intro t
    simp

/-- The unit-speed load exports one unit of work; suppressing the equal drive
input would make the proposed zero-input cyclic bound false. -/
theorem positive_output_work_with_equal_input :
    TimeInterval.all.integral (fun _ => (1 : ℝ))
      ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ = 1 ∧
    ¬TimeInterval.all.integral (fun _ => (1 : ℝ))
      ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ ≤ 0 := by
  norm_num [TimeInterval.integral, TimeInterval.extend]

end AOCM.WorkCounterexamples
