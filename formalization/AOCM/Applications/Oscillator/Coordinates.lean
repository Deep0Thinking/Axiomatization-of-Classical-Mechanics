/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Basic

/-!
# Free motion and oscillator coordinate examples
-/


@[expose] public section

noncomputable section

open scoped ContDiff Topology

namespace AOCM.Examples

/-- Free Cartesian coordinate motion. -/
theorem free_coordinate_motion (q₀ v : ℝ) (t : ℝ) :
    HasDerivAt (Coordinates.stateHistory (fun s : ℝ => q₀ + s * v))
      (Coordinates.field (fun _ => 0)
        (Coordinates.stateHistory (fun s : ℝ => q₀ + s * v) t)) t := by
  apply (Coordinates.motion_iff_secondOrder
    (contDiff_const.add (contDiff_id.mul contDiff_const)) _ t).mpr
  simp

/-- Harmonic-oscillator coordinate acceleration; the law depends on position. -/
def oscillatorAcceleration (frequency : ℝ) (z : Coordinates.State ℝ) : ℝ := -(frequency ^ 2) * z.2.1

theorem oscillatorAcceleration_smooth (frequency : ℝ) :
    ContDiff ℝ ∞ (oscillatorAcceleration frequency) :=
  contDiff_const.mul contDiff_snd.fst

end AOCM.Examples
