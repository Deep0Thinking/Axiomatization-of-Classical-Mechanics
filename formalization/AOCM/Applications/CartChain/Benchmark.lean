/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Dynamics

/-!
# Exact parameters for the cart–pendulum benchmark

The rational parameters match the stated nondimensional system. They construct
a genuine ideal motion through admitted rest data; no floating-point trajectory
is certified here.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark

def sample : Parameters where
  railSeparation := 2
  railSeparation_pos := by norm_num
  length := ![1, 6 / 5, 4 / 5]
  length_pos j := by fin_cases j <;> norm_num
  mass := ![3, 2, 1, 3 / 2, 4 / 5]
  mass_pos i := by fin_cases i <;> norm_num
  uniformGravity := 1
  uniformGravity_nonneg := by norm_num
  gravitationalConstant := 1 / 50
  gravitationalConstant_pos := by norm_num
  groundStiffness := ![2, 3]
  groundStiffness_pos i := by fin_cases i <;> norm_num
  groundCenter := ![-1 / 2, 3 / 4]
  springStiffness := 4
  springStiffness_pos := by norm_num
  springLength := 1
  springLength_pos := by norm_num
  drag := ![1 / 5, 3 / 10, 1 / 10, 3 / 20, 3 / 25]
  drag_nonneg i := by fin_cases i <;> norm_num
  driveAmplitude := 6 / 5
  driveFrequency := 13 / 10
  driveFrequency_pos := by norm_num

/-- There is an actual maximal motion for the fully specified parameter instance. -/
theorem sample_ideal_motion_exists : ∃ (I : TimeInterval) (γ : AdmissibleHistory sample.domain I),
    sample.mechanicalModel.IsIdealMotion γ ∧
      ∃ t, γ.stateHistory t = sample.restingState 0 := by
  obtain ⟨⟨I, γ⟩, ⟨hγ, hinit, _⟩, _⟩ :=
    sample.unique_maximal_ideal_motion (sample.restingState 0)
  exact ⟨I, γ, hγ, hinit⟩

end AOCM.CartChainBenchmark
