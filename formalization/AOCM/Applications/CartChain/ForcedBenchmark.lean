/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Benchmark
public import AOCM.Applications.CartChain.Forced

/-!
# Driven and damped cart–pendulum motion

The exact parameter instance has nonzero drive and positive drag. Its
constructed ideal motion satisfies the forced variational principle.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.CartChainBenchmark

-- The concrete driven benchmark supplies existence; the correspondence applies to that motion.
theorem sample_forced_motion_exists : ∃ (I : TimeInterval) (γ : AdmissibleHistory sample.domain I),
    sample.lagrangian.SatisfiesLagrangeDAlembert sample.residual γ ∧
      ∃ t, γ.stateHistory t = sample.restingState 0 := by
  obtain ⟨⟨I, γ⟩, ⟨hγ, hinit, _⟩, _⟩ :=
    sample.unique_maximal_ideal_motion (sample.restingState 0)
  exact ⟨I, γ, (sample.ideal_iff_lagrangeDAlembert γ).mp hγ, hinit⟩

theorem sample_drive_and_drag_positive : sample.driveAmplitude ≠ 0 ∧ ∀ i, 0 < sample.drag i := by
  constructor
  · norm_num [sample]
  · intro i
    fin_cases i <;> norm_num [sample]

end AOCM.CartChainBenchmark
