/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.DiscontinuousEvolution

/-!
# The deterministic model has no hidden ambient-continuity requirement

The explicit discontinuous field produces a certified model with unique global
classical motions. Both the field and its dependence on initial states fail
continuity, while each individual trajectory is smooth in time.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
open AOCM AOCM.DiscontinuousEvolution

namespace AOCMTest.DiscontinuousEvolution

example : model.field.HasLocalExistence := inferInstance

example : model.field.HasLocalUniqueness := inferInstance

example : ¬ model.field.IsContinuous := deterministic_not_continuous.1

example : ¬ model.field.IsC1 := field_not_isC1

example (s₀ : ℝ) (z₀ : domain.Point) :
    ContMDiff 𝓘(ℝ, ℝ) stateSpace.extendedModel ∞ (admittedTrajectory s₀ z₀) :=
  admittedTrajectory_contMDiff s₀ z₀

example (z₀ : domain.Point) :
    ∃ (I : TimeInterval) (η : model.Motion I) (t₀ : I.Point), η.curve t₀ = z₀ :=
  model.exists_motion_through z₀

example (z₀ : domain.Point) :
    ∃! η : model.Motion TimeInterval.all,
      η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ :=
  deterministic_not_continuous.2 z₀

example (z₀ : domain.Point) (t : TimeInterval.all.Point) :
    domain.time ((globalMotion z₀).curve t) = t.val :=
  (globalMotion z₀).time_eq t

example : ¬ Continuous (fun x : ℝ => trajectory 0 (0, (x, 0)) 1) :=
  timeOne_not_continuous

-- The discontinuity assertion holds at every state on the invariant axis.
example (t₀ y₀ : ℝ) : ¬ ContinuousAt coordinateField (t₀, ((0 : ℝ), y₀)) :=
  coordinateField_not_continuousAt_axis t₀ y₀

end AOCMTest.DiscontinuousEvolution
