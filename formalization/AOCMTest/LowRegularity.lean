/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.LowRegularity
public import AOCM.Applications.Norton.Evolution
public import AOCM.Evolution.Lipschitz

/-!
# Direct deterministic evolution accepts a non-Lipschitz example

The generic existence and uniqueness interface applies to this field despite
its proved failure of C¹ and local Lipschitz regularity. Global motions also
retain the original normalized physical time.
-/

@[expose] public section

noncomputable section

open AOCM AOCM.LowRegularity

namespace AOCMTest.LowRegularity

-- Every model now supplies both local axioms directly.
example (E : EvolutionModel) : E.field.HasLocalExistence := inferInstance

example (E : EvolutionModel) : E.field.HasLocalUniqueness := inferInstance

example : field.IsContinuous := inferInstance

example : field.HasLocalExistence := inferInstance

example : field.HasLocalUniqueness := inferInstance

example : ¬ field.IsC1 := field_not_isC1

example (z₀ : domain.Point) :
    ∃ (I : TimeInterval) (η : model.Motion I) (t₀ : I.Point), η.curve t₀ = z₀ :=
  model.exists_motion_through z₀

example (z₀ : domain.Point) :
    ∃! η : model.Motion TimeInterval.all,
      η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ :=
  continuous_wellPosed_not_isC1.2.2 z₀

example (z₀ : domain.Point) (t : TimeInterval.all.Point) :
    domain.time ((globalMotion z₀).curve t) = t.val :=
  (globalMotion z₀).time_eq t

-- A local chart Lipschitz bound supplies all local continuation hypotheses.
example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.HasUniformLocalExistence := inferInstance

example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.HasLocalUniqueness := inferInstance

example : ¬ Norton.evolutionField.HasLocalUniqueness :=
  Norton.evolutionField_not_hasLocalUniqueness

example : ¬ ∃ E : EvolutionModelOn Norton.stateSpace,
    E.domain = Norton.domain ∧ HEq E.field Norton.evolutionField :=
  Norton.no_model_with_evolutionField

example : ∃ η ξ : Norton.evolutionField.Motion TimeInterval.all,
    η ≠ ξ ∧ η.curve ⟨0, Set.mem_univ _⟩ = ξ.curve ⟨0, Set.mem_univ _⟩ :=
  Norton.evolutionField_nonunique

-- Failure of local Lipschitz regularity is not restricted to the origin.
example (y₀ : ℝ) : ¬ ∃ (ε : ℝ) (K : NNReal),
    0 < ε ∧ LipschitzOnWith K velocity (Metric.ball ((0 : ℝ), y₀) ε) :=
  velocity_not_locally_lipschitz_at_axis y₀

end AOCMTest.LowRegularity
