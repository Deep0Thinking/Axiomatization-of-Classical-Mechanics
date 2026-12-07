/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.LocalMotion

/-!
# Identifying an evolution field from all its motions

Two clock-normalized fields on the same admitted domain are equal exactly
when they admit the same normalized trajectories on every time interval.
Local existence for one field tests the fields at every admitted state;
uniqueness of solutions is not required.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.EvolutionField

variable {S : StateManifold} {D : StateDomain S}

/-- The normalized motion family determines the evolution field on its specified domain.
Both predicates are evaluated on the same candidate trajectory, without transporting curves. -/
theorem eq_iff_same_motions (Γ Δ : EvolutionField D) [Γ.HasLocalExistence] :
    Γ = Δ ↔ ∀ (I : TimeInterval)
      (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1),
      Γ.IsMotion η ↔ Δ.IsMotion η := by
  constructor
  · rintro rfl
    exact fun _ _ => Iff.rfl
  · intro h
    apply EvolutionField.ext
    funext z
    obtain ⟨I, η, t, ht⟩ := Γ.exists_motion_through z
    have hΔ := (h I η.curve).mp η.isMotion
    have hvalue := (η.equation t).symm.trans (hΔ.2 t)
    change Γ.toFun (η.curve t) = Δ.toFun (η.curve t) at hvalue
    rw [ht] at hvalue
    exact hvalue

end AOCM.EvolutionField
