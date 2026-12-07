/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.ScalarTranslation
public import AOCM.Evolution.Continuation
public import AOCM.Evolution.Dissipation
public import AOCM.Evolution.FirstIntegral
public import AOCM.Evolution.Identification
public import AOCM.Evolution.MotionSpecification

/-!
# General evolution interface contracts

These contracts retain the distinction between local deterministic evolution,
compact continuation, motion-family identification and supplied realizations.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

open AOCM AOCM.ScalarTranslation
namespace AOCMTest.Evolution

/-- An initial state is attained at its own recorded time. -/
example (E : EvolutionModel) (z : E.domain.Point) :
    ∃ (I : TimeInterval) (η : E.Motion I) (t : I.Point),
      t.val = E.domain.time z ∧ η.curve t = z := by
  obtain ⟨I, η, t, ht⟩ := E.exists_motion_through z
  refine ⟨I, η, t, ?_, ht⟩
  exact (η.time_eq t).symm.trans (congrArg E.domain.time ht)

/-- A normalized solution is exactly a time lift of its state history. -/
example (E : EvolutionModel) (I : TimeInterval) (η : E.Motion I) (t : I.Point) :
    (η.timeStateHistory t).val = (t.val, η.stateHistory t) := η.curve_eq_time_state t

/-- Equal initial data determine the whole solution on a fixed interval. -/
example (E : EvolutionModel) (I : TimeInterval) (η ξ : E.Motion I)
    (t₀ : I.Point) (h : η.curve t₀ = ξ.curve t₀) : η = ξ :=
  η.eq_of_state_eq ξ t₀ h

/-- The scalar-state interface imposes no velocity or mass datum. -/
example (X : EvolutionField scalarDomain) [X.HasLocalExistence] (z : scalarDomain.Point) :
    ∃ (I : TimeInterval) (η : X.Motion I)
      (t : I.Point), η.curve t = z :=
  X.exists_motion_through z

-- The entire normalized motion family identifies the scalar law, not an individual orbit.
example (X : EvolutionField scalarDomain)
    (h : ∀ (I : TimeInterval)
      (η : ContMDiffMap 𝓘(ℝ, ℝ) scalarState.extendedModel I.Point scalarDomain.Point 1),
      scalarModel.IsMotion η ↔ X.IsMotion η) :
    scalarTranslation = X :=
  (EvolutionField.eq_iff_same_motions scalarTranslation X).mpr h

-- Uniqueness includes the maximal interval, not merely equality on an overlap.
example (E : EvolutionModel) (z : E.domain.Point) :
    ∃! p : (I : TimeInterval) × E.Motion I, p.2.HasInitialState z ∧ p.2.IsMaximal :=
  E.existsUnique_maximal_motion z

-- At a finite upper endpoint, a maximal trajectory cannot remain in any compact admitted set.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point,
      c < t.val → η.curve t ∈ K :=
  η.not_remain_compact_near_sup hη hI hK

-- The same continuation obstruction applies at a finite lower endpoint.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point,
      t.val < c → η.curve t ∈ K :=
  η.not_remain_compact_near_inf hη hI hK

-- No continuity, Lipschitz, or C¹ instance is available for the arbitrary field here.
example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D) :
    Γ.HasLocalExistence ↔ ∀ z : D.Point,
      ∃ (I : TimeInterval) (η : Γ.Motion I) (t : I.Point),
        t.val = D.time z ∧ η.curve t = z := by
  rw [Γ.hasLocalExistence_iff]
  constructor
  · intro h z
    obtain ⟨I, η, t, ht⟩ := h z
    exact ⟨I, η, t, (η.time_eq t).symm.trans (congrArg D.time ht), ht⟩
  · intro h z
    obtain ⟨I, η, t, _, ht⟩ := h z
    exact ⟨I, η, t, ht⟩

-- The converse uniqueness bridge must work for arbitrary C¹ solution germs,
-- rather than assuming their clock is already the ODE parameter.
example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    (h : ∀ (I J : TimeInterval) (η : Γ.Motion I) (ξ : Γ.Motion J)
      (t : I.Point) (s : J.Point), η.curve t = ξ.curve s →
      I.extend η.curve =ᶠ[nhds t.val] J.extend ξ.curve)
    {s₀ : ℝ} {η ξ : ℝ → D.Point}
    (hη : IsMIntegralCurveAt η Γ.toFun s₀) (hξ : IsMIntegralCurveAt ξ Γ.toFun s₀)
    (he : η s₀ = ξ s₀)
    (hrη : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η s₀)
    (hrξ : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 ξ s₀) :
    η =ᶠ[nhds s₀] ξ := by
  let : Γ.HasLocalUniqueness := Γ.hasLocalUniqueness_iff.mpr h
  exact Γ.local_integralCurve_unique hη hξ he hrη hrξ

-- The endpoint cutoff must lie in the actual motion interval, not merely below an upper bound.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, c.val < t.val → η.curve t ∉ K :=
  η.escapes_compact_near_sup hη hI hK

example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, t.val < c.val → η.curve t ∉ K :=
  η.escapes_compact_near_inf hη hI hK

-- A model realization targets the certified model's own motion type and exact supplied lift.
example (E : EvolutionModel) (P : MotionSpecification E.stateSpace E.domain)
    (r : E.Realizes P) (I : TimeInterval) :
    ∃ e : P.Motion I ≃ E.Motion I, ∀ γ, (e γ).curve = P.lift γ.val :=
  ⟨EvolutionModel.Realizes.motionEquiv r I,
    fun γ => EvolutionModel.Realizes.motionEquiv_curve r γ⟩

end AOCMTest.Evolution
