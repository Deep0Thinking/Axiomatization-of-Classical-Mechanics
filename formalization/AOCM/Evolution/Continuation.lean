/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.UniformLocalEvolution

/-!
# Completeness and escape from compact subsets

Completeness and compact escape (`def:completeness`, `prop:continuation`). Compactness is taken in the admitted state
manifold D. Both finite time directions are treated; no compactness of the
projection onto part of the state alone is substituted for compactness of the state.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace AOCM.EvolutionModel

/-- Completeness (`def:completeness`): every maximal motion has the whole real line as its time domain. -/
def IsComplete (E : EvolutionModel) : Prop :=
  ∀ z₀ : E.domain.Point, (MaximalMotion.interval E z₀).openSet = ⊤

namespace Motion

variable {E : EvolutionModel} {I J : TimeInterval}

/-- The domain of any maximal motion contains every motion through the same state. -/
theorem maximal_domain_contains (γ : E.Motion I) (hmax : γ.IsMaximal)
    {z₀ : E.domain.Point} (hγ : γ.HasInitialState z₀)
    (δ : E.Motion J) (hδ : δ.HasInitialState z₀) : J.openSet ≤ I.openSet := by
  have heq := hmax _ (MaximalMotion.motion E z₀)
    (MaximalMotion.extends_every_motion E z₀ γ hγ)
  have hsub := (MaximalMotion.extends_every_motion E z₀ δ hδ).choose
  simpa only [heq] using hsub

/-- A compact set gives a uniform time interval around each visit of a maximal motion. -/
theorem uniform_time_on_compact [E.field.HasUniformLocalExistence] (γ : E.Motion I) (hmax : γ.IsMaximal)
    {K : Set E.domain.Point} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ t : I.Point, γ.curve t ∈ K →
      Ioo (t.val - ε) (t.val + ε) ⊆ (I.openSet : Set ℝ) := by
  obtain ⟨ε, hε, hcurves⟩ := E.field.exists_uniform_curves_on_compact hK
  refine ⟨ε, hε, ?_⟩
  intro t ht
  let z := γ.curve t
  obtain ⟨η, hη₀, hη, hrη⟩ := hcurves z ht
  have ht₀ : t.val ∈ Ioo (t.val - ε) (t.val + ε) := by constructor <;> linarith
  let J : TimeInterval := ⟨⟨Ioo (t.val - ε) (t.val + ε), isOpen_Ioo⟩,
    ⟨t.val, ht₀⟩, ordConnected_Ioo⟩
  have hshift : IsMIntegralCurveOn (η ∘ (· - t.val)) E.field.toFun J.openSet := by
    have hh := (isMIntegralCurveOn_comp_sub (dt := t.val)).mpr hη
    convert! hh using 1
    ext s
    simp only [J, mem_Ioo, mem_ofPred_eq]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hclock : ∀ s ∈ J.openSet, E.domain.time ((η ∘ (· - t.val)) s) = s := by
    intro s hs
    have hh := E.field.time_eq_initial_add hshift ht₀ s hs
    have he : (η ∘ (· - t.val)) t.val = z := by simpa using hη₀
    rw [he] at hh
    change E.domain.time ((η ∘ (· - t.val)) s) =
      E.domain.time (γ.curve t) + (s - t.val) at hh
    rw [γ.time_eq t] at hh
    linarith
  have hrshift : ∀ s ∈ J.openSet,
      ContMDiffAt 𝓘(ℝ, ℝ) E.stateSpace.extendedModel 1 (η ∘ (· - t.val)) s := by
    intro s hs
    have hmem : s - t.val ∈ Ioo (-ε) ε := by
      constructor <;> linarith [hs.1, hs.2]
    exact (hrη (s - t.val) hmem).comp s (f := fun r : ℝ => r - t.val)
      (contDiffAt_id.sub contDiffAt_const).contMDiffAt
  let δ := Motion.ofIntegralCurveOn
    (E := E) (I := J) (η ∘ (· - t.val)) hshift hclock hrshift
  have hδ : δ.HasInitialState z := by
    refine ⟨⟨t.val, ht₀⟩, ?_⟩
    change η (t.val - t.val) = z
    simpa only [sub_self] using hη₀
  exact γ.maximal_domain_contains hmax ⟨t, rfl⟩ δ hδ

/-- Compact escape (`prop:continuation`), upper endpoint: a maximal state curve eventually leaves each compact K. -/
theorem escapes_compact_at_upper_bound [E.field.HasUniformLocalExistence] (γ : E.Motion I) (hmax : γ.IsMaximal)
    {b : ℝ} (hb : ∀ t ∈ I.openSet, t ≤ b) {K : Set E.domain.Point} (hK : IsCompact K) :
    ∃ c < b, ∀ t : I.Point, c < t.val → γ.curve t ∉ K := by
  obtain ⟨ε, hε, htime⟩ := γ.uniform_time_on_compact hmax hK
  refine ⟨b - ε / 2, by linarith, ?_⟩
  intro t ht hKstate
  have hs : t.val + ε / 2 ∈ I.openSet := htime t hKstate (by constructor <;> linarith)
  have hu := hb _ hs
  linarith

/-- Compact escape (`prop:continuation`), lower endpoint: the same escape conclusion holds backward in time. -/
theorem escapes_compact_at_lower_bound [E.field.HasUniformLocalExistence] (γ : E.Motion I) (hmax : γ.IsMaximal)
    {a : ℝ} (ha : ∀ t ∈ I.openSet, a ≤ t) {K : Set E.domain.Point} (hK : IsCompact K) :
    ∃ c > a, ∀ t : I.Point, t.val < c → γ.curve t ∉ K := by
  obtain ⟨ε, hε, htime⟩ := γ.uniform_time_on_compact hmax hK
  refine ⟨a + ε / 2, by linarith, ?_⟩
  intro t ht hKstate
  have hs : t.val - ε / 2 ∈ I.openSet := htime t hKstate (by constructor <;> linarith)
  have hl := ha _ hs
  linarith

/-- At a finite upper endpoint, the compact-escape cutoff can be chosen inside
 the original interval, as in `prop:continuation`. -/
theorem escapes_compact_near_sup [E.field.HasUniformLocalExistence]
    (γ : E.Motion I) (hmax : γ.IsMaximal) (hI : BddAbove (I.openSet : Set ℝ))
    {K : Set E.domain.Point} (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, c.val < t.val → γ.curve t ∉ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_upper_bound hmax
    (fun _ ht => le_csSup hI ht) hK
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_lt_csSup I.nonempty hc₀
  exact ⟨⟨c, hc⟩, fun t ht => hescape t (hlt.trans ht)⟩

/-- The compact-escape cutoff also lies inside the interval at a finite lower endpoint. -/
theorem escapes_compact_near_inf [E.field.HasUniformLocalExistence]
    (γ : E.Motion I) (hmax : γ.IsMaximal) (hI : BddBelow (I.openSet : Set ℝ))
    {K : Set E.domain.Point} (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, t.val < c.val → γ.curve t ∉ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_lower_bound hmax
    (fun _ ht => csInf_le hI ht) hK
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt I.nonempty hc₀
  exact ⟨⟨c, hc⟩, fun t ht => hescape t (ht.trans hlt)⟩

/-- Nonconfinement near a finite upper endpoint, as a consequence of compact escape. -/
theorem not_remain_compact_near_sup [E.field.HasUniformLocalExistence] (γ : E.Motion I) (hmax : γ.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point, c < t.val →
      γ.curve t ∈ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_upper_bound hmax
    (fun _ ht => le_csSup hI ht) hK
  rintro ⟨c, hc, hstay⟩
  obtain ⟨t, ht, hct⟩ := exists_lt_of_lt_csSup I.nonempty (max_lt hc₀ hc)
  exact hescape ⟨t, ht⟩ ((le_max_left _ _).trans_lt hct)
    (hstay ⟨t, ht⟩ ((le_max_right _ _).trans_lt hct))

/-- Nonconfinement near a finite lower endpoint, as a consequence of compact escape. -/
theorem not_remain_compact_near_inf [E.field.HasUniformLocalExistence] (γ : E.Motion I) (hmax : γ.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point, t.val < c →
      γ.curve t ∈ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_lower_bound hmax
    (fun _ ht => csInf_le hI ht) hK
  rintro ⟨c, hc, hstay⟩
  obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt I.nonempty (lt_min hc₀ hc)
  exact hescape ⟨t, ht⟩ (htc.trans_le (min_le_left _ _))
    (hstay ⟨t, ht⟩ (htc.trans_le (min_le_right _ _)))

end Motion

/-- Completeness is equivalent to a global state motion through every admitted state. -/
theorem isComplete_iff_global_motions (E : EvolutionModel)
    :
    E.IsComplete ↔ ∀ z₀ : E.domain.Point, ∃ γ : E.Motion TimeInterval.all,
      γ.HasInitialState z₀ := by
  constructor
  · intro h z₀
    have hI : MaximalMotion.interval E z₀ = TimeInterval.all := TimeInterval.ext (h z₀)
    have hg : ∃ γ : E.Motion (MaximalMotion.interval E z₀), γ.HasInitialState z₀ :=
      ⟨MaximalMotion.motion E z₀, MaximalMotion.hasInitialState E z₀⟩
    exact Eq.mp (congrArg (fun J => ∃ γ : E.Motion J, γ.HasInitialState z₀) hI) hg
  · intro h z₀
    obtain ⟨γ, hγ⟩ := h z₀
    exact le_antisymm le_top (MaximalMotion.extends_every_motion E z₀ γ hγ).choose

end AOCM.EvolutionModel
