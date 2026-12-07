/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.UniformLocalEvolution

/-!
# Completeness and continuation for configuration motions

Second-order specializations of completeness and compact escape
(`def:completeness`, `prop:continuation`); the general
results are in `AOCM.Evolution.Continuation`. Compactness is taken in the admitted
state manifold D. Both finite time directions are treated; no compactness of the
configuration projection alone is substituted for compactness of the state.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Set

namespace AOCM

/-- Configuration-motion completeness (`def:completeness`): all maximal time domains are ℝ. -/
def MechanicalModel.IsComplete (M : MechanicalModel) : Prop :=
  ∀ z₀ : M.domain.Point, (MaximalMotion.interval M z₀).openSet = ⊤

namespace Motion

variable {M : MechanicalModel} {I J : TimeInterval}

/-- The domain of any maximal motion contains every motion through the same state. -/
theorem maximal_domain_contains (γ : Motion M I) (hmax : γ.IsMaximal)
    {z₀ : M.domain.Point} (hγ : γ.HasInitialState z₀)
    (δ : Motion M J) (hδ : δ.HasInitialState z₀) : J.openSet ≤ I.openSet := by
  have heq := hmax _ (MaximalMotion.motion M z₀)
    (MaximalMotion.extends_every_motion M z₀ γ hγ)
  have hsub := (MaximalMotion.extends_every_motion M z₀ δ hδ).choose
  simpa only [heq] using hsub

/-- A compact set gives a uniform time interval around each visit of a maximal motion. -/
theorem uniform_time_on_compact (γ : Motion M I) (hmax : γ.IsMaximal)
    {K : Set M.domain.Point} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ t : I.Point, γ.admissibleHistory.stateHistory t ∈ K →
      Ioo (t.val - ε) (t.val + ε) ⊆ (I.openSet : Set ℝ) := by
  obtain ⟨ε, hε, hcurves⟩ := exists_uniform_curves_on_compact M.law.regular hK
  refine ⟨ε, hε, ?_⟩
  intro t ht
  let z := γ.admissibleHistory.stateHistory t
  obtain ⟨η, hη₀, hη⟩ := hcurves z ht
  have ht₀ : t.val ∈ Ioo (t.val - ε) (t.val + ε) := by constructor <;> linarith
  let J : TimeInterval := ⟨⟨Ioo (t.val - ε) (t.val + ε), isOpen_Ioo⟩,
    ⟨t.val, ht₀⟩, ordConnected_Ioo⟩
  have hshift : IsMIntegralCurveOn (η ∘ (· - t.val)) M.law.toFun J.openSet := by
    have hh := (isMIntegralCurveOn_comp_sub (dt := t.val)).mpr hη
    convert! hh using 1
    ext s
    simp only [J, mem_Ioo, mem_ofPred_eq]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hclock : ∀ s ∈ J.openSet, M.domain.time ((η ∘ (· - t.val)) s) = s := by
    intro s hs
    have hh := M.law.time_eq_initial_add hshift ht₀ s hs
    have he : (η ∘ (· - t.val)) t.val = z := by simpa using hη₀
    rw [he] at hh
    change M.domain.time ((η ∘ (· - t.val)) s) = t.val + (s - t.val) at hh
    linarith
  let δ := (NormalizedIntegralCurve.ofIntegralCurveOn
    (M := M) (I := J) (η ∘ (· - t.val)) hshift hclock).toMotion
  have hδ : δ.HasInitialState z := by
    refine ⟨⟨t.val, ht₀⟩, ?_⟩
    change (NormalizedIntegralCurve.ofIntegralCurveOn
      (M := M) (I := J) _ hshift hclock).toMotion.admissibleHistory.stateHistory _ = _
    rw [NormalizedIntegralCurve.toMotion_stateHistory]
    simpa [NormalizedIntegralCurve.ofIntegralCurveOn] using hη₀
  exact γ.maximal_domain_contains hmax ⟨t, rfl⟩ δ hδ

/-- Second-order compact escape (`prop:continuation`), upper endpoint: a maximal state curve eventually leaves each compact K. -/
theorem escapes_compact_at_upper_bound (γ : Motion M I) (hmax : γ.IsMaximal)
    {b : ℝ} (hb : ∀ t ∈ I.openSet, t ≤ b) {K : Set M.domain.Point} (hK : IsCompact K) :
    ∃ c < b, ∀ t : I.Point, c < t.val → γ.admissibleHistory.stateHistory t ∉ K := by
  obtain ⟨ε, hε, htime⟩ := γ.uniform_time_on_compact hmax hK
  refine ⟨b - ε / 2, by linarith, ?_⟩
  intro t ht hKstate
  have hs : t.val + ε / 2 ∈ I.openSet := htime t hKstate (by constructor <;> linarith)
  have hu := hb _ hs
  linarith

/-- Second-order compact escape (`prop:continuation`), lower endpoint: the same escape conclusion holds backward in time. -/
theorem escapes_compact_at_lower_bound (γ : Motion M I) (hmax : γ.IsMaximal)
    {a : ℝ} (ha : ∀ t ∈ I.openSet, a ≤ t) {K : Set M.domain.Point} (hK : IsCompact K) :
    ∃ c > a, ∀ t : I.Point, t.val < c → γ.admissibleHistory.stateHistory t ∉ K := by
  obtain ⟨ε, hε, htime⟩ := γ.uniform_time_on_compact hmax hK
  refine ⟨a + ε / 2, by linarith, ?_⟩
  intro t ht hKstate
  have hs : t.val - ε / 2 ∈ I.openSet := htime t hKstate (by constructor <;> linarith)
  have hl := ha _ hs
  linarith

/-- Second-order nonconfinement near a finite upper endpoint, from compact escape. -/
theorem not_remain_compact_near_sup (γ : Motion M I) (hmax : γ.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) {K : Set M.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point, c < t.val →
      γ.admissibleHistory.stateHistory t ∈ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_upper_bound hmax
    (fun _ ht => le_csSup hI ht) hK
  rintro ⟨c, hc, hstay⟩
  obtain ⟨t, ht, hct⟩ := exists_lt_of_lt_csSup I.nonempty (max_lt hc₀ hc)
  exact hescape ⟨t, ht⟩ ((le_max_left _ _).trans_lt hct)
    (hstay ⟨t, ht⟩ ((le_max_right _ _).trans_lt hct))

/-- Second-order nonconfinement near a finite lower endpoint, from compact escape. -/
theorem not_remain_compact_near_inf (γ : Motion M I) (hmax : γ.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) {K : Set M.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point, t.val < c →
      γ.admissibleHistory.stateHistory t ∈ K := by
  obtain ⟨c₀, hc₀, hescape⟩ := γ.escapes_compact_at_lower_bound hmax
    (fun _ ht => csInf_le hI ht) hK
  rintro ⟨c, hc, hstay⟩
  obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt I.nonempty (lt_min hc₀ hc)
  exact hescape ⟨t, ht⟩ (htc.trans_le (min_le_left _ _))
    (hstay ⟨t, ht⟩ (htc.trans_le (min_le_right _ _)))

end Motion

/-- Completeness is equivalent to a global configuration motion through every admitted state. -/
theorem MechanicalModel.isComplete_iff_global_motions (M : MechanicalModel) :
    M.IsComplete ↔ ∀ z₀ : M.domain.Point, ∃ γ : Motion M TimeInterval.all,
      γ.HasInitialState z₀ := by
  constructor
  · intro h z₀
    have hI : MaximalMotion.interval M z₀ = TimeInterval.all := TimeInterval.ext (h z₀)
    have hg : ∃ γ : Motion M (MaximalMotion.interval M z₀), γ.HasInitialState z₀ :=
      ⟨MaximalMotion.motion M z₀, MaximalMotion.hasInitialState M z₀⟩
    exact Eq.mp (congrArg (fun J => ∃ γ : Motion M J, γ.HasInitialState z₀) hI) hg
  · intro h z₀
    obtain ⟨γ, hγ⟩ := h z₀
    exact le_antisymm le_top (MaximalMotion.extends_every_motion M z₀ γ hγ).choose

end AOCM
