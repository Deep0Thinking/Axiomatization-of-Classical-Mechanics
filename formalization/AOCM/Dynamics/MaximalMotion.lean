/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.LocalMotion

/-!
# Maximal configuration motions

This is the second-order specialization of the general theory in
`AOCM.Evolution.MaximalMotion`. `AOCM.Dynamics.EvolutionProperties` proves
that the two constructions have the same maximal intervals and state trajectories.

The maximal domain is the union of the domains of all motions through the
specified state. Overlap uniqueness makes their state values independent of
the chosen representative. Local agreement then supplies the differential
equation on the union.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.MaximalMotion

variable (M : MechanicalModel) (z₀ : M.domain.Point)

/-- All times reached by some motion with the prescribed initial state. -/
def times : Set ℝ :=
  {t | ∃ (I : TimeInterval) (γ : Motion M I), γ.HasInitialState z₀ ∧ t ∈ I.openSet}

theorem times_open : IsOpen (times M z₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨I, γ, hγ, ht⟩
  exact Filter.mem_of_superset (I.openSet.isOpen.mem_nhds ht)
    (fun s hs => ⟨I, γ, hγ, hs⟩)

theorem initial_time_mem : M.domain.time z₀ ∈ times M z₀ := by
  obtain ⟨I, γ, hγ⟩ := exists_motion_through M z₀
  exact ⟨I, γ, hγ, γ.initialState_time_mem hγ⟩

theorem times_ordConnected : Set.OrdConnected (times M z₀) := by
  constructor
  rintro x ⟨I, γ, hγ, hx⟩ y ⟨J, δ, hδ, hy⟩ t ⟨hxt, hty⟩
  by_cases ht : t ≤ M.domain.time z₀
  · exact ⟨I, γ, hγ, I.ordConnected.out hx (γ.initialState_time_mem hγ) ⟨hxt, ht⟩⟩
  · exact ⟨J, δ, hδ, J.ordConnected.out (δ.initialState_time_mem hδ) hy
      ⟨le_of_not_ge ht, hty⟩⟩

/-- The union is again a nonempty open time interval. -/
def interval : TimeInterval :=
  ⟨⟨times M z₀, times_open M z₀⟩,
    ⟨M.domain.time z₀, initial_time_mem M z₀⟩, times_ordConnected M z₀⟩

/-- A local representative at a time in the union; the final state is choice-independent. -/
def representative (t : (interval M z₀).Point) :
    Σ I : TimeInterval, {γ : Motion M I // γ.HasInitialState z₀ ∧ t.val ∈ I.openSet} := by
  apply Classical.choice
  obtain ⟨I, γ, hγ, ht⟩ := t.property
  exact ⟨⟨I, γ, hγ, ht⟩⟩

def state (t : (interval M z₀).Point) : M.domain.Point :=
  let w := representative M z₀ t
  w.2.val.admissibleHistory.stateHistory ⟨t.val, w.2.property.2⟩

/-- Every local representative gives the same state. -/
theorem state_eq {I : TimeInterval} (γ : Motion M I) (hγ : γ.HasInitialState z₀)
    (t : (interval M z₀).Point) (ht : t.val ∈ I.openSet) :
    state M z₀ t = γ.admissibleHistory.stateHistory ⟨t.val, ht⟩ := by
  let w := representative M z₀ t
  exact w.2.val.state_eq_on_overlap γ w.2.property.1 hγ t.val w.2.property.2 ht

/-- The pasted state curve agrees locally with any motion through the initial state. -/
theorem extend_eventuallyEq {I : TimeInterval} (γ : Motion M I)
    (hγ : γ.HasInitialState z₀) (t : I.Point) :
    (interval M z₀).extend (state M z₀) =ᶠ[nhds (t : ℝ)]
      I.extend γ.toIntegralCurve.curve := by
  filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
  have hm : s ∈ (interval M z₀).openSet := ⟨I, γ, hγ, hs⟩
  change (interval M z₀).extend (state M z₀) (⟨s, hm⟩ : (interval M z₀).Point) =
    I.extend γ.toIntegralCurve.curve (⟨s, hs⟩ : I.Point)
  rw [TimeInterval.extend_apply, TimeInterval.extend_apply]
  exact state_eq M z₀ γ hγ _ hs

set_option backward.isDefEq.respectTransparency false in
/-- Local agreement transfers the differential equation to the union. -/
theorem integralCurveOn :
    IsMIntegralCurveOn ((interval M z₀).extend (state M z₀)) M.law.toFun
      (interval M z₀).openSet := by
  intro t ht
  obtain ⟨I, γ, hγ, hI⟩ := ht
  have he := extend_eventuallyEq M z₀ γ hγ ⟨t, hI⟩
  have hd := (γ.toIntegralCurve.extend_isMIntegralCurveAt ⟨t, hI⟩).hasMFDerivAt
  have hc := hd.congr_of_eventuallyEq he
  apply HasMFDerivAt.hasMFDerivWithinAt
  convert! hc using 1
  rw [he.eq_of_nhds]
  rfl

theorem state_time (t : (interval M z₀).Point) :
    M.domain.time (state M z₀ t) = t.val := by
  let w := representative M z₀ t
  exact w.2.val.admissibleHistory.stateHistory_time ⟨t.val, w.2.property.2⟩

/-- The normalized state curve on the union, with its regularity supplied by the ODE. -/
def integralCurve : NormalizedIntegralCurve M (interval M z₀) :=
  NormalizedIntegralCurve.ofIntegralCurveOn _ (integralCurveOn M z₀) (by
    intro t ht
    change M.domain.time ((interval M z₀).extend (state M z₀)
      (⟨t, ht⟩ : (interval M z₀).Point)) = t
    rw [TimeInterval.extend_apply]
    exact state_time M z₀ ⟨t, ht⟩)

/-- The configuration motion obtained by gluing every local motion through the state. -/
def motion : Motion M (interval M z₀) := (integralCurve M z₀).toMotion

@[simp] theorem motion_state (t : (interval M z₀).Point) :
    (motion M z₀).admissibleHistory.stateHistory t = state M z₀ t := by
  change (integralCurve M z₀).toMotion.admissibleHistory.stateHistory t = _
  rw [NormalizedIntegralCurve.toMotion_stateHistory]
  exact TimeInterval.extend_apply _ _ t

theorem hasInitialState : (motion M z₀).HasInitialState z₀ := by
  obtain ⟨I, γ, hγ⟩ := exists_motion_through M z₀
  refine ⟨⟨M.domain.time z₀, initial_time_mem M z₀⟩, ?_⟩
  rw [motion_state, state_eq M z₀ γ hγ _ (γ.initialState_time_mem hγ)]
  exact γ.state_at_initial hγ _ rfl

/-- Every motion through the given state is a restriction of the constructed motion. -/
theorem extends_every_motion {I : TimeInterval} (γ : Motion M I) (hγ : γ.HasInitialState z₀) :
    (motion M z₀).Extends γ := by
  refine ⟨fun t ht => ⟨I, γ, hγ, ht⟩, ?_⟩
  intro t
  have he := state_eq M z₀ γ hγ
    (⟨t.val, ⟨I, γ, hγ, t.property⟩⟩ : (interval M z₀).Point) t.property
  rw [← motion_state] at he
  exact congrArg M.domain.configuration he

theorem isMaximal : (motion M z₀).IsMaximal := by
  intro J δ hδ
  have hi := δ.initialState_of_extends (motion M z₀) hδ (hasInitialState M z₀)
  apply le_antisymm
  · exact (extends_every_motion M z₀ δ hi).choose
  · exact hδ.choose

end AOCM.MaximalMotion

namespace AOCM

/-- Second-order specialization of `thm:local`'s restriction property, initial state and maximality. -/
theorem exists_maximal_motion_extending_all (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃ (I : TimeInterval) (γ : Motion M I), γ.HasInitialState z₀ ∧ γ.IsMaximal ∧
      ∀ (J : TimeInterval) (δ : Motion M J), δ.HasInitialState z₀ → γ.Extends δ := by
  exact ⟨MaximalMotion.interval M z₀, MaximalMotion.motion M z₀,
    MaximalMotion.hasInitialState M z₀, MaximalMotion.isMaximal M z₀,
    fun _ δ hδ => MaximalMotion.extends_every_motion M z₀ δ hδ⟩

/-- Second-order specialization of `thm:local`: a unique maximal configuration motion. -/
theorem existsUnique_maximal_motion (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃! p : (I : TimeInterval) × Motion M I, p.2.HasInitialState z₀ ∧ p.2.IsMaximal := by
  refine ⟨⟨MaximalMotion.interval M z₀, MaximalMotion.motion M z₀⟩,
    ⟨MaximalMotion.hasInitialState M z₀, MaximalMotion.isMaximal M z₀⟩, ?_⟩
  rintro ⟨J, δ⟩ ⟨hδ, hmax⟩
  have he := MaximalMotion.extends_every_motion M z₀ δ hδ
  have hJ : MaximalMotion.interval M z₀ = J := TimeInterval.ext
    (hmax _ (MaximalMotion.motion M z₀) he)
  cases hJ
  have heq : δ = MaximalMotion.motion M z₀ := by
    apply Motion.eq_of_state_eq _ _ ⟨M.domain.time z₀, MaximalMotion.initial_time_mem M z₀⟩
    exact (δ.state_at_initial hδ _ rfl).trans
      ((MaximalMotion.motion M z₀).state_at_initial (MaximalMotion.hasInitialState M z₀) _ rfl).symm
  cases heq
  rfl

end AOCM
