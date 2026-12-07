/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.LocalMotion

/-!
# Maximal evolution motions

The maximal domain is the union of the domains of all motions through the
specified state, on any state manifold. Overlap uniqueness makes their state values independent of
the chosen representative. Local agreement then supplies the differential
equation on the union.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.EvolutionModel.Motion

variable {E : EvolutionModel} {I J : TimeInterval}

/-- The admitted state occurs at some time in the motion's interval. -/
def HasInitialState (η : E.Motion I) (z₀ : E.domain.Point) : Prop :=
  ∃ t : I.Point, η.curve t = z₀

/-- The larger-domain motion restricts to the specified state motion. -/
def Extends (ξ : E.Motion J) (η : E.Motion I) : Prop :=
  ∃ h : I.openSet ≤ J.openSet, ∀ t : I.Point,
    ξ.curve (TopologicalSpace.Opens.inclusion h t) = η.curve t

/-- No extension enlarges the motion's time interval. -/
def IsMaximal (η : E.Motion I) : Prop :=
  ∀ (J : TimeInterval) (ξ : E.Motion J), ξ.Extends η → J.openSet = I.openSet

/-- An initial state is reached at its recorded physical time. -/
theorem initialState_time_mem (η : E.Motion I) {z₀ : E.domain.Point}
    (hη : η.HasInitialState z₀) : E.domain.time z₀ ∈ I.openSet := by
  obtain ⟨t, ht⟩ := hη
  rw [← ht, η.time_eq]
  exact t.property

/-- Any witness of the initial physical time recovers the initial state. -/
theorem state_at_initial (η : E.Motion I) {z₀ : E.domain.Point}
    (hη : η.HasInitialState z₀) (t : I.Point) (ht : t.val = E.domain.time z₀) :
    η.curve t = z₀ := by
  obtain ⟨s, hs⟩ := hη
  have he := (η.time_eq s).symm.trans (congrArg E.domain.time hs)
  have hst : s = t := Subtype.ext (he.trans ht.symm)
  simpa only [hst] using hs

/-- Motions through one admitted state agree throughout their common interval. -/
theorem state_eq_on_overlap (η : E.Motion I) (ξ : E.Motion J)
    {z₀ : E.domain.Point}
    (hη : η.HasInitialState z₀) (hξ : ξ.HasInitialState z₀)
    (t : ℝ) (hI : t ∈ I.openSet) (hJ : t ∈ J.openSet) :
    η.curve ⟨t, hI⟩ = ξ.curve ⟨t, hJ⟩ :=
  η.eq_on_overlap ξ (η.initialState_time_mem hη) (ξ.initialState_time_mem hξ)
    ((η.state_at_initial hη _ rfl).trans (ξ.state_at_initial hξ _ rfl).symm) t hI hJ

/-- An extension retains the original initial state. -/
theorem initialState_of_extends (ξ : E.Motion J) (η : E.Motion I)
    (h : ξ.Extends η) {z₀ : E.domain.Point} (hη : η.HasInitialState z₀) :
    ξ.HasInitialState z₀ := by
  obtain ⟨t, ht⟩ := hη
  exact ⟨TopologicalSpace.Opens.inclusion h.choose t, (h.choose_spec t).trans ht⟩

end AOCM.EvolutionModel.Motion

namespace AOCM.EvolutionModel.MaximalMotion

variable (E : EvolutionModel) (z₀ : E.domain.Point)

/-- All times reached by some motion with the prescribed initial state. -/
def times : Set ℝ :=
  {t | ∃ (I : TimeInterval) (γ : E.Motion I), γ.HasInitialState z₀ ∧ t ∈ I.openSet}

theorem times_open : IsOpen (times E z₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨I, γ, hγ, ht⟩
  exact Filter.mem_of_superset (I.openSet.isOpen.mem_nhds ht)
    (fun s hs => ⟨I, γ, hγ, hs⟩)

theorem initial_time_mem : E.domain.time z₀ ∈ times E z₀ := by
  obtain ⟨I, γ, hγ⟩ := exists_motion_through E z₀
  exact ⟨I, γ, hγ, γ.initialState_time_mem hγ⟩

theorem times_ordConnected : Set.OrdConnected (times E z₀) := by
  constructor
  rintro x ⟨I, γ, hγ, hx⟩ y ⟨J, δ, hδ, hy⟩ t ⟨hxt, hty⟩
  by_cases ht : t ≤ E.domain.time z₀
  · exact ⟨I, γ, hγ, I.ordConnected.out hx (γ.initialState_time_mem hγ) ⟨hxt, ht⟩⟩
  · exact ⟨J, δ, hδ, J.ordConnected.out (δ.initialState_time_mem hδ) hy
      ⟨le_of_not_ge ht, hty⟩⟩

/-- The union is again a nonempty open time interval. -/
def interval : TimeInterval :=
  ⟨⟨times E z₀, times_open E z₀⟩,
    ⟨E.domain.time z₀, initial_time_mem E z₀⟩, times_ordConnected E z₀⟩

/-- A local representative at a time in the union; the final state is choice-independent. -/
def representative (t : (interval E z₀).Point) :
    Σ I : TimeInterval, {γ : E.Motion I // γ.HasInitialState z₀ ∧ t.val ∈ I.openSet} := by
  apply Classical.choice
  obtain ⟨I, γ, hγ, ht⟩ := t.property
  exact ⟨⟨I, γ, hγ, ht⟩⟩

def state (t : (interval E z₀).Point) : E.domain.Point :=
  let w := representative E z₀ t
  w.2.val.curve ⟨t.val, w.2.property.2⟩

/-- Every local representative gives the same state. -/
theorem state_eq {I : TimeInterval} (γ : E.Motion I) (hγ : γ.HasInitialState z₀)
    (t : (interval E z₀).Point) (ht : t.val ∈ I.openSet) :
    state E z₀ t = γ.curve ⟨t.val, ht⟩ := by
  let w := representative E z₀ t
  exact w.2.val.state_eq_on_overlap γ w.2.property.1 hγ t.val w.2.property.2 ht

/-- The pasted state curve agrees locally with any motion through the initial state. -/
theorem extend_eventuallyEq {I : TimeInterval} (γ : E.Motion I)
    (hγ : γ.HasInitialState z₀) (t : I.Point) :
    (interval E z₀).extend (state E z₀) =ᶠ[nhds (t : ℝ)]
      I.extend γ.curve := by
  filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
  have hm : s ∈ (interval E z₀).openSet := ⟨I, γ, hγ, hs⟩
  change (interval E z₀).extend (state E z₀) (⟨s, hm⟩ : (interval E z₀).Point) =
    I.extend γ.curve (⟨s, hs⟩ : I.Point)
  rw [TimeInterval.extend_apply, TimeInterval.extend_apply]
  exact state_eq E z₀ γ hγ _ hs

set_option backward.isDefEq.respectTransparency false in
/-- Local agreement transfers the differential equation to the union. -/
theorem integralCurveOn :
    IsMIntegralCurveOn ((interval E z₀).extend (state E z₀)) E.field.toFun
      (interval E z₀).openSet := by
  intro t ht
  obtain ⟨I, γ, hγ, hI⟩ := ht
  have he := extend_eventuallyEq E z₀ γ hγ ⟨t, hI⟩
  have hd := (γ.extend_isMIntegralCurveAt ⟨t, hI⟩).hasMFDerivAt
  have hc := hd.congr_of_eventuallyEq he
  apply HasMFDerivAt.hasMFDerivWithinAt
  convert! hc using 1
  rw [he.eq_of_nhds]
  rfl

theorem state_time (t : (interval E z₀).Point) :
    E.domain.time (state E z₀ t) = t.val := by
  let w := representative E z₀ t
  exact w.2.val.time_eq ⟨t.val, w.2.property.2⟩

/-- The normalized state motion obtained by pasting every local motion. -/
def motion : E.Motion (interval E z₀) :=
  Motion.ofIntegralCurveOn ((interval E z₀).extend (state E z₀))
    (integralCurveOn E z₀) (by
      intro t ht
      change E.domain.time ((interval E z₀).extend (state E z₀)
        (⟨t, ht⟩ : (interval E z₀).Point)) = t
      rw [TimeInterval.extend_apply]
      exact state_time E z₀ ⟨t, ht⟩) (by
      intro t ht
      obtain ⟨I, γ, hγ, hI⟩ := ht
      exact (γ.extend_contMDiffAt ⟨t, hI⟩).congr_of_eventuallyEq
        (extend_eventuallyEq E z₀ γ hγ ⟨t, hI⟩))

@[simp] theorem motion_state (t : (interval E z₀).Point) :
    (motion E z₀).curve t = state E z₀ t :=
  TimeInterval.extend_apply _ _ t

theorem hasInitialState : (motion E z₀).HasInitialState z₀ := by
  obtain ⟨I, γ, hγ⟩ := exists_motion_through E z₀
  refine ⟨⟨E.domain.time z₀, initial_time_mem E z₀⟩, ?_⟩
  rw [motion_state, state_eq E z₀ γ hγ _ (γ.initialState_time_mem hγ)]
  exact γ.state_at_initial hγ _ rfl

/-- Every motion through the given state is a restriction of the constructed motion. -/
theorem extends_every_motion {I : TimeInterval} (γ : E.Motion I) (hγ : γ.HasInitialState z₀) :
    (motion E z₀).Extends γ := by
  refine ⟨fun t ht => ⟨I, γ, hγ, ht⟩, ?_⟩
  intro t
  have he := state_eq E z₀ γ hγ
    (⟨t.val, ⟨I, γ, hγ, t.property⟩⟩ : (interval E z₀).Point) t.property
  rw [← motion_state] at he
  exact he

theorem isMaximal : (motion E z₀).IsMaximal := by
  intro J δ hδ
  have hi := δ.initialState_of_extends (motion E z₀) hδ (hasInitialState E z₀)
  apply le_antisymm
  · exact (extends_every_motion E z₀ δ hi).choose
  · exact hδ.choose

end AOCM.EvolutionModel.MaximalMotion

namespace AOCM.EvolutionModel

/-- `thm:local`'s restriction property, together with initial state and maximality. -/
theorem exists_maximal_motion_extending_all (E : EvolutionModel)
    (z₀ : E.domain.Point) :
    ∃ (I : TimeInterval) (γ : E.Motion I), γ.HasInitialState z₀ ∧ γ.IsMaximal ∧
      ∀ (J : TimeInterval) (δ : E.Motion J), δ.HasInitialState z₀ → γ.Extends δ := by
  exact ⟨MaximalMotion.interval E z₀, MaximalMotion.motion E z₀,
    MaximalMotion.hasInitialState E z₀, MaximalMotion.isMaximal E z₀,
    fun _ δ hδ => MaximalMotion.extends_every_motion E z₀ δ hδ⟩

/-- `thm:local`: a unique maximal state motion through every admitted state. -/
theorem existsUnique_maximal_motion (E : EvolutionModel)
    (z₀ : E.domain.Point) :
    ∃! p : (I : TimeInterval) × E.Motion I, p.2.HasInitialState z₀ ∧ p.2.IsMaximal := by
  refine ⟨⟨MaximalMotion.interval E z₀, MaximalMotion.motion E z₀⟩,
    ⟨MaximalMotion.hasInitialState E z₀, MaximalMotion.isMaximal E z₀⟩, ?_⟩
  rintro ⟨J, δ⟩ ⟨hδ, hmax⟩
  have he := MaximalMotion.extends_every_motion E z₀ δ hδ
  have hJ : MaximalMotion.interval E z₀ = J := TimeInterval.ext
    (hmax _ (MaximalMotion.motion E z₀) he)
  cases hJ
  have heq : δ = MaximalMotion.motion E z₀ := by
    apply Motion.eq_of_state_eq _ _ ⟨E.domain.time z₀, MaximalMotion.initial_time_mem E z₀⟩
    exact (δ.state_at_initial hδ _ rfl).trans
      ((MaximalMotion.motion E z₀).state_at_initial (MaximalMotion.hasInitialState E z₀) _ rfl).symm
  cases heq
  rfl

end AOCM.EvolutionModel
