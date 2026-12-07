/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.MotionLifting
public import AOCM.Evolution.Identification
public import Mathlib.Topology.Connected.Clopen

/-!
# Local existence and uniqueness of configuration motions

These are the configuration-motion consequences of the state integral-curve
theorems. Maximal extension is a separate step.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

namespace SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- Integral-curve uniqueness on any admitted time interval, including unbounded ones. -/
theorem integralCurve_unique_interval (Γ : SecondOrderField D) (I : TimeInterval)
    {η₁ η₂ : ℝ → D.Point} {s₀ : ℝ} (hs₀ : s₀ ∈ I.openSet)
    (h₁ : IsMIntegralCurveOn η₁ Γ.toFun I.openSet)
    (h₂ : IsMIntegralCurveOn η₂ Γ.toFun I.openSet) (h₀ : η₁ s₀ = η₂ s₀) :
    Set.EqOn η₁ η₂ I.openSet := by
  let : PreconnectedSpace I.Point :=
    isPreconnected_iff_preconnectedSpace.mp I.ordConnected.isPreconnected
  have hc : IsClosed {t : I.Point | η₁ t = η₂ t} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp h₁.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp h₂.continuousOn)
  have ho : IsOpen {t : I.Point | η₁ t = η₂ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have he := Γ.local_integralCurve_unique
      (h₁.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property))
      (h₂.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property)) ht
    exact he.comp_tendsto continuous_subtype_val.continuousAt
  have hall := (IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨s₀, hs₀⟩, h₀⟩)
  intro t ht
  have hh : (⟨t, ht⟩ : I.Point) ∈ {s : I.Point | η₁ s = η₂ s} := by rw [hall]; trivial
  exact hh

end SecondOrderField

/-- Through every admitted state there is a configuration motion at its physical time. -/
theorem exists_motion_through (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃ (I : TimeInterval) (γ : Motion M I), γ.HasInitialState z₀ := by
  let t₀ := M.domain.time z₀
  obtain ⟨η, hη₀, hη⟩ := M.law.exists_local_integralCurve t₀ z₀
  obtain ⟨ε, hε, hcurve⟩ := isMIntegralCurveAt_iff'.mp hη
  rw [Real.ball_eq_Ioo] at hcurve
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
  let I : TimeInterval := ⟨⟨Set.Ioo (t₀ - ε) (t₀ + ε), isOpen_Ioo⟩,
    ⟨t₀, ht₀⟩, Set.ordConnected_Ioo⟩
  have ht : ∀ t ∈ I.openSet, M.domain.time (η t) = t := by
    intro t ht
    have he := M.law.time_eq_initial_add hcurve ht₀ t ht
    rw [hη₀] at he
    dsimp [t₀] at he
    linarith
  let ηI := NormalizedIntegralCurve.ofIntegralCurveOn (M := M) (I := I) η hcurve ht
  refine ⟨I, ηI.toMotion, ⟨⟨t₀, ht₀⟩, ?_⟩⟩
  rw [ηI.toMotion_stateHistory]
  exact hη₀

namespace NormalizedIntegralCurve

variable {M : MechanicalModel} {I : TimeInterval}

/-- The extension satisfies the differential equation throughout its admitted interval. -/
theorem extend_isMIntegralCurveOn (η : NormalizedIntegralCurve M I) :
    IsMIntegralCurveOn (I.extend η.curve) M.law.toFun I.openSet := by
  intro t ht
  exact (η.extend_isMIntegralCurveAt ⟨t, ht⟩).hasMFDerivAt.hasMFDerivWithinAt

end NormalizedIntegralCurve

namespace Motion

variable {M : MechanicalModel} {I J : TimeInterval}

/-- The initial-state witness necessarily occurs at the state's recorded time. -/
theorem state_at_initial (γ : Motion M I) {z₀ : M.domain.Point}
    (hγ : γ.HasInitialState z₀) (t : I.Point) (ht : t.val = M.domain.time z₀) :
    γ.admissibleHistory.stateHistory t = z₀ := by
  obtain ⟨s, hs⟩ := hγ
  have he := congrArg M.domain.time hs
  have hst : s = t := Subtype.ext (he.trans ht.symm)
  simpa only [hst] using hs

/-- Motions with the same initial state agree on their entire common domain. -/
theorem state_eq_on_overlap (γ : Motion M I) (δ : Motion M J) {z₀ : M.domain.Point}
    (hγ : γ.HasInitialState z₀) (hδ : δ.HasInitialState z₀)
    (t : ℝ) (hI : t ∈ I.openSet) (hJ : t ∈ J.openSet) :
    γ.admissibleHistory.stateHistory ⟨t, hI⟩ =
      δ.admissibleHistory.stateHistory ⟨t, hJ⟩ := by
  have hI₀ := γ.initialState_time_mem hγ
  have hJ₀ := δ.initialState_time_mem hδ
  let K : TimeInterval := ⟨I.openSet ⊓ J.openSet,
    ⟨M.domain.time z₀, hI₀, hJ₀⟩, I.ordConnected.inter J.ordConnected⟩
  have he := M.law.integralCurve_unique_interval K ⟨hI₀, hJ₀⟩
    (γ.toIntegralCurve.extend_isMIntegralCurveOn.mono Set.inter_subset_left)
    (δ.toIntegralCurve.extend_isMIntegralCurveOn.mono Set.inter_subset_right)
    (by
      change I.extend γ.toIntegralCurve.curve (⟨_, hI₀⟩ : I.Point) =
        J.extend δ.toIntegralCurve.curve (⟨_, hJ₀⟩ : J.Point)
      rw [I.extend_apply, J.extend_apply]
      exact (γ.state_at_initial hγ _ rfl).trans (δ.state_at_initial hδ _ rfl).symm)
  have ht := he (show t ∈ K.openSet from ⟨hI, hJ⟩)
  change I.extend γ.toIntegralCurve.curve (⟨t, hI⟩ : I.Point) =
    J.extend δ.toIntegralCurve.curve (⟨t, hJ⟩ : J.Point) at ht
  rw [I.extend_apply, J.extend_apply] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- Extending a configuration history preserves its full state, including velocity. -/
theorem state_eq_of_extends (δ : Motion M J) (γ : Motion M I) (h : δ.Extends γ)
    (t : I.Point) :
    δ.admissibleHistory.stateHistory (TopologicalSpace.Opens.inclusion h.choose t) =
      γ.admissibleHistory.stateHistory t := by
  have he : I.extend γ.admissibleHistory.history =ᶠ[nhds (t : ℝ)]
      J.extend δ.admissibleHistory.history := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    change I.extend γ.admissibleHistory.history (⟨s, hs⟩ : I.Point) =
      J.extend δ.admissibleHistory.history (⟨s, h.choose hs⟩ : J.Point)
    rw [TimeInterval.extend_apply, TimeInterval.extend_apply]
    exact (h.choose_spec ⟨s, hs⟩).symm
  have hv := congrArg (fun f => f (1 : ℝ))
    (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := M.configuration.model))
  rw [I.mfderiv_extend _ t (γ.admissibleHistory.history.contMDiff.of_le (by norm_num) t),
    J.mfderiv_extend _ (TopologicalSpace.Opens.inclusion h.choose t)
      (δ.admissibleHistory.history.contMDiff.of_le (by norm_num) _)] at hv
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Bundle.TotalSpace.ext (h.choose_spec t)
    exact heq_of_eq hv.symm

/-- Every extension retains the original initial state. -/
theorem initialState_of_extends (δ : Motion M J) (γ : Motion M I)
    (h : δ.Extends γ) {z₀ : M.domain.Point} (hγ : γ.HasInitialState z₀) :
    δ.HasInitialState z₀ := by
  obtain ⟨t, ht⟩ := hγ
  exact ⟨TopologicalSpace.Opens.inclusion h.choose t, (δ.state_eq_of_extends γ h t).trans ht⟩

/-- Motions on the same time interval agree when they share one state. -/
theorem eq_of_state_eq (γ δ : Motion M I) (t₀ : I.Point)
    (h₀ : γ.admissibleHistory.stateHistory t₀ = δ.admissibleHistory.stateHistory t₀) :
    γ = δ := by
  have he := M.law.integralCurve_unique_interval I t₀.property
    γ.toIntegralCurve.extend_isMIntegralCurveOn δ.toIntegralCurve.extend_isMIntegralCurveOn
    (by simpa only [TimeInterval.extend_apply] using
      (show γ.toIntegralCurve.curve t₀ = δ.toIntegralCurve.curve t₀ from h₀))
  apply Motion.ext
  intro t
  have ht := he t.property
  simp only [TimeInterval.extend_apply] at ht
  exact congrArg M.domain.configuration ht

end Motion

namespace SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

@[ext] theorem ext {Γ₁ Γ₂ : SecondOrderField D} (h : Γ₁.toFun = Γ₂.toFun) : Γ₁ = Γ₂ := by
  cases Γ₁ with
  | mk F₁ h₁ =>
    cases Γ₂ with
    | mk F₂ h₂ =>
      have hF : F₁ = F₂ := EvolutionField.ext h
      cases hF
      rfl

/-- Equality of second-order laws can be tested using the normalized motions of their
associated evolution models, on the same domain and every time interval. -/
theorem eq_iff_same_evolution_motions (Γ₁ Γ₂ : SecondOrderField D) :
    Γ₁ = Γ₂ ↔ ∀ (I : TimeInterval)
      (η : ContMDiffMap 𝓘(ℝ, ℝ) Q.evolutionModel I.Point D.Point 1),
      Γ₁.toEvolutionModel.IsMotion η ↔ Γ₂.toEvolutionModel.IsMotion η := by
  change Γ₁ = Γ₂ ↔ ∀ (I : TimeInterval)
    (η : ContMDiffMap 𝓘(ℝ, ℝ) Q.tangentStateSpace.extendedModel I.Point
      D.toStateDomain.Point 1),
    (EvolutionModel.mk Q.tangentStateSpace D.toStateDomain Γ₁.toEvolutionField).IsMotion η ↔
      (EvolutionModel.mk Q.tangentStateSpace D.toStateDomain Γ₂.toEvolutionField).IsMotion η
  rw [← EvolutionField.eq_iff_same_motions Γ₁.toEvolutionField Γ₂.toEvolutionField]
  constructor
  · exact congrArg SecondOrderField.toEvolutionField
  · intro h
    exact SecondOrderField.ext (congrArg EvolutionField.toFun h)

/-- Second-order specialization of `prop:motion-family`: equality of all configuration-motion families
is equivalent
to equality of the bundled second-order laws on the same domain. -/
theorem eq_iff_same_motions (Γ₁ Γ₂ : SecondOrderField D) :
    Γ₁ = Γ₂ ↔ ∀ (I : TimeInterval) (γ : AdmissibleHistory D I),
      γ.IsMotion Γ₁ ↔ γ.IsMotion Γ₂ := by
  constructor
  · rintro rfl
    exact fun _ _ => Iff.rfl
  · intro h
    apply SecondOrderField.ext
    funext z
    let M := MechanicalModel.mk Q D Γ₁
    obtain ⟨I, γ, t, ht⟩ := exists_motion_through M z
    have h₂ := (h I γ.admissibleHistory).mp γ.equation
    have hvalue := (γ.equation t).symm.trans (h₂ t)
    change Γ₁.toFun (γ.admissibleHistory.stateHistory t) =
      Γ₂.toFun (γ.admissibleHistory.stateHistory t) at hvalue
    rw [ht] at hvalue
    exact hvalue

end SecondOrderField

end AOCM
