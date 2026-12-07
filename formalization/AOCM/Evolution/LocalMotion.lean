/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.CurveRegularity
public import AOCM.Evolution.LocalEvolution
public import Mathlib.Topology.Connected.Clopen

/-!
# Motions of an evolution model

Every admitted state lies on a locally defined motion at its recorded time.
Motions with the same initial state agree throughout their common interval.
These conclusions use the clock condition and the local existence and uniqueness
certificates carried by every model. C¹ field regularity is one sufficient source of both.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

namespace EvolutionField

variable {S : StateManifold} {U : StateDomain S}

/-- The clock identity holds throughout an arbitrary connected open time interval. -/
theorem time_eq_initial_add_interval (X : EvolutionField U) (I : TimeInterval)
    {η : ℝ → U.Point} {s₀ : ℝ} (hη : IsMIntegralCurveOn η X.toFun I.openSet)
    (hs₀ : s₀ ∈ I.openSet) :
    ∀ s ∈ I.openSet, U.time (η s) = U.time (η s₀) + (s - s₀) := by
  have hf : ∀ s ∈ I.openSet, HasDerivAt (fun r => U.time (η r)) 1 s :=
    fun s hs => X.time_hasDerivAt (hη.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds hs))
  have hg : ∀ s, HasDerivAt (fun r => U.time (η s₀) + (r - s₀)) 1 s :=
    fun s => ((hasDerivAt_id s).sub_const s₀).const_add _
  exact I.openSet.isOpen.eqOn_of_deriv_eq I.ordConnected.isPreconnected
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv.trans (hg s).deriv.symm) hs₀ (by simp)

end EvolutionField

namespace EvolutionField.Motion

variable {S : StateManifold} {U : StateDomain S} {Γ : EvolutionField U} {I : TimeInterval}

set_option backward.isDefEq.respectTransparency false in
/-- A motion satisfies mathlib's integral-curve equation near every admitted time. -/
theorem extend_isMIntegralCurveAt (η : Γ.Motion I) (t : I.Point) :
    IsMIntegralCurveAt (I.extend η.curve) Γ.toFun (t : ℝ) := by
  filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
  let u : I.Point := ⟨s, hs⟩
  have he := ((I.contMDiffAt_extend_iff η.curve u).mpr (η.curve.contMDiff u)).mdifferentiableAt
    (by simp)
  apply he.hasMFDerivAt.congr_mfderiv
  rw [I.mfderiv_extend η.curve u (η.curve.contMDiff u)]
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  have hv := η.equation u
  have hr : r = r • (1 : ℝ) := by simp
  conv_lhs => rw [hr]
  rw [map_smul, hv]
  change r • Γ.toFun (η.curve u) = r • Γ.toFun (I.extend η.curve (u : ℝ))
  rw [I.extend_apply]

/-- The extension satisfies the differential equation on the entire admitted interval. -/
theorem extend_isMIntegralCurveOn (η : Γ.Motion I) :
    IsMIntegralCurveOn (I.extend η.curve) Γ.toFun I.openSet := by
  intro t ht
  exact (η.extend_isMIntegralCurveAt ⟨t, ht⟩).hasMFDerivAt.hasMFDerivWithinAt

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a normalized integral curve to a bundled evolution motion. -/
def ofIntegralCurveOn (η : ℝ → U.Point)
    (hη : IsMIntegralCurveOn η Γ.toFun I.openSet)
    (htime : ∀ t ∈ I.openSet, U.time (η t) = t)
    (hregular : ∀ t ∈ I.openSet, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t) :
    Γ.Motion I := by
  refine ofIsMotion ⟨fun t => η t,
    fun t => contMDiffAt_subtype_iff.mpr (hregular t t.property)⟩ ?_
  refine ⟨(fun t => htime t t.property), ?_⟩
  intro t
  have hd := (hη.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property)).hasMFDerivAt
  have hc := hd.comp t (I.hasMFDerivAt_val t)
  have he := congrArg (fun f => f (1 : ℝ)) hc.mfderiv
  convert! he using 1
  change Γ.toFun (η t) = (1 : ℝ) • Γ.toFun (η t)
  exact (one_smul ℝ _).symm

/-- A raw classical motion has a C¹ germ at each admitted time. -/
theorem extend_contMDiffAt (η : Γ.Motion I) (t : I.Point) :
    ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 (I.extend η.curve) (t : ℝ) :=
  (I.contMDiffAt_extend_iff η.curve t).mpr (η.curve.contMDiff t)

end EvolutionField.Motion

namespace EvolutionField

variable {S : StateManifold} {U : StateDomain S}

/-- Direct classical local existence produces a normalized raw-field motion. -/
theorem exists_motion_through (Γ : EvolutionField U) [Γ.HasLocalExistence] (z₀ : U.Point) :
    ∃ (I : TimeInterval) (η : Γ.Motion I) (t₀ : I.Point), η.curve t₀ = z₀ := by
  let t₀ := U.time z₀
  obtain ⟨η, hη₀, hη, hrη⟩ := Γ.exists_local_c1_integralCurve t₀ z₀
  have hrnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hrη
  obtain ⟨ε, hε, hgood⟩ := Metric.mem_nhds_iff.mp (hη.and hrnear)
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
  let I : TimeInterval := ⟨⟨Set.Ioo (t₀ - ε) (t₀ + ε), isOpen_Ioo⟩,
    ⟨t₀, ht₀⟩, Set.ordConnected_Ioo⟩
  have hcurve : IsMIntegralCurveOn η Γ.toFun I.openSet := by
    intro t ht
    exact (hgood (by simpa [I, Real.ball_eq_Ioo] using ht)).1.hasMFDerivWithinAt
  have hregular : ∀ t ∈ I.openSet, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t := by
    intro t ht
    exact (hgood (by simpa [I, Real.ball_eq_Ioo] using ht)).2
  have ht : ∀ t ∈ I.openSet, U.time (η t) = t := by
    intro t ht
    have he := Γ.time_eq_initial_add hcurve ht₀ t ht
    rw [hη₀] at he
    dsimp [t₀] at he
    linarith
  exact ⟨I, Motion.ofIntegralCurveOn η hcurve ht hregular, ⟨t₀, ht₀⟩, hη₀⟩

/-- A clock-normalized classical integral-curve germ restricts to a motion.
Its extension agrees with the original germ, so no solution information is lost. -/
theorem exists_motion_of_integralCurveAt (Γ : EvolutionField U)
    {η : ℝ → U.Point} {t₀ : ℝ} (htime : U.time (η t₀) = t₀)
    (hη : IsMIntegralCurveAt η Γ.toFun t₀)
    (hrη : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t₀) :
    ∃ (I : TimeInterval) (ξ : Γ.Motion I) (t : I.Point),
      t.val = t₀ ∧ ξ.curve t = η t₀ ∧ I.extend ξ.curve =ᶠ[nhds t₀] η := by
  have hrnear := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hrη
  obtain ⟨ε, hε, hgood⟩ := Metric.mem_nhds_iff.mp (hη.and hrnear)
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - ε) (t₀ + ε) := by constructor <;> linarith
  let I : TimeInterval := ⟨⟨Set.Ioo (t₀ - ε) (t₀ + ε), isOpen_Ioo⟩,
    ⟨t₀, ht₀⟩, Set.ordConnected_Ioo⟩
  have hcurve : IsMIntegralCurveOn η Γ.toFun I.openSet := by
    intro t ht
    exact (hgood (by simpa [I, Real.ball_eq_Ioo] using ht)).1.hasMFDerivWithinAt
  have hregular : ∀ t ∈ I.openSet, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t := by
    intro t ht
    exact (hgood (by simpa [I, Real.ball_eq_Ioo] using ht)).2
  have ht : ∀ t ∈ I.openSet, U.time (η t) = t := by
    intro t ht
    have he := Γ.time_eq_initial_add hcurve ht₀ t ht
    rw [htime] at he
    linarith
  let ξ := Motion.ofIntegralCurveOn (Γ := Γ) (I := I) η hcurve ht hregular
  refine ⟨I, ξ, ⟨t₀, ht₀⟩, rfl, rfl, ?_⟩
  filter_upwards [I.openSet.isOpen.mem_nhds ht₀] with t ht
  exact I.extend_apply ξ.curve ⟨t, ht⟩

/-- The germ certificate for local existence is equivalent to the paper's
clock-normalized C¹ motion formulation. No field regularity is assumed. -/
theorem hasLocalExistence_iff (Γ : EvolutionField U) :
    Γ.HasLocalExistence ↔ ∀ z₀ : U.Point,
      ∃ (I : TimeInterval) (η : Γ.Motion I) (t : I.Point), η.curve t = z₀ := by
  constructor
  · intro h
    let := h
    exact Γ.exists_motion_through
  · intro h
    refine ⟨fun s₀ z₀ => ?_⟩
    obtain ⟨I, η, t, ht⟩ := h z₀
    let c := t.val - s₀
    have he : s₀ + c = t.val := by dsimp [c]; ring
    refine ⟨I.extend η.curve ∘ (· + c), ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, he, I.extend_apply]
      exact ht
    · have hc := (η.extend_isMIntegralCurveAt t).comp_add c
      convert hc using 1
      dsimp [c]
      ring
    · have hr := η.extend_contMDiffAt t
      rw [← he] at hr
      exact hr.comp s₀ (contDiffAt_id.add contDiffAt_const).contMDiffAt

/-- Local uniqueness is exactly local agreement of normalized classical motions
having the same state. The clock forces their meeting times to agree. -/
theorem hasLocalUniqueness_iff (Γ : EvolutionField U) :
    Γ.HasLocalUniqueness ↔
      ∀ (I J : TimeInterval) (η : Γ.Motion I) (ξ : Γ.Motion J)
        (t : I.Point) (s : J.Point), η.curve t = ξ.curve s →
        I.extend η.curve =ᶠ[nhds t.val] J.extend ξ.curve := by
  constructor
  · intro h I J η ξ t s he
    let := h
    have hts : t.val = s.val := by rw [← η.time_eq t, ← ξ.time_eq s, he]
    apply Γ.local_integralCurve_unique (η.extend_isMIntegralCurveAt t)
      (hts.symm ▸ ξ.extend_isMIntegralCurveAt s)
    · calc
        I.extend η.curve t.val = η.curve t := I.extend_apply _ t
        _ = ξ.curve s := he
        _ = J.extend ξ.curve t.val := by rw [hts, J.extend_apply]
    · exact η.extend_contMDiffAt t
    · exact hts.symm ▸ ξ.extend_contMDiffAt s
  · intro h
    refine ⟨?_⟩
    intro s₀ η ξ hη hξ he hrη hrξ
    let t₀ := U.time (η s₀)
    let c := s₀ - t₀
    have hc : t₀ + c = s₀ := by dsimp [c]; ring
    have hη' : IsMIntegralCurveAt (η ∘ (· + c)) Γ.toFun t₀ := by
      convert hη.comp_add c using 1
      dsimp [c]
      ring
    have hξ' : IsMIntegralCurveAt (ξ ∘ (· + c)) Γ.toFun t₀ := by
      convert hξ.comp_add c using 1
      dsimp [c]
      ring
    have hrη' : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 (η ∘ (· + c)) t₀ := by
      rw [← hc] at hrη
      exact hrη.comp t₀ (contDiffAt_id.add contDiffAt_const).contMDiffAt
    have hrξ' : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 (ξ ∘ (· + c)) t₀ := by
      rw [← hc] at hrξ
      exact hrξ.comp t₀ (contDiffAt_id.add contDiffAt_const).contMDiffAt
    obtain ⟨I, α, t, ht, hα, hgα⟩ := Γ.exists_motion_of_integralCurveAt
      (by simp only [Function.comp_apply, hc]; rfl) hη' hrη'
    obtain ⟨J, β, u, hu, hβ, hgβ⟩ := Γ.exists_motion_of_integralCurveAt
      (by simp only [Function.comp_apply, hc]; rw [← he]) hξ' hrξ'
    have hαβ : α.curve t = β.curve u := by
      rw [hα, hβ]
      simpa only [Function.comp_apply, hc] using he
    have hg : (η ∘ (· + c)) =ᶠ[nhds t₀] (ξ ∘ (· + c)) :=
      hgα.symm.trans ((ht ▸ h I J α β t u hαβ).trans hgβ)
    have hshift : Filter.Tendsto (fun s : ℝ => s - c) (nhds s₀) (nhds t₀) := by
      have hzero : s₀ - c = t₀ := by dsimp [c]; ring
      have hcont : ContinuousAt (fun s : ℝ => s - c) s₀ :=
        (continuous_id.sub continuous_const).continuousAt
      change Filter.Tendsto (fun s : ℝ => s - c) (nhds s₀) (nhds (s₀ - c)) at hcont
      rwa [hzero] at hcont
    have hh := hg.comp_tendsto hshift
    filter_upwards [hh] with s hs
    simpa only [Function.comp_apply, sub_add_cancel] using hs

end EvolutionField

namespace EvolutionModel.Motion

variable {E : EvolutionModel} {I J : TimeInterval}

/-- A model motion satisfies the local integral-curve equation. -/
theorem extend_isMIntegralCurveAt (η : E.Motion I) (t : I.Point) :
    IsMIntegralCurveAt (I.extend η.curve) E.field.toFun (t : ℝ) :=
  η.toFieldMotion.extend_isMIntegralCurveAt t

/-- A model motion satisfies the integral-curve equation on its interval. -/
theorem extend_isMIntegralCurveOn (η : E.Motion I) :
    IsMIntegralCurveOn (I.extend η.curve) E.field.toFun I.openSet :=
  η.toFieldMotion.extend_isMIntegralCurveOn

/-- A model motion has a C¹ germ at each admitted time. -/
theorem extend_contMDiffAt (η : E.Motion I) (t : I.Point) :
    ContMDiffAt 𝓘(ℝ, ℝ) E.stateSpace.extendedModel 1 (I.extend η.curve) (t : ℝ) :=
  η.toFieldMotion.extend_contMDiffAt t

/-- C¹ regularity of the field gives C² regularity of its motions. -/
theorem contMDiff_two (η : E.Motion I) [E.field.IsC1] :
    ContMDiff 𝓘(ℝ, ℝ) E.stateSpace.extendedModel 2 η.curve := by
  intro t
  exact (I.contMDiffAt_extend_iff η.curve t).mp
    (integralCurve_contMDiffAt_two E.field.regular (η.extend_isMIntegralCurveAt t))

/-- Restrict a classical normalized integral curve to a model motion. -/
def ofIntegralCurveOn (η : ℝ → E.domain.Point)
    (hη : IsMIntegralCurveOn η E.field.toFun I.openSet)
    (htime : ∀ t ∈ I.openSet, E.domain.time (η t) = t)
    (hregular : ∀ t ∈ I.openSet,
      ContMDiffAt 𝓘(ℝ, ℝ) E.stateSpace.extendedModel 1 η t) : E.Motion I :=
  ofFieldMotion (EvolutionField.Motion.ofIntegralCurveOn η hη htime hregular)

/-- Motions that pass through one admitted state coincide wherever both are defined. -/
theorem eq_on_overlap (η : E.Motion I) (ξ : E.Motion J)
    {t₀ : ℝ} (hI₀ : t₀ ∈ I.openSet) (hJ₀ : t₀ ∈ J.openSet)
    (h₀ : η.curve ⟨t₀, hI₀⟩ = ξ.curve ⟨t₀, hJ₀⟩)
    (t : ℝ) (hI : t ∈ I.openSet) (hJ : t ∈ J.openSet) :
    η.curve ⟨t, hI⟩ = ξ.curve ⟨t, hJ⟩ := by
  let K : TimeInterval := ⟨I.openSet ⊓ J.openSet,
    ⟨t₀, hI₀, hJ₀⟩, I.ordConnected.inter J.ordConnected⟩
  have he := E.field.integralCurve_unique_interval K ⟨hI₀, hJ₀⟩
    (η.extend_isMIntegralCurveOn.mono Set.inter_subset_left)
    (ξ.extend_isMIntegralCurveOn.mono Set.inter_subset_right)
    (by
      change I.extend η.curve (⟨t₀, hI₀⟩ : I.Point) =
        J.extend ξ.curve (⟨t₀, hJ₀⟩ : J.Point)
      rw [TimeInterval.extend_apply, TimeInterval.extend_apply]
      exact h₀)
    (fun t ht => η.extend_contMDiffAt ⟨t, ht.1⟩)
    (fun t ht => ξ.extend_contMDiffAt ⟨t, ht.2⟩)
  have ht := he (show t ∈ K.openSet from ⟨hI, hJ⟩)
  change I.extend η.curve (⟨t, hI⟩ : I.Point) =
    J.extend ξ.curve (⟨t, hJ⟩ : J.Point) at ht
  rw [TimeInterval.extend_apply, TimeInterval.extend_apply] at ht
  exact ht

/-- On a fixed interval, one common state determines a motion. -/
theorem eq_of_state_eq (η ξ : E.Motion I) (t₀ : I.Point)
    (h₀ : η.curve t₀ = ξ.curve t₀) : η = ξ := by
  apply ext
  intro t
  exact η.eq_on_overlap ξ t₀.property t₀.property h₀ t t.property t.property

end EvolutionModel.Motion

namespace EvolutionModel

/-- Every admitted state lies on a motion defined near its recorded physical time. -/
theorem exists_motion_through (E : EvolutionModel) (z₀ : E.domain.Point) :
    ∃ (I : TimeInterval) (η : E.Motion I) (t₀ : I.Point), η.curve t₀ = z₀ := by
  obtain ⟨I, η, t₀, hη⟩ := E.field.exists_motion_through z₀
  exact ⟨I, Motion.ofFieldMotion η, t₀, hη⟩

end EvolutionModel

end AOCM
