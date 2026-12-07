/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.Basic
public import AOCM.Evolution.CurveRegularity
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Topology.Connected.Clopen

/-!
# Local existence, uniqueness, and the clock identity

These results depend on the common evolution field, not on a configuration
projection, a force law, or a Hamiltonian model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.EvolutionField

variable {S : StateManifold} {U : StateDomain S}

/-- C¹ fields satisfy the local existence and uniqueness hypotheses. -/
instance locallyWellPosed_of_isC1 (Γ : EvolutionField U) [Γ.IsC1] :
    Γ.LocallyWellPosed where
  exists_curve s₀ z₀ := by
    obtain ⟨η, hη₀, hη⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless s₀
      (Γ.regular.contMDiffAt (x := z₀))
    exact ⟨η, hη₀, hη, integralCurve_contMDiffAt_one Γ.continuous hη⟩
  eq_near h₁ h₂ h₀ _ _ := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    Γ.regular.contMDiffAt h₁ h₂ h₀

/-- The C¹ sufficient criterion, stated independently of the instance mechanism. -/
theorem locallyWellPosed_of_contMDiff (Γ : EvolutionField U)
    (hΓ : ContMDiff S.extendedModel S.extendedModel.tangent 1
      (fun z => (⟨z, Γ.toFun z⟩ : TangentBundle S.extendedModel U.Point))) :
    Γ.LocallyWellPosed := by
  let : Γ.IsC1 := ⟨hΓ⟩
  infer_instance

/-- Local existence may be supplied without differentiability of the field. -/
theorem exists_local_integralCurve (Γ : EvolutionField U) [Γ.HasLocalExistence]
    (s₀ : ℝ) (z₀ : U.Point) :
    ∃ η : ℝ → U.Point, η s₀ = z₀ ∧ IsMIntegralCurveAt η Γ.toFun s₀ := by
  obtain ⟨η, hη₀, hη, _⟩ := HasLocalExistence.exists_curve (Γ := Γ) s₀ z₀
  exact ⟨η, hη₀, hη⟩

/-- Local existence supplies a classical C¹ solution germ without ambient field continuity. -/
theorem exists_local_c1_integralCurve (Γ : EvolutionField U) [Γ.HasLocalExistence]
    (s₀ : ℝ) (z₀ : U.Point) :
    ∃ η : ℝ → U.Point, η s₀ = z₀ ∧ IsMIntegralCurveAt η Γ.toFun s₀ ∧
      ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η s₀ :=
  HasLocalExistence.exists_curve s₀ z₀

/-- Two local state evolutions with the same initial state agree near that time. -/
theorem local_integralCurve_unique (Γ : EvolutionField U) [Γ.HasLocalUniqueness] {s₀ : ℝ}
    {η₁ η₂ : ℝ → U.Point} (h₁ : IsMIntegralCurveAt η₁ Γ.toFun s₀)
    (h₂ : IsMIntegralCurveAt η₂ Γ.toFun s₀) (h₀ : η₁ s₀ = η₂ s₀)
    (hr₁ : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₁ s₀)
    (hr₂ : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₂ s₀) :
    η₁ =ᶠ[nhds s₀] η₂ := HasLocalUniqueness.eq_near h₁ h₂ h₀ hr₁ hr₂

/-- Integral curves agree on an arbitrary common open interval if they meet once. -/
theorem integralCurve_unique_interval (X : EvolutionField U) [X.HasLocalUniqueness]
    (I : TimeInterval) {η ξ : ℝ → U.Point} {t₀ : ℝ} (ht₀ : t₀ ∈ I.openSet)
    (hη : IsMIntegralCurveOn η X.toFun I.openSet)
    (hξ : IsMIntegralCurveOn ξ X.toFun I.openSet) (h₀ : η t₀ = ξ t₀)
    (hrη : ∀ t ∈ I.openSet, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t)
    (hrξ : ∀ t ∈ I.openSet, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 ξ t) :
    Set.EqOn η ξ I.openSet := by
  let : PreconnectedSpace I.Point :=
    isPreconnected_iff_preconnectedSpace.mp I.ordConnected.isPreconnected
  have hc : IsClosed {t : I.Point | η t = ξ t} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hη.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp hξ.continuousOn)
  have ho : IsOpen {t : I.Point | η t = ξ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have he := X.local_integralCurve_unique
      (hη.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property))
      (hξ.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property)) ht
      (hrη t t.property) (hrξ t t.property)
    exact he.comp_tendsto continuous_subtype_val.continuousAt
  have hall := IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨t₀, ht₀⟩, h₀⟩
  intro t ht
  have hh : (⟨t, ht⟩ : I.Point) ∈ {s : I.Point | η s = ξ s} := by rw [hall]; trivial
  exact hh

/-- Uniqueness on a common open interval, not merely at the initial point. -/
theorem integralCurve_unique_on (Γ : EvolutionField U) [Γ.HasLocalUniqueness] {a b s₀ : ℝ}
    {η₁ η₂ : ℝ → U.Point} (hs₀ : s₀ ∈ Set.Ioo a b)
    (h₁ : IsMIntegralCurveOn η₁ Γ.toFun (Set.Ioo a b))
    (h₂ : IsMIntegralCurveOn η₂ Γ.toFun (Set.Ioo a b))
    (h₀ : η₁ s₀ = η₂ s₀)
    (hr₁ : ∀ t ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₁ t)
    (hr₂ : ∀ t ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₂ t) :
    Set.EqOn η₁ η₂ (Set.Ioo a b) :=
  Γ.integralCurve_unique_interval
    ⟨⟨Set.Ioo a b, isOpen_Ioo⟩, ⟨s₀, hs₀⟩, Set.ordConnected_Ioo⟩ hs₀ h₁ h₂ h₀ hr₁ hr₂

set_option backward.isDefEq.respectTransparency false in
/-- The time projection of a local integral curve has derivative one. -/
theorem time_hasDerivAt (Γ : EvolutionField U) {s₀ : ℝ} {η : ℝ → U.Point}
    (hη : IsMIntegralCurveAt η Γ.toFun s₀) :
    HasDerivAt (fun s => U.time (η s)) 1 s₀ := by
  have ht := U.time_smooth.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := (ht (η s₀)).hasMFDerivAt.comp s₀ hη.hasMFDerivAt
  have hf : HasFDerivAt (fun s => U.time (η s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) s₀ := by
    convert! hcomp.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro r
    change r • (1 : ℝ) = mfderiv S.extendedModel 𝓘(ℝ, ℝ) U.time (η s₀)
      (r • Γ.toFun (η s₀))
    rw [map_smul, Γ.time_component]
  simpa using hf.hasDerivAt

/-- The normalized time component makes the curve parameter elapsed time.
Its parameter differs from recorded time by a constant. -/
theorem time_eq_initial_add (Γ : EvolutionField U) {a b s₀ : ℝ}
    {η : ℝ → U.Point} (hη : IsMIntegralCurveOn η Γ.toFun (Set.Ioo a b))
    (hs₀ : s₀ ∈ Set.Ioo a b) :
    ∀ s ∈ Set.Ioo a b, U.time (η s) = U.time (η s₀) + (s - s₀) := by
  have hf : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun r => U.time (η r)) 1 s :=
    fun s hs => Γ.time_hasDerivAt (hη.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs))
  have hg : ∀ s, HasDerivAt (fun r => U.time (η s₀) + (r - s₀)) 1 s :=
    fun s => ((hasDerivAt_id s).sub_const s₀).const_add _
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv.trans (hg s).deriv.symm) hs₀ (by simp)

/-- All local state integral curves determine the evolution field. -/
theorem eq_of_same_local_integralCurves (Γ₁ Γ₂ : EvolutionField U) [Γ₁.HasLocalExistence]
    (h : ∀ (η : ℝ → U.Point) (s : ℝ),
      IsMIntegralCurveAt η Γ₁.toFun s ↔ IsMIntegralCurveAt η Γ₂.toFun s) :
    Γ₁.toFun = Γ₂.toFun := by
  funext z
  obtain ⟨η, hη₀, hη⟩ := Γ₁.exists_local_integralCurve 0 z
  subst z
  have hη₂ := (h η 0).mp hη
  have heq := hasMFDerivAt_unique hη.hasMFDerivAt hη₂.hasMFDerivAt
  have heq₁ := congrArg (fun f => f (1 : ℝ)) heq
  change (1 : ℝ) • Γ₁.toFun (η 0) = (1 : ℝ) • Γ₂.toFun (η 0) at heq₁
  simpa only [one_smul] using heq₁

end AOCM.EvolutionField
