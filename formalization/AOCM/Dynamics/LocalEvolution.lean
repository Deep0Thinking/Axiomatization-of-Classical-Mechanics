/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Local evolution under the second-order hypothesis

These results support the configuration-motion specialization of `thm:local`.
The general evolution theory is in `AOCM.Evolution.LocalEvolution` and
`AOCM.Evolution.MaximalMotion`. Configuration reconstruction and maximal extension
are supplied here by `MotionLifting`, `LocalMotion` and `MaximalMotion`.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- A C¹ second-order law admits a local integral curve through each state. -/
theorem exists_local_integralCurve (Γ : SecondOrderField D) (s₀ : ℝ) (z₀ : D.Point) :
    ∃ η : ℝ → D.Point, η s₀ = z₀ ∧ IsMIntegralCurveAt η Γ.toFun s₀ := by
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless s₀
    (Γ.regular.contMDiffAt (x := z₀))

/-- Two local state evolutions with the same initial state agree near that time. -/
theorem local_integralCurve_unique (Γ : SecondOrderField D) {s₀ : ℝ}
    {η₁ η₂ : ℝ → D.Point} (h₁ : IsMIntegralCurveAt η₁ Γ.toFun s₀)
    (h₂ : IsMIntegralCurveAt η₂ Γ.toFun s₀) (h₀ : η₁ s₀ = η₂ s₀) :
    η₁ =ᶠ[nhds s₀] η₂ := by
  exact isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    Γ.regular.contMDiffAt h₁ h₂ h₀

/-- Uniqueness on a common open interval, not merely at the initial point. -/
theorem integralCurve_unique_on (Γ : SecondOrderField D) {a b s₀ : ℝ}
    {η₁ η₂ : ℝ → D.Point} (hs₀ : s₀ ∈ Set.Ioo a b)
    (h₁ : IsMIntegralCurveOn η₁ Γ.toFun (Set.Ioo a b))
    (h₂ : IsMIntegralCurveOn η₂ Γ.toFun (Set.Ioo a b))
    (h₀ : η₁ s₀ = η₂ s₀) : Set.EqOn η₁ η₂ (Set.Ioo a b) := by
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    hs₀ Γ.regular h₁ h₂ h₀

set_option backward.isDefEq.respectTransparency false in
/-- The time projection of a local integral curve has derivative one. -/
theorem time_hasDerivAt (Γ : SecondOrderField D) {s₀ : ℝ} {η : ℝ → D.Point}
    (hη : IsMIntegralCurveAt η Γ.toFun s₀) :
    HasDerivAt (fun s => D.time (η s)) 1 s₀ := by
  have ht := D.time_smooth.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := (ht (η s₀)).hasMFDerivAt.comp s₀ hη.hasMFDerivAt
  have hf : HasFDerivAt (fun s => D.time (η s))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) s₀ := by
    convert! hcomp.hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro r
    change r • (1 : ℝ) = mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time (η s₀)
      (r • Γ.toFun (η s₀))
    rw [map_smul, Γ.time_component]
  simpa using hf.hasDerivAt

/-- The normalized time component makes the curve parameter elapsed time.
This is the clock identity used in the configuration-motion specialization of `thm:local`. -/
theorem time_eq_initial_add (Γ : SecondOrderField D) {a b s₀ : ℝ}
    {η : ℝ → D.Point} (hη : IsMIntegralCurveOn η Γ.toFun (Set.Ioo a b))
    (hs₀ : s₀ ∈ Set.Ioo a b) :
    ∀ s ∈ Set.Ioo a b, D.time (η s) = D.time (η s₀) + (s - s₀) := by
  have hf : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun r => D.time (η r)) 1 s :=
    fun s hs => Γ.time_hasDerivAt (hη.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs))
  have hg : ∀ s, HasDerivAt (fun r => D.time (η s₀) + (r - s₀)) 1 s :=
    fun s => ((hasDerivAt_id s).sub_const s₀).const_add _
  exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
    (fun s hs => (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s hs).deriv.trans (hg s).deriv.symm) hs₀ (by simp)

/-- All local state integral curves determine the field. This is a supporting
identification lemma for second-order fields. The paper's `prop:motion-family` uses
normalized motions on an arbitrary state manifold; see `EvolutionField.eq_iff_same_motions`. -/
theorem eq_of_same_local_integralCurves (Γ₁ Γ₂ : SecondOrderField D)
    (h : ∀ (η : ℝ → D.Point) (s : ℝ),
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

end AOCM.SecondOrderField
