/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local inverse and coordinate-transfer lemmas

The inverse is constructed from the inverse function theorem on an open set.
The chart-transfer criterion uses actual smooth partial inverses.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

section Inverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth map with bijective derivatives on an open set has an actual smooth local inverse there. -/
theorem localDiffeomorph_of_bijective_fderiv {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hd : ∀ x ∈ s, Function.Bijective (fderiv ℝ f x)) {x : E} (hx : x ∈ s) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have hfx := (hf x hx).contDiffAt (hs.mem_nhds hx)
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.mpr (hd x hx).1) (LinearMap.range_eq_top.mpr (hd x hx).2)
  have hA : HasFDerivAt f (A : E →L[ℝ] F) x := (hfx.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hfx.toOpenPartialHomeomorph f hA (by simp)
  let e := e₀.restrOpen s hs
  have he : (e : E → F) = f := rfl
  let p : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      intro y hy
      exact ((hf y hy.2).contDiffAt (hs.mem_nhds hy.2)).contMDiffAt.contMDiffWithinAt
    contMDiffOn_invFun := by
      intro y hy
      have hs' : e.symm y ∈ s := (e.map_target hy).2
      have hreg := (hf (e.symm y) hs').contDiffAt (hs.mem_nhds hs')
      let B := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e.symm y)) (LinearMap.ker_eq_bot.mpr (hd _ hs').1) (LinearMap.range_eq_top.mpr (hd _ hs').2)
      have hB : HasFDerivAt e (B : E →L[ℝ] F) (e.symm y) :=
        (hreg.differentiableAt (by simp)).hasFDerivAt
      exact (e.contDiffAt_symm hy hB hreg).contMDiffAt.contMDiffWithinAt }
  exact p.isLocalDiffeomorphAt _ _ _
    ⟨hfx.mem_toOpenPartialHomeomorph_source hA (by simp), hx⟩
end Inverse

section Triangular
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A linear map preserving its first two components is bijective exactly when its vertical block is. -/
theorem triangular_bijective_iff (A : (E × (F × G)) →L[ℝ] E × (F × H))
    (B : G →L[ℝ] H) (h₁ : ∀ u, (A u).1 = u.1) (h₂ : ∀ u, (A u).2.1 = u.2.1)
    (h₃ : ∀ v, (A (0, (0, v))).2.2 = B v) :
    Function.Bijective A ↔ Function.Bijective B := by
  have hvertical (v : G) : A (0, (0, v)) = (0, (0, B v)) :=
    Prod.ext (h₁ _) (Prod.ext (h₂ _) (h₃ _))
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · intro u v h
      have hh := hA.1 (show A (0, (0, u)) = A (0, (0, v)) by rw [hvertical, hvertical, h])
      exact congrArg (fun w => w.2.2) hh
    · intro w
      obtain ⟨u, hu⟩ := hA.2 (0, (0, w))
      have hfirst : u.1 = 0 := (h₁ u).symm.trans (congrArg Prod.fst hu)
      have hsecond : u.2.1 = 0 := (h₂ u).symm.trans (congrArg (fun z => z.2.1) hu)
      refine ⟨u.2.2, ?_⟩
      have hu' : u = (0, (0, u.2.2)) := Prod.ext hfirst (Prod.ext hsecond rfl)
      exact (h₃ _).symm.trans
        ((congrArg (fun z => (A z).2.2) hu'.symm).trans (congrArg (fun z => z.2.2) hu))
  · intro hB
    refine ⟨?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro u hu
      have hfirst : u.1 = 0 := (h₁ u).symm.trans (congrArg Prod.fst hu)
      have hsecond : u.2.1 = 0 := (h₂ u).symm.trans (congrArg (fun z => z.2.1) hu)
      have hu' : u = (0, (0, u.2.2)) := Prod.ext hfirst (Prod.ext hsecond rfl)
      have hlast : B u.2.2 = 0 := (h₃ _).symm.trans
        ((congrArg (fun z => (A z).2.2) hu'.symm).trans (congrArg (fun z => z.2.2) hu))
      have hv : u.2.2 = 0 := hB.1 (hlast.trans (map_zero B).symm)
      exact Prod.ext hfirst (Prod.ext hsecond hv)
    · rintro ⟨e,f,w⟩
      obtain ⟨v, hv⟩ := hB.2 (w - (A (e, (f, 0))).2.2)
      refine ⟨(e, (f, v)), Prod.ext (h₁ _) (Prod.ext (h₂ _) ?_)⟩
      have he : (e, (f, v)) = (e, (f, 0)) + (0, (0, v)) := by simp
      rw [he, map_add, hvertical]
      change (A (e, (f, 0))).2.2 + B v = w
      rw [hv]
      abel
end Triangular
section ChartInverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM HN M N : Type*} [TopologicalSpace HM] [TopologicalSpace HN]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace HM M] [ChartedSpace HN N]
  {I : ModelWithCorners ℝ E HM} {J : ModelWithCorners ℝ F HN}

/-- Local diffeomorphism is unchanged by equality on a neighborhood. -/
theorem localDiffeomorphAt_congr {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) (heq : g =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J ∞ g x := by
  let p := hf.localInverse.symm
  have hx : x ∈ p.source := hf.localInverse_mem_target
  have hp : Set.EqOn f p p.source := by
    intro y hy
    have h := hf.localInverse_right_inv (p.toPartialEquiv.map_source hy)
    change f (p.invFun (p y)) = p y at h
    rw [p.left_inv' hy] at h
    exact h
  obtain ⟨s,hs,ho,hxs⟩ := mem_nhds_iff.mp heq
  let e := p.toOpenPartialHomeomorph.restrOpen s ho
  let r : PartialDiffeomorph I J M N ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := p.contMDiffOn.mono Set.inter_subset_left
    contMDiffOn_invFun := p.symm.contMDiffOn.mono Set.inter_subset_left }
  have hr : Set.EqOn g r r.source := fun y hy => (hs hy.2).trans (hp hy.1)
  let r' : PartialDiffeomorph I J M N ∞ := {
    toFun := g
    invFun := r.invFun
    source := r.source
    target := r.target
    map_source' := fun y hy => (hr hy).symm ▸ r.toPartialEquiv.map_source hy
    map_target' := fun _ hy => r.map_target' hy
    left_inv' := fun y hy => (congrArg r.invFun (hr hy)).trans (r.left_inv' hy)
    right_inv' := fun y hy => (hr (r.map_target' hy)).trans (r.right_inv' hy)
    open_source := r.open_source
    open_target := r.open_target
    contMDiffOn_toFun := r.contMDiffOn_toFun.congr hr
    contMDiffOn_invFun := r.contMDiffOn_invFun }
  exact r'.isLocalDiffeomorphAt _ _ _ ⟨hx, hxs⟩

/-- A smooth partial homeomorphism, packaged with its smooth inverse. -/
def smoothPartial (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn I J ∞ e e.source) (hi : ContMDiffOn J I ∞ e.symm e.target) :
    PartialDiffeomorph I J M N ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := he
  contMDiffOn_invFun := hi

/-- Smooth coordinate changes preserve and reflect the actual local-diffeomorphism property. -/
theorem localDiffeomorphAt_chart_iff
    (e : OpenPartialHomeomorph M E) (e' : OpenPartialHomeomorph N F)
    (he : ContMDiffOn I 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target)
    (he' : ContMDiffOn J 𝓘(ℝ,F) ∞ e' e'.source)
    (hi' : ContMDiffOn 𝓘(ℝ,F) J ∞ e'.symm e'.target)
    {f : M → N} {Fcoord : E → F}
    (hsource : ∀ z ∈ e.source, f z ∈ e'.source)
    (hformula : ∀ z ∈ e.source, Fcoord (e z) = e' (f z))
    {x : M} (hx : x ∈ e.source) :
    IsLocalDiffeomorphAt I J ∞ f x ↔
      IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ Fcoord (e x) := by
  let p := smoothPartial e he hi
  let q := smoothPartial e' he' hi'
  constructor
  · intro hf
    have hp := p.symm.isLocalDiffeomorphAt _ _ _ (e.map_source hx)
    have hf' : IsLocalDiffeomorphAt I J ∞ f (e.symm (e x)) := by rwa [e.left_inv hx]
    have hq := q.isLocalDiffeomorphAt _ _ _ (hsource x hx)
    have hq' : IsLocalDiffeomorphAt J 𝓘(ℝ,F) ∞ e' (f (e.symm (e x))) := by
      rw [e.left_inv hx]
      exact hq
    have hc := IsLocalDiffeomorphAt.comp 𝓘(ℝ,F) F (IsLocalDiffeomorphAt.comp J N hp hf') hq'
    apply localDiffeomorphAt_congr hc
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    change Fcoord y = e' (f (e.symm y))
    rw [← hformula (e.symm y) (e.map_target hy), e.right_inv hy]
  · intro hF
    have hp := p.isLocalDiffeomorphAt _ _ _ hx
    have hq : IsLocalDiffeomorphAt 𝓘(ℝ,F) J ∞ e'.symm (Fcoord (e x)) := by
      rw [hformula x hx]
      exact q.symm.isLocalDiffeomorphAt _ _ _ (e'.map_source (hsource x hx))
    have hc := IsLocalDiffeomorphAt.comp J N (IsLocalDiffeomorphAt.comp 𝓘(ℝ,F) F hp hF) hq
    apply localDiffeomorphAt_congr hc
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change f y = e'.symm (Fcoord (e y))
    rw [hformula y hy, e'.left_inv (hsource y hy)]
end ChartInverse


section LocalInverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- On an open smooth domain, an invertible differential at the given point
constructs an actual smooth local inverse. -/
theorem localDiffeomorph_of_bijective_fderiv_at {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    (hd : Function.Bijective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
  have hC : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hs (by simp) x hx).continuousAt (hs.mem_nhds hx)
  have he : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ∈
      Set.range (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)) :=
    hC (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, rfl⟩)
  obtain ⟨u, hu, ho, hxu⟩ := mem_nhds_iff.mp (Filter.inter_mem (hs.mem_nhds hx) he)
  apply localDiffeomorph_of_bijective_fderiv ho
    (hf.mono (fun y hy => (hu hy).1)) _ hxu
  intro y hy
  obtain ⟨B, hB⟩ := (hu hy).2
  rw [← hB]
  exact B.bijective

end LocalInverse

end AOCM
