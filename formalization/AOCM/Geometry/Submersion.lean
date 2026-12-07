/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.Implicit

/-!
# Submersion normal forms and zero slices

An actual smooth local inverse supplies the submersion normal form.
Its zero slice carries a genuine open partial homeomorphism, with both
continuity and inverse identities proved on the actual chart domains.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

section Slice
variable {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace F] [Zero F]
  (e : OpenPartialHomeomorph X (E × F)) (f : X → F)
  (he : ∀ x ∈ e.source, (e x).2 = f x) (q₀ : {x // f x = 0})

/-- Totalized inverse of the zero slice, with its values asserted on the actual target. -/
def levelSliceInverse (u : E) : {x // f x = 0} := by
  classical
  exact if hu : (u, (0 : F)) ∈ e.target then
    ⟨e.symm (u, 0), by
      have h := he (e.symm (u, 0)) (e.map_target hu)
      rw [e.right_inv hu] at h
      exact h.symm⟩
  else q₀

theorem levelSliceInverse_val {u : E} (hu : (u, (0 : F)) ∈ e.target) :
    (levelSliceInverse e f he q₀ u).val = e.symm (u, 0) := by
  simp only [levelSliceInverse, dite_eq_left hu]

/-- A normal chart restricts to an actual chart on its zero-level subtype. -/
def levelSliceChart : OpenPartialHomeomorph {x // f x = 0} E where
  toFun q := (e q.val).1
  invFun := levelSliceInverse e f he q₀
  source := Subtype.val ⁻¹' e.source
  target := (fun u => (u, (0 : F))) ⁻¹' e.target
  map_source' := by
    intro q hq
    have hz : (e q.val).2 = 0 := (he q.val hq).trans q.property
    have ha : ((e q.val).1, (0 : F)) = e q.val := Prod.ext rfl hz.symm
    change ((e q.val).1, (0 : F)) ∈ e.target
    rw [ha]
    exact e.map_source hq
  map_target' := by
    intro u hu
    change (levelSliceInverse e f he q₀ u).val ∈ e.source
    rw [levelSliceInverse_val e f he q₀ hu]
    exact e.map_target hu
  left_inv' := by
    intro q hq
    have hz : (e q.val).2 = 0 := (he q.val hq).trans q.property
    have ha : ((e q.val).1, (0 : F)) = e q.val := Prod.ext rfl hz.symm
    apply Subtype.ext
    rw [levelSliceInverse_val e f he q₀ (ha ▸ e.map_source hq), ha, e.left_inv hq]
  right_inv' := by
    intro u hu
    rw [levelSliceInverse_val e f he q₀ hu, e.right_inv hu]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun := (continuous_fst.comp_continuousOn e.continuousOn).comp
    continuous_subtype_val.continuousOn (fun _ => id)
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ => id)).congr
    intro u hu
    exact levelSliceInverse_val e f he q₀ hu

theorem levelSliceChart_apply (q : {x // f x = 0}) :
    levelSliceChart e f he q₀ q = (e q.val).1 := rfl

theorem levelSliceChart_symm_val {u : E}
    (hu : u ∈ (levelSliceChart e f he q₀).target) :
    ((levelSliceChart e f he q₀).symm u).val = e.symm (u, 0) :=
  levelSliceInverse_val e f he q₀ hu

end Slice

section NormalForm
variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The actual submersion normal form, with the constraint as its last coordinate. -/
theorem exists_normal_partial {f : V → F} {s : Set V} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {a : V} (ha : a ∈ s)
    (hd : Function.Surjective (fderiv ℝ f a))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + Module.finrank ℝ F) :
    ∃ p : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E × F) V (E × F) ∞,
      a ∈ p.source ∧ ∀ x ∈ p.source, (p x).2 = f x := by
  let A := fderiv ℝ f a
  have htop : A.range = ⊤ := LinearMap.range_eq_top.mpr hd
  have hker : Module.finrank ℝ A.ker = Module.finrank ℝ E := by
    have hh := A.toLinearMap.finrank_range_add_finrank_ker
    rw [htop, finrank_top] at hh
    omega
  let K : A.ker ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hker
  let L : (F × A.ker) ≃L[ℝ] (E × F) :=
    (ContinuousLinearEquiv.prodComm ℝ F A.ker).trans
      (K.prodCongr (ContinuousLinearEquiv.refl ℝ F))
  have hstrict : HasStrictFDerivAt f A a :=
    ((hf a ha).contDiffAt (hs.mem_nhds ha)).hasStrictFDerivAt (by simp)
  let hc := A.ker_closedComplemented_of_finiteDimensional_range
  let D : ImplicitFunctionData ℝ V F A.ker := {
    leftFun := f
    leftDeriv := A
    rightFun := fun x => Classical.choose hc (x - a)
    rightDeriv := Classical.choose hc
    pt := a
    hasStrictFDerivAt_leftFun := hstrict
    hasStrictFDerivAt_rightFun :=
      (Classical.choose hc).hasStrictFDerivAt.comp a ((hasStrictFDerivAt_id a).sub_const a)
    range_leftDeriv := htop
    range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hc)
    isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hc) }
  let H := L ∘ D.prodFun
  have hproj : ContDiff ℝ ∞ D.rightFun :=
    (Classical.choose hc).contDiff.comp (contDiff_id.sub contDiff_const)
  have hprod : D.prodFun = fun x => (f x, D.rightFun x) :=
    funext D.prodFun_apply
  have hH : ContDiffOn ℝ ∞ H s := by
    rw [show H = L ∘ (fun x => (f x, D.rightFun x)) from congrArg (L ∘ ·) hprod]
    exact L.contDiff.comp_contDiffOn (hf.prodMk hproj.contDiffOn)
  have hder := L.hasFDerivAt.comp a D.hasStrictFDerivAt.hasFDerivAt
  have hbij : Function.Bijective (fderiv ℝ H a) := by
    rw [hder.fderiv]
    exact L.bijective.comp
      (A.equivProdOfSurjectiveOfIsCompl D.rightDeriv D.range_leftDeriv
        D.range_rightDeriv D.isCompl_ker).bijective
  have hlocal := localDiffeomorph_of_bijective_fderiv_at hs hH ha hbij
  let p := hlocal.localInverse.symm
  have hp : a ∈ p.source := hlocal.localInverse_mem_target
  have heq : Set.EqOn H p p.source := by
    intro x hx
    have h := hlocal.localInverse_right_inv (p.toPartialEquiv.map_source hx)
    change H (p.invFun (p x)) = p x at h
    rwa [p.left_inv' hx] at h
  refine ⟨p, hp, ?_⟩
  intro x hx
  rw [← heq hx]
  dsimp only [H, Function.comp_apply]
  rw [ImplicitFunctionData.prodFun_apply]
  rfl
end NormalForm

end AOCM
