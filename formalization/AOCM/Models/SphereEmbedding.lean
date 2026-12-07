/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.LevelSet
public import AOCM.Models.Euclidean
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The standard sphere as a smooth embedded manifold

The sphere retains mathlib's stereographic atlas. Ambient normal charts for
its regular radial equation restrict to charts compatible with that atlas.
Their actual normal form proves that the original inclusion is a smooth
embedding in every finite dimension.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Set
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.SphereGeometry

/-- On an open domain, smooth ambient coordinates give a smooth sphere-valued map. -/
theorem contMDiffOn_of_coe {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (f : V → Metric.sphere (0 : E) 1) {s : Set V} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x => (f x).val) s) :
    ContMDiffOn 𝓘(ℝ, V) (𝓡 n) ∞ f s := by
  let U : TopologicalSpace.Opens V := ⟨s, hs⟩
  have h : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x : U => (f x.val).val) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr ((hf x.val x.property).contMDiffAt (hs.mem_nhds x.property))
  have h' : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ (fun x : U => f x.val) := by
    convert! h.codRestrict_sphere (fun x => (f x.val).property) using 1
  intro x hx
  exact (contMDiffAt_subtype_iff.mp (h' ⟨x, hx⟩)).contMDiffWithinAt

/-- The unit-sphere inclusion is a smooth embedding for its original stereographic atlas. -/
theorem unit_sphere_inclusion_embedding (n : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) := by
  classical
  let V := EuclideanSpace ℝ (Fin (n + 1))
  let E := EuclideanSpace ℝ (Fin n)
  let : Fact (Module.finrank ℝ V = n + 1) := ⟨by simp [V]⟩
  let Q : ConfigurationManifold := {
    dim := n
    Carrier := Metric.sphere (0 : V) 1
    topology := inferInstance
    chartedSpace := inferInstance
    smooth := inferInstance
    hausdorff := inferInstance
    secondCountable := inferInstance
    nonempty := ⟨⟨EuclideanSpace.single (0 : Fin (n + 1)) 1, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact (PiLp.norm_single 2 (fun _ : Fin (n + 1) => ℝ) 0 1).trans (by norm_num)⟩⟩ }
  let M := Examples.cartesian (n + 1)
  let f : V → ℝ := fun x => (1 / 2 : ℝ) * (‖x‖ ^ 2 - 1)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  have hz : Metric.sphere (0 : V) 1 = {x | f x = 0} := by
    ext x
    simp only [Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
    dsimp [f]
    constructor
    · intro h
      rw [h]
      norm_num
    · intro h
      nlinarith [norm_nonneg x]
  let h : Q.Carrier ≃ₜ {x // f x = 0} := Homeomorph.setCongr hz
  have hdim : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ V := by simp [E, V]
  let L : (E × ℝ) ≃L[ℝ] M.ModelSpace := ContinuousLinearEquiv.ofFinrankEq hdim
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := ℝ)
  intro q
  have hqnorm : ‖q.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using q.property
  have hdf : fderiv ℝ f q.val = innerSL ℝ q.val := by
    have hd := ((hasStrictFDerivAt_norm_sq q.val).hasFDerivAt.sub_const 1).const_smul (1 / 2 : ℝ)
    change fderiv ℝ ((1 / 2 : ℝ) • fun x : V => ‖x‖ ^ 2 - 1) q.val = _
    rw [hd.fderiv]
    ext w
    norm_num [smul_apply, smul_eq_mul]
    ring
  have hsurj : Function.Surjective (fderiv ℝ f q.val) := by
    rw [hdf]
    intro a
    refine ⟨a • q.val, ?_⟩
    change inner ℝ q.val (a • q.val) = a
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hqnorm]
    ring
  obtain ⟨p, hp, heq⟩ := exists_normal_partial (E := E) (F := ℝ) isOpen_univ
    hf.contDiffOn (mem_univ q.val) hsurj (by simpa using hdim.symm)
  let c : LevelNormalChart M E ℝ f :=
    ⟨p.toOpenPartialHomeomorph, p.contMDiffOn, p.symm.contMDiffOn, heq⟩
  let d := (c.slice (h q)).lift_openEmbedding h.symm.isOpenEmbedding
  let e := c.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hd_apply (r : Q.Carrier) : d r = (c.chart r.val).1 := by
    have hh := (c.slice (h q)).lift_openEmbedding_apply h.symm.isOpenEmbedding (x := h r)
    rw [h.symm_apply_apply] at hh
    exact hh
  have hdsource (r : Q.Carrier) : r ∈ d.source ↔ r.val ∈ c.chart.source := by
    constructor
    · rintro ⟨r', hr', rfl⟩
      exact hr'
    · intro hr
      exact ⟨h r, hr, h.symm_apply_apply r⟩
  have hd : ContMDiffOn Q.model 𝓘(ℝ, E) ∞ d d.source := by
    intro r hr
    have hc := (c.smooth r.val ((hdsource r).mp hr)).contMDiffAt
      (c.chart.open_source.mem_nhds ((hdsource r).mp hr))
    have hcoe : ContMDiffAt Q.model 𝓘(ℝ, V) ∞ (Subtype.val : Q.Carrier → V) r :=
      contMDiff_coe_sphere r
    have hraw : ContMDiffAt Q.model 𝓘(ℝ, E) ∞ (fun r : Q.Carrier => (c.chart r.val).1) r :=
      ((ContinuousLinearMap.fst ℝ E ℝ).contMDiff (n := ∞) _).comp r (hc.comp r hcoe)
    exact (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall hd_apply)).contMDiffWithinAt
  have hd_inv (u : E) (hu : u ∈ d.target) :
      (d.symm u).val = c.chart.symm (u, 0) := by
    exact c.slice_symm_val (h q) hu
  have hi : ContMDiffOn 𝓘(ℝ, E) Q.model ∞ d.symm d.target := by
    apply contMDiffOn_of_coe d.symm d.open_target
    intro u hu
    have hc := (c.smooth_symm (u, 0) hu).contMDiffAt (c.chart.open_target.mem_nhds hu)
    have hraw : ContMDiffAt 𝓘(ℝ, E) M.model ∞ (fun u : E => c.chart.symm (u, 0)) u :=
      hc.comp u ((ContinuousLinearMap.inl ℝ E ℝ).contMDiff (n := ∞) u)
    have he : (fun u : E => (d.symm u).val) =ᶠ[𝓝 u] fun u => c.chart.symm (u, 0) := by
      filter_upwards [d.open_target.mem_nhds hu] with v hv
      exact hd_inv v hv
    exact (hraw.congr_of_eventuallyEq he).contMDiffWithinAt
  have hes : e.source = c.chart.source := by simp [e]
  have he : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e e.source := by
    rw [hes]
    exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn c.smooth
  have hei : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e.symm e.target := by
    intro y hy
    have hc : L.symm y ∈ c.chart.target := hy.2
    exact ((c.smooth_symm _ hc).contMDiffAt (c.chart.open_target.mem_nhds hc)).comp y
      (L.symm.toContinuousLinearMap.contMDiff y) |>.contMDiffWithinAt
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts L d e
    ((hdsource q).mpr hp) (by rw [hes]; exact hp)
    (configurationChart_mem_maximalAtlas (M := Q) d hd hi)
    (configurationChart_mem_maximalAtlas (M := M) e he hei)
  · intro r hr
    rw [hes]
    exact (hdsource r).mp hr
  · intro u hu
    have hu' : u ∈ d.target := by
      rw [OpenPartialHomeomorph.extend_target] at hu
      exact hu.1
    change L (c.chart (d.symm u).val) = L (u, 0)
    rw [hd_inv u hu', c.chart.right_inv hu']

end AOCM.SphereGeometry
