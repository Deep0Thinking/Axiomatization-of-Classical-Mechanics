/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.StateChart
public import AOCM.Geometry.Submersion
public import Mathlib.Basic.Countable.Small
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth regular-level atlases and inclusion

Regularity constructs ambient normal charts. Their zero slices give a
smooth atlas and an actual immersion normal form for inclusion. Countable
separation permits transport to an equivalent carrier in any type universe.
No configuration manifold or embedding of the level set is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

section NormalCharts
variable (M : ConfigurationManifold) (E F : Type*)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : M.Carrier → F)

/-- A smooth ambient normal chart recording the actual constraint value. -/
structure LevelNormalChart where
  chart : OpenPartialHomeomorph M.Carrier (E × F)
  smooth : ContMDiffOn M.model 𝓘(ℝ, E × F) ∞ chart chart.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E × F) M.model ∞ chart.symm chart.target
  equation : ∀ x ∈ chart.source, (chart x).2 = f x

namespace LevelNormalChart
variable {M E F f}

def slice (c : LevelNormalChart M E F f) (q₀ : {x // f x = 0}) :
    OpenPartialHomeomorph {x // f x = 0} E :=
  levelSliceChart c.chart f c.equation q₀

theorem slice_symm_val (c : LevelNormalChart M E F f) (q₀ : {x // f x = 0})
    {u : E} (hu : u ∈ (c.slice q₀).target) :
    ((c.slice q₀).symm u).val = c.chart.symm (u, 0) :=
  levelSliceChart_symm_val c.chart f c.equation q₀ hu

/-- The slice-chart transitions are actual smooth ambient transitions restricted
to the zero slice. -/
theorem slice_transition (c d : LevelNormalChart M E F f)
    (q₀ q₁ : {x // f x = 0}) :
    ContDiffOn ℝ ∞ ((c.slice q₀).symm.trans (d.slice q₁))
      ((c.slice q₀).symm.trans (d.slice q₁)).source := by
  intro u hu
  have hu₁ : (u, (0 : F)) ∈ c.chart.target := hu.1
  have hu₂ : c.chart.symm (u, 0) ∈ d.chart.source := by
    have h : ((c.slice q₀).symm u).val ∈ d.chart.source := hu.2
    rwa [c.slice_symm_val q₀ hu.1] at h
  have hc := (c.smooth_symm (u, 0) hu₁).contMDiffAt (c.chart.open_target.mem_nhds hu₁)
  have hd := (d.smooth _ hu₂).contMDiffAt (d.chart.open_source.mem_nhds hu₂)
  let j : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  let p : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  have hcd : ContMDiffAt 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) ∞
      (d.chart ∘ c.chart.symm) (u, 0) := hd.comp (u, 0) hc
  have hinc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × F) ∞
      ((d.chart ∘ c.chart.symm) ∘ j) u := hcd.comp u (j.contMDiff (n := ∞) u)
  have hfinal : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (p ∘ ((d.chart ∘ c.chart.symm) ∘ j)) u :=
    (p.contMDiff (n := ∞) _).comp u hinc
  have hraw : ContDiffAt ℝ ∞ (fun v => (d.chart (c.chart.symm (v, 0))).1) u :=
    hfinal.contDiffAt
  have he : ((c.slice q₀).symm.trans (d.slice q₁) : E → E) =ᶠ[𝓝 u]
      (fun v => (d.chart (c.chart.symm (v, 0))).1) := by
    filter_upwards [(c.slice q₀).open_target.mem_nhds hu.1] with v hv
    change (d.chart (((c.slice q₀).symm v).val)).1 = _
    rw [c.slice_symm_val q₀ hv]
  exact (hraw.congr_of_eventuallyEq he).contDiffWithinAt

end LevelNormalChart

/-- The zero-level atlas constructed from actual ambient normal charts. -/
@[reducible] def levelChartedSpace (c : {x // f x = 0} → LevelNormalChart M E F f)
    (hsource : ∀ q, q.val ∈ (c q).chart.source) : ChartedSpace E {x // f x = 0} where
  atlas := Set.range (fun q => (c q).slice q)
  chartAt q := (c q).slice q
  mem_chart_source q := hsource q
  chart_mem_atlas q := ⟨q, rfl⟩

/-- The constructed zero-level atlas is a smooth manifold atlas. -/
theorem level_isManifold (c : {x // f x = 0} → LevelNormalChart M E F f)
    (hsource : ∀ q, q.val ∈ (c q).chart.source) :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ {x // f x = 0} _
      (levelChartedSpace M E F f c hsource) := by
  let := levelChartedSpace M E F f c hsource
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q, rfl⟩ ⟨r, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ] using
    (c q).slice_transition (c r) q r

end NormalCharts

/-- A smooth partial chart with smooth inverse belongs to the original maximal atlas. -/
theorem configurationChart_mem_maximalAtlas {M : ConfigurationManifold}
    (e : OpenPartialHomeomorph M.Carrier M.ModelSpace)
    (he : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas M.model ∞ M.Carrier := by
  have htrans (e e' : OpenPartialHomeomorph M.Carrier M.ModelSpace)
      (hei : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e.symm e.target)
      (he' : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e' e'.source) :
      ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
    intro x hx
    exact (((he' _ hx.2).contMDiffAt (e'.open_source.mem_nhds hx.2)).comp x
      ((hei _ hx.1).contMDiffAt (e.open_target.mem_nhds hx.1))).contDiffAt.contDiffWithinAt
  have hgroup (e e' : OpenPartialHomeomorph M.Carrier M.ModelSpace)
      (he : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e e.source)
      (hi : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e.symm e.target)
      (he' : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e' e'.source)
      (hi' : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e'.symm e'.target) :
      e.symm.trans e' ∈ contDiffGroupoid ∞ M.model := by
    simpa only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.symm_target] using
      And.intro (htrans e e' hi he') (htrans e' e hi' he)
  apply (mem_maximalAtlas_iff).mpr
  intro e' he'
  have hm := IsManifold.subset_maximalAtlas (I := M.model) (n := ∞) he'
  have h₁ := contMDiffOn_of_mem_maximalAtlas hm
  have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hm
  exact ⟨hgroup e e' he hi h₁ h₂, hgroup e' e h₁ h₂ he hi⟩

/-- Every regular zero has a smooth ambient normal chart of the required dimension. -/
theorem exists_levelNormalChart (M : ConfigurationManifold) (k : ℕ) (hkm : k ≤ M.dim)
    (f : ContMDiffMap M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) M.Carrier
      (EuclideanSpace ℝ (Fin k)) ∞) (q : M.Carrier)
    (hreg : Function.Surjective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f q)) :
    ∃ c : LevelNormalChart M (EuclideanSpace ℝ (Fin (M.dim - k)))
      (EuclideanSpace ℝ (Fin k)) f, q ∈ c.chart.source := by
  let E := EuclideanSpace ℝ (Fin (M.dim - k))
  let F := EuclideanSpace ℝ (Fin k)
  let φ := ConfigurationChart.centeredAt q
  have hq : q ∈ φ.chart.source := mem_chart_source _ _
  let a := φ.chart q
  let g : M.ModelSpace → F := f ∘ φ.chart.symm
  have hφ : φ.chart.MDifferentiable M.model 𝓘(ℝ, M.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hφi := (φ.smooth_symm a (φ.chart.map_source hq)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hq))
  have hg : ContDiffOn ℝ ∞ g φ.chart.target := by
    intro y hy
    exact ((f.contMDiff (φ.chart.symm y)).comp y
      ((φ.smooth_symm y hy).contMDiffAt
        (φ.chart.open_target.mem_nhds hy))).contDiffAt.contDiffWithinAt
  have hd : fderiv ℝ g a = (mfderiv M.model 𝓘(ℝ, F) f q).comp
      (mfderiv 𝓘(ℝ, M.ModelSpace) M.model φ.chart.symm a) := by
    change fderiv ℝ (f ∘ φ.chart.symm) a = _
    have hnorm : mfderiv 𝓘(ℝ, M.ModelSpace) 𝓘(ℝ, F) (f ∘ φ.chart.symm) a =
        fderiv ℝ (f ∘ φ.chart.symm) a := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hnorm, mfderiv_comp a
      (f.contMDiff.mdifferentiable (by simp) _) (hφi.mdifferentiableAt (by simp)),
      φ.chart.left_inv hq]
  have hsurj : Function.Surjective (fderiv ℝ g a) := by
    rw [hd]
    exact hreg.comp (hφ.symm.mfderiv_surjective (φ.chart.map_source hq))
  have hdim : Module.finrank ℝ M.ModelSpace = Module.finrank ℝ E + Module.finrank ℝ F := by
    simp only [ConfigurationManifold.ModelSpace, E, F, finrank_euclideanSpace_fin]
    omega
  obtain ⟨p, hp, heq⟩ := exists_normal_partial φ.chart.open_target hg
    (φ.chart.map_source hq) hsurj hdim
  let r := (smoothPartial φ.chart φ.smooth φ.smooth_symm).trans p
  refine ⟨⟨r.toOpenPartialHomeomorph, r.contMDiffOn, r.symm.contMDiffOn, ?_⟩, ?_⟩
  · intro x hx
    change (p (φ.chart x)).2 = f x
    have hx₂ : φ.chart x ∈ p.source := hx.2
    rw [heq (φ.chart x) hx₂]
    change f (φ.chart.symm (φ.chart x)) = f x
    rw [φ.chart.left_inv hx.1]
  · exact ⟨hq, hp⟩

/-- A countable separating basis allows an equivalent carrier in any type universe. -/
theorem small_of_secondCountable_t0.{u, v} (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [T0Space X] : Small.{v} X := by
  let B := TopologicalSpace.countableBasis X
  let j : X → (B → Prop) := fun x U => x ∈ U.val
  have hj : Function.Injective j := by
    intro x y h
    apply ((TopologicalSpace.isBasis_countableBasis X).inseparable_iff.mpr ?_).eq
    intro U hU
    exact iff_of_eq (congrFun h ⟨U, hU⟩)
  exact small_of_injective hj

section TransportLevel
variable (M : ConfigurationManifold) (E F : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (f : M.Carrier → F) (c : {x // f x = 0} → LevelNormalChart M E F f)
  (hsource : ∀ q, q.val ∈ (c q).chart.source)
  {X : Type*} [TopologicalSpace X] (h : X ≃ₜ {x // f x = 0})

/-- The same level atlas transported along a specified homeomorphism. -/
@[reducible] def transportedLevelChartedSpace : ChartedSpace E X where
  atlas := Set.range (fun q : X => ((c (h q)).slice (h q)).lift_openEmbedding h.symm.isOpenEmbedding)
  chartAt q := ((c (h q)).slice (h q)).lift_openEmbedding h.symm.isOpenEmbedding
  mem_chart_source q := ⟨h q, hsource (h q), h.symm_apply_apply q⟩
  chart_mem_atlas q := ⟨q, rfl⟩

/-- Transport leaves every transition map unchanged. -/
theorem transportedLevel_isManifold :
    @IsManifold ℝ _ E _ _ E _ 𝓘(ℝ, E) ∞ X _
      (transportedLevelChartedSpace M E F f c hsource h) := by
  let := transportedLevelChartedSpace M E F f c hsource h
  apply isManifold_of_contDiffOn
  rintro e e' ⟨q, rfl⟩ ⟨r, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ,
    OpenPartialHomeomorph.lift_openEmbedding_trans] using
    (c (h q)).slice_transition (c (h r)) (h q) (h r)
end TransportLevel

/-- The inclusion of the constructed level manifold is an actual smooth embedding. -/
theorem level_inclusion_embedding (M : ConfigurationManifold) (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M.Carrier → F) (c : {x // f x = 0} → LevelNormalChart M E F f)
    (hsource : ∀ q, q.val ∈ (c q).chart.source)
    {X : Type*} [TopologicalSpace X] (h : X ≃ₜ {x // f x = 0}) (L : (E × F) ≃L[ℝ] M.ModelSpace) :
    letI := transportedLevelChartedSpace M E F f c hsource h
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) M.model ∞
      (fun x : X => (h x).val) := by
  let := transportedLevelChartedSpace M E F f c hsource h
  let := transportedLevel_isManifold M E F f c hsource h
  refine ⟨?_, Topology.IsEmbedding.subtypeVal.comp h.isEmbedding⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := F)
  intro q
  let d := ((c (h q)).slice (h q)).lift_openEmbedding h.symm.isOpenEmbedding
  let e := (c (h q)).chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hs : e.source = (c (h q)).chart.source := by
    simp [e]
  have he : ContMDiffOn M.model 𝓘(ℝ, M.ModelSpace) ∞ e e.source := by
    rw [hs]
    exact L.toContinuousLinearMap.contMDiff.comp_contMDiffOn (c (h q)).smooth
  have hi : ContMDiffOn 𝓘(ℝ, M.ModelSpace) M.model ∞ e.symm e.target := by
    intro y hy
    have hc : L.symm y ∈ (c (h q)).chart.target := hy.2
    exact (((c (h q)).smooth_symm _ hc).contMDiffAt
      ((c (h q)).chart.open_target.mem_nhds hc)).comp y
      (L.symm.toContinuousLinearMap.contMDiff y) |>.contMDiffWithinAt
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts L d e
    (show q ∈ d.source from ⟨h q, hsource (h q), h.symm_apply_apply q⟩)
    (by rw [hs]; exact hsource (h q))
    (IsManifold.subset_maximalAtlas (show d ∈ atlas E X from ⟨q, rfl⟩))
    (configurationChart_mem_maximalAtlas e he hi)
  · intro r hr
    rw [hs]
    obtain ⟨r', hr', heq⟩ := hr
    have hh : h r = r' := by rw [← heq, h.apply_symm_apply]
    change (h r).val ∈ (c (h q)).chart.source
    rw [hh]
    exact hr'
  · intro u hu
    have hu' : u ∈ d.target := by simpa using hu
    change L ((c (h q)).chart (h (h.symm (((c (h q)).slice (h q)).symm u))).val) = L (u, 0)
    rw [h.apply_symm_apply, (c (h q)).slice_symm_val (h q) hu', (c (h q)).chart.right_inv hu']

end AOCM
