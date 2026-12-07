/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.History
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Induced state charts

The tangent lift of a smooth configuration chart is constructed together with
its inverse. Regularity and inverse identities are proved, not assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- On an open set, the ordinary tangent map inherits smoothness. -/
theorem tangentMap_contMDiffOn_open {f : M → M'} {s : Set M}
    (hf : ContMDiffOn I I' ∞ f s) (hs : IsOpen s) :
    ContMDiffOn I.tangent I'.tangent ∞ (tangentMap I I' f)
      (Bundle.TotalSpace.proj ⁻¹' s) := by
  have h := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  apply h.congr
  intro p hp
  simp only [tangentMap, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hp)]

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- Tangent lifts of mutually inverse charts are inverse on the lifted source. -/
theorem tangentMap_left_inverse (e : OpenPartialHomeomorph M M')
    (he : e.MDifferentiable I I') (p : TangentBundle I M) (hp : p.proj ∈ e.source) :
    tangentMap I' I e.symm (tangentMap I I' e p) = p := by
  rw [← tangentMap_comp_at p (he.mdifferentiableAt_symm (e.map_source hp))
    (he.mdifferentiableAt hp)]
  have heq : (e.symm ∘ e) =ᶠ[𝓝 p.proj] id :=
    Filter.Eventually.mono (e.open_source.mem_nhds hp) (fun _ hx => e.left_inv hx)
  have hv := heq.eq_of_nhds
  have hd := heq.mfderiv_eq (I := I) (I' := I)
  dsimp only [tangentMap]
  simp only [hd, mfderiv_id]
  apply Bundle.TotalSpace.ext hv
  rfl

/-- A smooth partial coordinate change lifts to a genuine partial homeomorphism. -/
def tangentChart (e : OpenPartialHomeomorph M M')
    (he : ContMDiffOn I I' ∞ e e.source)
    (hi : ContMDiffOn I' I ∞ e.symm e.target) :
    OpenPartialHomeomorph (TangentBundle I M) (TangentBundle I' M') where
  toFun := tangentMap I I' e
  invFun := tangentMap I' I e.symm
  source := Bundle.TotalSpace.proj ⁻¹' e.source
  target := Bundle.TotalSpace.proj ⁻¹' e.target
  map_source' := fun p hp => e.map_source hp
  map_target' := fun p hp => e.map_target hp
  left_inv' := tangentMap_left_inverse e
    ⟨he.mdifferentiableOn (by simp), hi.mdifferentiableOn (by simp)⟩
  right_inv' := tangentMap_left_inverse e.symm
    ⟨hi.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩
  open_source := e.open_source.preimage (FiberBundle.continuous_proj _ _)
  open_target := e.open_target.preimage (FiberBundle.continuous_proj _ _)
  continuousOn_toFun := (tangentMap_contMDiffOn_open he e.open_source).continuousOn
  continuousOn_invFun := (tangentMap_contMDiffOn_open hi e.open_target).continuousOn

end

variable (Q : ConfigurationManifold)

/-- A configuration chart compatible with the given smooth structure. -/
structure ConfigurationChart where
  chart : OpenPartialHomeomorph Q.Carrier Q.ModelSpace
  smooth : ContMDiffOn Q.model 𝓘(ℝ, Q.ModelSpace) ∞ chart chart.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, Q.ModelSpace) Q.model ∞ chart.symm chart.target

namespace ConfigurationChart

variable {Q} (φ : ConfigurationChart Q)

/-- Every chosen chart in the manifold atlas supplies a configuration chart. -/
def centeredAt (q : Q.Carrier) : ConfigurationChart Q where
  chart := chartAt Q.ModelSpace q
  smooth := contMDiffOn_chart
  smooth_symm := contMDiffOn_chart_symm

/-- Induced coordinates on the tangent bundle, before restricting the state domain. -/
def kinematicChart : OpenPartialHomeomorph Q.KinematicState (Q.ModelSpace × Q.ModelSpace) :=
  (tangentChart φ.chart φ.smooth φ.smooth_symm).trans
    (tangentBundleModelSpaceHomeomorph Q.model).toOpenPartialHomeomorph

@[simp] theorem kinematicChart_apply (p : Q.KinematicState) :
    φ.kinematicChart p = (φ.chart p.proj,
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart p.proj p.snd) := rfl

@[simp] theorem kinematicChart_source :
    φ.kinematicChart.source = Bundle.TotalSpace.proj ⁻¹' φ.chart.source := by
  simp [kinematicChart, tangentChart]

set_option backward.isDefEq.respectTransparency false in
theorem kinematicChart_smooth :
    ContMDiffOn Q.model.tangent 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) ∞
      φ.kinematicChart φ.kinematicChart.source := by
  have h := (contMDiff_tangentBundleModelSpaceHomeomorph (I := Q.model)
    (n := ∞)).comp_contMDiffOn
    (tangentMap_contMDiffOn_open φ.smooth φ.chart.open_source)
  rw [kinematicChart_source]
  convert! h using 1
  exact modelWithCornersSelf_prod

set_option backward.isDefEq.respectTransparency false in
theorem kinematicChart_symm_smooth :
    ContMDiffOn 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) Q.model.tangent ∞
      φ.kinematicChart.symm φ.kinematicChart.target := by
  have h := (tangentMap_contMDiffOn_open φ.smooth_symm φ.chart.open_target).comp
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := Q.model)
      (n := ∞)).contMDiffOn
    (s := {p : ModelProd Q.ModelSpace Q.ModelSpace | p.1 ∈ φ.chart.target})
    (fun _ hp => hp)
  convert! h using 1
  · exact modelWithCornersSelf_prod
  · ext p
    simp [kinematicChart, tangentChart]
    rfl

/-- Time is unchanged by the induced state-coordinate map. -/
def ambientStateChart : OpenPartialHomeomorph Q.EvolutionSpace (Coordinates.State Q.ModelSpace) :=
  (OpenPartialHomeomorph.refl ℝ).prod φ.kinematicChart

@[simp] theorem ambientStateChart_apply (z : Q.EvolutionSpace) :
    φ.ambientStateChart z = (z.1, (φ.chart z.2.proj,
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart z.2.proj z.2.snd)) := rfl

theorem ambientStateChart_smooth :
    ContMDiffOn Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace) ∞
      φ.ambientStateChart φ.ambientStateChart.source := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_id.contMDiffOn.prodMap φ.kinematicChart_smooth

theorem ambientStateChart_symm_smooth :
    ContMDiffOn 𝓘(ℝ, Coordinates.State Q.ModelSpace) Q.evolutionModel ∞
      φ.ambientStateChart.symm φ.ambientStateChart.target := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_id.contMDiffOn.prodMap φ.kinematicChart_symm_smooth

/-- Induced state coordinates (`def:state-chart`): the actual chart on the admitted state manifold. -/
def stateChart (D : EvolutionDomain Q) :
    OpenPartialHomeomorph D.Point (Coordinates.State Q.ModelSpace) :=
  φ.ambientStateChart.subtypeRestr inferInstance

@[simp] theorem stateChart_apply (D : EvolutionDomain Q) (z : D.Point) :
    φ.stateChart D z = (D.time z, (φ.chart (D.configuration z),
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (D.velocity z))) := rfl

@[simp] theorem mem_stateChart_source (D : EvolutionDomain Q) (z : D.Point) :
    z ∈ (φ.stateChart D).source ↔ D.configuration z ∈ φ.chart.source := by
  simp [stateChart, ambientStateChart, EvolutionDomain.configuration]

/-- The coordinate image is exactly the image of the admitted source. -/
theorem stateChart_target (D : EvolutionDomain Q) :
    (φ.stateChart D).target = φ.stateChart D ''
      {z : D.Point | D.configuration z ∈ φ.chart.source} := by
  rw [← (φ.stateChart D).image_source_eq_target]
  congr 1
  ext z
  exact φ.mem_stateChart_source D z

theorem stateChart_smooth (D : EvolutionDomain Q) :
    ContMDiffOn Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace) ∞
      (φ.stateChart D) (φ.stateChart D).source := by
  have hv : ContMDiff Q.evolutionModel Q.evolutionModel ∞
      (Subtype.val : D.Point → Q.EvolutionSpace) := contMDiff_subtype_val
  apply φ.ambientStateChart_smooth.comp hv.contMDiffOn
  intro z hz
  simpa only [stateChart, OpenPartialHomeomorph.subtypeRestr_source,
    Set.mem_preimage] using hz

theorem stateChart_symm_smooth (D : EvolutionDomain Q) :
    ContMDiffOn 𝓘(ℝ, Coordinates.State Q.ModelSpace) Q.evolutionModel ∞
      (φ.stateChart D).symm (φ.stateChart D).target := by
  intro w hw
  apply (ContMDiffWithinAt.subtypeVal_comp_iff D.openSet _ _ _).mp
  apply (φ.ambientStateChart_symm_smooth.mono
    (φ.ambientStateChart.subtypeRestr_target_subset inferInstance) w hw).congr
  · intro y hy
    exact φ.ambientStateChart.subtypeRestr_symm_apply inferInstance hy
  · exact φ.ambientStateChart.subtypeRestr_symm_apply inferInstance hw

/-- In particular the state-coordinate derivative loses no tangent information. -/
theorem stateChart_derivative_injective (D : EvolutionDomain Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    Function.Injective (mfderiv Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace)
      (φ.stateChart D) z) :=
  (show (φ.stateChart D).MDifferentiable Q.evolutionModel
    𝓘(ℝ, Coordinates.State Q.ModelSpace) from
    ⟨(φ.stateChart_smooth D).mdifferentiableOn (by simp),
      (φ.stateChart_symm_smooth D).mdifferentiableOn (by simp)⟩).mfderiv_injective
    ((φ.mem_stateChart_source D z).mpr hz)

end ConfigurationChart

end AOCM
