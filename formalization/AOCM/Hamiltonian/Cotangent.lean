/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.StateChart
public import AOCM.Geometry.LinearMapRegularity
public import AOCM.Geometry.MassMetric

/-!
# Phase spaces and induced cotangent charts

`ConfigurationManifold.PhaseSpace` is the actual cotangent bundle.
`ConfigurationChart.cotangentChart` has the covector reconstruction as its
inverse; both directions are smooth on their chart domains.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace ConfigurationManifold

abbrev PhaseSpace (Q : ConfigurationManifold) := Q.CotangentBundle
abbrev PhaseModelSpace (Q : ConfigurationManifold) := Q.ModelSpace × Q.CotangentModelSpace
abbrev ExtendedPhaseSpace (Q : ConfigurationManifold) := ℝ × Q.PhaseSpace
abbrev extendedPhaseModel (Q : ConfigurationManifold) := 𝓘(ℝ, ℝ).prod Q.cotangentModel

def phaseProjection (Q : ConfigurationManifold) (ζ : Q.PhaseSpace) : Q.Carrier := ζ.proj
end ConfigurationManifold

namespace ConfigurationChart
variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- Cotangent coordinate momentum is the covector on inverse-chart tangent vectors. -/
def cotangentCoordinates (ζ : Q.PhaseSpace) : Q.PhaseModelSpace :=
  (φ.chart ζ.proj, ζ.snd.comp (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart ζ.proj)))

/-- The induced cotangent coordinates are smooth on the full cotangent fiber above the chart source. -/
theorem cotangentCoordinates_smooth :
    ContMDiffOn Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞ φ.cotangentCoordinates
      {ζ | ζ.proj ∈ φ.chart.source} := by
  intro ζ hζ
  have hq : ContMDiffAt Q.cotangentModel Q.model ∞
      (fun p : Q.PhaseSpace => p.proj) ζ := Bundle.contMDiff_proj Q.Covector ζ
  have hx := ((φ.smooth ζ.proj hζ).contMDiffAt
    (φ.chart.open_source.mem_nhds hζ)).comp ζ hq
  have hp : ContMDiffAt Q.cotangentModel 𝓘(ℝ, Q.CotangentModelSpace) ∞
      (fun p : Q.PhaseSpace => (φ.cotangentCoordinates p).2) ζ := by
    apply contMDiffAt_clm_of_apply
    intro v
    have hmodel : ContMDiff 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) Q.model.tangent ∞
        (fun p : Q.ModelSpace × Q.ModelSpace =>
          (⟨p.1, p.2⟩ : TangentBundle Q.model Q.ModelSpace)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := Q.model) (n := ∞)) using 1
      exact modelWithCornersSelf_prod
    have hm := (hmodel _).comp ζ (hx.prodMk_space (contMDiffAt_const (c := v)))
    have ht := ((tangentMap_contMDiffOn_open φ.smooth_symm φ.chart.open_target)
      (⟨φ.chart ζ.proj, v⟩ : TangentBundle Q.model Q.ModelSpace)
      (φ.chart.map_source hζ)).contMDiffAt
        ((φ.chart.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
          (φ.chart.map_source hζ))
    have hv : ContMDiffAt Q.cotangentModel Q.model.tangent ∞
        (fun p : Q.PhaseSpace => (⟨p.proj,
          mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart p.proj) v⟩ :
            Q.KinematicState)) ζ := by
      apply (ht.comp ζ hm).congr_of_eventuallyEq
      filter_upwards [hq.continuousAt (φ.chart.open_source.mem_nhds hζ)] with p hp
      apply Bundle.TotalSpace.ext (φ.chart.left_inv hp).symm
      rfl
    have hpair := (contMDiffAt_id (I := Q.cotangentModel)).clm_bundle_apply
      (F₂ := ℝ) (E₂ := fun _ : Q.Carrier => ℝ) hv
    have h := (Bundle.contMDiffAt_totalSpace.mp hpair).2
    convert! h using 1
  exact (hx.prodMk_space hp).contMDiffWithinAt

/-- Reconstruct a covector by composing its coordinate covector with the configuration differential. -/
def cotangentCoordinatesInverse (y : Q.PhaseModelSpace) : Q.PhaseSpace :=
  ⟨φ.chart.symm y.1, y.2.comp (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (φ.chart.symm y.1))⟩

/-- The reconstruction is smooth throughout the coordinate chart target. -/
theorem cotangentCoordinatesInverse_smooth :
    ContMDiffOn 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞ φ.cotangentCoordinatesInverse
      (φ.chart.target ×ˢ Set.univ) := by
  intro y hy
  have hi : ContMDiffAt 𝓘(ℝ, Q.PhaseModelSpace) Q.model ∞
      (fun z : Q.PhaseModelSpace => φ.chart.symm z.1) y :=
    ((φ.smooth_symm y.1 hy.1).contMDiffAt
      (φ.chart.open_target.mem_nhds hy.1)).comp y
        (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace).contMDiffAt
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (φ.chart.symm y.1)
  have he : φ.chart.symm y.1 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨hi, ?_⟩
  have hc : ContMDiffAt 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.CotangentModelSpace) ∞
      (fun z => (φ.cotangentCoordinatesInverse z).snd.comp (e.symmL ℝ (φ.chart.symm z.1))) y := by
    apply contMDiffAt_clm_of_apply
    intro v
    have hA := (e.contMDiffAt_symmL (IB := Q.model) (n := ∞) he).comp y hi
    have hw : ContMDiffAt 𝓘(ℝ, Q.PhaseModelSpace) (Q.model.prod 𝓘(ℝ, Q.ModelSpace)) ∞
        (fun z : Q.PhaseModelSpace => (⟨φ.chart.symm z.1, v⟩ :
          Bundle.TotalSpace Q.ModelSpace (Bundle.Trivial Q.Carrier Q.ModelSpace))) y := by
      apply Bundle.contMDiffAt_totalSpace.mpr
      refine ⟨hi, ?_⟩
      convert! (contMDiffAt_const (c := v)) using 1
    have hv := hA.clm_bundle_apply hw
    have hsource : (⟨φ.chart.symm y.1, e.symmL ℝ (φ.chart.symm y.1) v⟩ : Q.KinematicState)
        ∈ φ.kinematicChart.source := by
      rw [φ.kinematicChart_source]
      exact φ.chart.map_target hy.1
    have hk := ((φ.kinematicChart_smooth _ hsource).contMDiffAt
      (φ.kinematicChart.open_source.mem_nhds hsource)).comp y hv
    have hvec := ((ContinuousLinearMap.snd ℝ Q.ModelSpace Q.ModelSpace).contMDiff (n := ∞) _).comp y hk
    have hp := (ContinuousLinearMap.snd ℝ Q.ModelSpace Q.CotangentModelSpace).contMDiff (n := ∞) y
    exact hp.clm_apply hvec
  apply hc.congr_of_eventuallyEq
  filter_upwards [] with z
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ
    (φ.chart.symm z.1) ∘L
      (φ.cotangentCoordinatesInverse z).snd.comp (e.symmL ℝ (φ.chart.symm z.1)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]

/-- Reconstruction recovers the covector at its original configuration. -/
theorem cotangentCoordinatesInverse_left (ζ : Q.PhaseSpace) (hζ : ζ.proj ∈ φ.chart.source) :
    φ.cotangentCoordinatesInverse (φ.cotangentCoordinates ζ) = ζ := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  apply Bundle.TotalSpace.ext (φ.chart.left_inv hζ)
  apply heq_of_eq
  change (ζ.snd.comp (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart ζ.proj))).comp
    (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (φ.chart.symm (φ.chart ζ.proj))) = ζ.snd
  rw [φ.chart.left_inv hζ, ContinuousLinearMap.comp_assoc, he.symm_comp_deriv hζ,
    ContinuousLinearMap.comp_id]

/-- Every coordinate covector in the chart target is recovered by the forward coordinate map. -/
theorem cotangentCoordinatesInverse_right (y : Q.PhaseModelSpace)
    (hy : y ∈ φ.chart.target ×ˢ Set.univ) :
    φ.cotangentCoordinates (φ.cotangentCoordinatesInverse y) = y := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  apply Prod.ext (φ.chart.right_inv hy.1)
  change (y.2.comp (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (φ.chart.symm y.1))).comp
    (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart (φ.chart.symm y.1))) = y.2
  rw [φ.chart.right_inv hy.1, ContinuousLinearMap.comp_assoc, he.comp_symm_deriv hy.1,
    ContinuousLinearMap.comp_id]

theorem exists_cotangentChart :
    ∃ e : OpenPartialHomeomorph Q.PhaseSpace Q.PhaseModelSpace,
      (∀ ζ, e ζ = φ.cotangentCoordinates ζ) ∧
      e.source = {ζ | ζ.proj ∈ φ.chart.source} ∧
      e.target = φ.chart.target ×ˢ Set.univ ∧
      ContMDiffOn Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞ e.symm e.target := by
  let e : OpenPartialHomeomorph Q.PhaseSpace Q.PhaseModelSpace :=
    { toFun := φ.cotangentCoordinates
      invFun := φ.cotangentCoordinatesInverse
      source := {ζ | ζ.proj ∈ φ.chart.source}
      target := φ.chart.target ×ˢ Set.univ
      map_source' := fun _ hζ => ⟨φ.chart.map_source hζ, Set.mem_univ _⟩
      map_target' := fun _ hy => φ.chart.map_target hy.1
      left_inv' := φ.cotangentCoordinatesInverse_left
      right_inv' := φ.cotangentCoordinatesInverse_right
      open_source := φ.chart.open_source.preimage
        (FiberBundle.continuous_proj Q.CotangentModelSpace Q.Covector)
      open_target := φ.chart.open_target.prod isOpen_univ
      continuousOn_toFun := φ.cotangentCoordinates_smooth.continuousOn
      continuousOn_invFun := φ.cotangentCoordinatesInverse_smooth.continuousOn }
  exact ⟨e, fun _ => rfl, rfl, rfl, φ.cotangentCoordinates_smooth,
    φ.cotangentCoordinatesInverse_smooth⟩

def cotangentChart : OpenPartialHomeomorph Q.PhaseSpace Q.PhaseModelSpace :=
  φ.exists_cotangentChart.choose

theorem cotangentChart_spec :
    (∀ ζ, φ.cotangentChart ζ = φ.cotangentCoordinates ζ) ∧
      φ.cotangentChart.source = {ζ | ζ.proj ∈ φ.chart.source} ∧
      φ.cotangentChart.target = φ.chart.target ×ˢ Set.univ ∧
      ContMDiffOn Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞ φ.cotangentChart φ.cotangentChart.source ∧
      ContMDiffOn 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞ φ.cotangentChart.symm φ.cotangentChart.target :=
  φ.exists_cotangentChart.choose_spec

/-- Both directions of an induced cotangent chart are differentiable on their domains. -/
theorem cotangentChart_mdifferentiable :
    φ.cotangentChart.MDifferentiable Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) :=
  ⟨φ.cotangentChart_spec.2.2.2.1.mdifferentiableOn (by simp),
    φ.cotangentChart_spec.2.2.2.2.mdifferentiableOn (by simp)⟩

/-- Smoothness of the forward chart at every point of its open source. -/
theorem cotangentChart_contMDiffAt {ζ : Q.PhaseSpace} (hζ : ζ ∈ φ.cotangentChart.source) :
    ContMDiffAt Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞ φ.cotangentChart ζ :=
  (φ.cotangentChart_spec.2.2.2.1 ζ hζ).contMDiffAt (φ.cotangentChart.open_source.mem_nhds hζ)

/-- Smoothness of the inverse chart at every point of its open target. -/
theorem cotangentChart_symm_contMDiffAt {y : Q.PhaseModelSpace}
    (hy : y ∈ φ.cotangentChart.target) :
    ContMDiffAt 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞ φ.cotangentChart.symm y :=
  (φ.cotangentChart_spec.2.2.2.2 y hy).contMDiffAt (φ.cotangentChart.open_target.mem_nhds hy)

/-- The chosen chart has the explicit inverse supplied by covector reconstruction. -/
theorem cotangentChart_symm_apply (y : Q.PhaseModelSpace) (hy : y ∈ φ.cotangentChart.target) :
    φ.cotangentChart.symm y = φ.cotangentCoordinatesInverse y := by
  have htarget : y ∈ φ.chart.target ×ˢ Set.univ := φ.cotangentChart_spec.2.2.1 ▸ hy
  have hsource : φ.cotangentCoordinatesInverse y ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact φ.chart.map_target htarget.1
  apply φ.cotangentChart.injOn (φ.cotangentChart.map_target hy) hsource
  rw [φ.cotangentChart.right_inv hy, φ.cotangentChart_spec.1,
    φ.cotangentCoordinatesInverse_right y htarget]
end ConfigurationChart

end AOCM
