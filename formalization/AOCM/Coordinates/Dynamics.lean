/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.StateChart
public import AOCM.Dynamics.Basic

/-!
# Coordinate transport of the evolution law

The coordinate field uses the derivative of the actual induced chart.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)
  {D : EvolutionDomain Q}

theorem stateChart_contMDiffAt (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace) ∞
      (φ.stateChart D) z :=
  (φ.stateChart_smooth D z ((φ.mem_stateChart_source D z).mpr hz)).contMDiffAt
    ((φ.stateChart D).open_source.mem_nhds ((φ.mem_stateChart_source D z).mpr hz))

/-- The chart derivative applied to a state tangent vector. -/
def stateDerivative (z : D.Point) (v : TangentSpace Q.evolutionModel z) :
    Coordinates.State Q.ModelSpace :=
  mfderiv Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace) (φ.stateChart D) z v

set_option backward.isDefEq.respectTransparency false in
theorem stateDerivative_time (z : D.Point) (hz : D.configuration z ∈ φ.chart.source)
    (v : TangentSpace Q.evolutionModel z) :
    (φ.stateDerivative z v).1 = mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z v := by
  let L := ContinuousLinearMap.fst ℝ ℝ (Q.ModelSpace × Q.ModelSpace)
  have h := mfderiv_comp z ((L.contMDiff (n := ∞)).mdifferentiable (by simp) (φ.stateChart D z))
    ((φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp))
  have he := congrArg (fun A => A v) h
  convert! he.symm using 1
  rw [mfderiv_eq_fderiv, L.fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem stateDerivative_configuration (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (v : TangentSpace Q.evolutionModel z) :
    (φ.stateDerivative z v).2.1 =
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
        (mfderiv Q.evolutionModel Q.model D.configuration z v) := by
  let L := (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.ModelSpace).comp
    (ContinuousLinearMap.snd ℝ ℝ (Q.ModelSpace × Q.ModelSpace))
  have h := mfderiv_comp z ((L.contMDiff (n := ∞)).mdifferentiable (by simp) (φ.stateChart D z))
    ((φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp))
  have hφ := (φ.smooth (D.configuration z) hz).contMDiffAt (φ.chart.open_source.mem_nhds hz)
  have hc := mfderiv_comp z (hφ.mdifferentiableAt (by simp))
    (D.configuration_smooth.mdifferentiable (by simp) z)
  have he := congrArg (fun A => A v) h
  have hec := congrArg (fun A => A v) hc
  have hl : (φ.stateDerivative z v).2.1 =
      mfderiv Q.evolutionModel 𝓘(ℝ, Q.ModelSpace) (φ.chart ∘ D.configuration) z v := by
    convert! he.symm using 1
    rw [mfderiv_eq_fderiv, L.fderiv]
    rfl
  exact hl.trans hec

/-- The characteristic time and configuration components of a second-order law. -/
theorem secondOrder_components (Γ : SecondOrderField D) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    (φ.stateDerivative z (Γ.toFun z)).1 = 1 ∧
      (φ.stateDerivative z (Γ.toFun z)).2.1 = (φ.stateChart D z).2.2 := by
  constructor
  · rw [φ.stateDerivative_time z hz, Γ.time_component]
  · rw [φ.stateDerivative_configuration z hz, Γ.configuration_component]
    rfl

/-- Conversely, the two characteristic coordinate components imply the intrinsic ones. -/
theorem secondOrder_components_iff (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (v : TangentSpace Q.evolutionModel z) :
    ((φ.stateDerivative z v).1 = 1 ∧
      (φ.stateDerivative z v).2.1 = (φ.stateChart D z).2.2) ↔
    (mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z v = (1 : ℝ) ∧
      mfderiv Q.evolutionModel Q.model D.configuration z v = D.velocity z) := by
  rw [φ.stateDerivative_time z hz, φ.stateDerivative_configuration z hz]
  have hi := (show φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) from
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩).mfderiv_injective hz
  exact and_congr_right (fun _ => hi.eq_iff)

set_option backward.isDefEq.respectTransparency false in
/-- C¹ regularity survives chart differentiation and evaluation on a C¹ field. -/
theorem stateDerivative_contMDiffOn
    (V : (z : D.Point) → TangentSpace Q.evolutionModel z)
    (hV : ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
      (fun z => (⟨z, V z⟩ : TangentBundle Q.evolutionModel D.Point))) :
    ContMDiffOn Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace) 1
      (fun z => φ.stateDerivative z (V z)) (φ.stateChart D).source := by
  let S := Coordinates.State Q.ModelSpace
  have hflat : ContMDiff 𝓘(ℝ, S).tangent 𝓘(ℝ, S × S) ∞
      (fun p : TangentBundle 𝓘(ℝ, S) S => (p.proj, p.snd)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, S)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  have hfiber := contDiff_snd.comp_contMDiff hflat
  have ht := tangentMap_contMDiffOn_open (φ.stateChart_smooth D) (φ.stateChart D).open_source
  intro z hz
  have htz := (ht ⟨z, V z⟩ hz).contMDiffAt
    (((φ.stateChart D).open_source.preimage
      (FiberBundle.continuous_proj _ _)).mem_nhds hz)
  exact ((hfiber.of_le (by norm_num)).contMDiffAt.comp z
    ((htz.of_le (by norm_num)).comp z (hV z))).contMDiffWithinAt

/-- The open image of the admitted part of a configuration chart. -/
def coordinateDomain : TopologicalSpace.Opens (Coordinates.State Q.ModelSpace) :=
  ⟨(φ.stateChart D).target, (φ.stateChart D).open_target⟩

/-- Coordinates of the field at the inverse image of a coordinate state. -/
def coordinateField (V : (z : D.Point) → TangentSpace Q.evolutionModel z)
    (w : φ.coordinateDomain (D := D)) : Coordinates.State Q.ModelSpace :=
  φ.stateDerivative ((φ.stateChart D).symm w) (V ((φ.stateChart D).symm w))

theorem coordinateField_contMDiff
    (V : (z : D.Point) → TangentSpace Q.evolutionModel z)
    (hV : ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
      (fun z => (⟨z, V z⟩ : TangentBundle Q.evolutionModel D.Point))) :
    ContMDiff 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Coordinates.State Q.ModelSpace) 1
      (φ.coordinateField V) := by
  have h := (φ.stateDerivative_contMDiffOn V hV).comp
    ((φ.stateChart_symm_smooth D).of_le (by norm_num)) (φ.stateChart D).mapsTo_symm
  intro w
  apply (contMDiffAt_subtype_iff (U := φ.coordinateDomain (D := D))
    (f := (fun z => φ.stateDerivative z (V z)) ∘ (φ.stateChart D).symm)).mpr
  exact (h w w.property).contMDiffAt ((φ.stateChart D).open_target.mem_nhds w.property)

/-- The coordinate acceleration, as a C¹ map on exactly the coordinate domain. -/
def acceleration (Γ : SecondOrderField D) :
    ContMDiffMap 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
      (φ.coordinateDomain (D := D)) Q.ModelSpace 1 :=
  ⟨fun w => (φ.coordinateField Γ.toFun w).2.2,
    (contDiff_snd.snd).comp_contMDiff (φ.coordinateField_contMDiff Γ.toFun Γ.regular)⟩

/-- The coordinate image of an admitted state in the chart source. -/
def coordinateState (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    φ.coordinateDomain (D := D) :=
  ⟨φ.stateChart D z, (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)⟩

@[simp] theorem acceleration_at_state (Γ : SecondOrderField D) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    φ.acceleration Γ (φ.coordinateState z hz) = (φ.stateDerivative z (Γ.toFun z)).2.2 := by
  change (φ.stateDerivative ((φ.stateChart D).symm (φ.stateChart D z))
    (Γ.toFun ((φ.stateChart D).symm (φ.stateChart D z)))).2.2 = _
  rw [(φ.stateChart D).left_inv ((φ.mem_stateChart_source D z).mpr hz)]

/-- Coordinate characterization (`prop:coordinate-law`), forward direction: the full coordinate form of the law. -/
theorem stateDerivative_eq (Γ : SecondOrderField D) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    φ.stateDerivative z (Γ.toFun z) =
      (1, ((φ.stateChart D z).2.2, φ.acceleration Γ (φ.coordinateState z hz))) := by
  rw [φ.acceleration_at_state]
  exact Prod.ext (φ.secondOrder_components Γ z hz).1
    (Prod.ext (φ.secondOrder_components Γ z hz).2 rfl)

/-- There is exactly one C¹ acceleration on the coordinate image with this law. -/
theorem existsUnique_acceleration (Γ : SecondOrderField D) :
    ∃! a : ContMDiffMap 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
        (φ.coordinateDomain (D := D)) Q.ModelSpace 1,
      ∀ (z : D.Point) (hz : D.configuration z ∈ φ.chart.source),
        φ.stateDerivative z (Γ.toFun z) =
          (1, ((φ.stateChart D z).2.2, a (φ.coordinateState z hz))) := by
  refine ⟨φ.acceleration Γ, φ.stateDerivative_eq Γ, ?_⟩
  intro a ha
  ext w : 1
  let z := (φ.stateChart D).symm w
  have hz : D.configuration z ∈ φ.chart.source :=
    (φ.mem_stateChart_source D z).mp ((φ.stateChart D).map_target w.property)
  have hw : φ.coordinateState z hz = w :=
    Subtype.ext ((φ.stateChart D).right_inv w.property)
  have h := congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2) (ha z hz)
  change (φ.stateDerivative z (Γ.toFun z)).2.2 = a (φ.coordinateState z hz) at h
  rw [← φ.acceleration_at_state Γ z hz, hw] at h
  exact h.symm

omit φ in
/-- Coordinate characterization (`prop:coordinate-law`): intrinsic second-order conditions iff the unique C¹ coordinate
acceleration exists in every configuration chart meeting the admitted domain. -/
theorem secondOrder_iff_coordinate_accelerations
    (V : (z : D.Point) → TangentSpace Q.evolutionModel z)
    (hV : ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
      (fun z => (⟨z, V z⟩ : TangentBundle Q.evolutionModel D.Point))) :
    (∀ z, mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z (V z) = (1 : ℝ) ∧
      mfderiv Q.evolutionModel Q.model D.configuration z (V z) = D.velocity z) ↔
    ∀ φ : ConfigurationChart Q, (φ.stateChart D).source.Nonempty →
      ∃! a : ContMDiffMap 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
          (φ.coordinateDomain (D := D)) Q.ModelSpace 1,
        ∀ (z : D.Point) (hz : D.configuration z ∈ φ.chart.source),
          φ.stateDerivative z (V z) =
            (1, ((φ.stateChart D z).2.2, a (φ.coordinateState z hz))) := by
  constructor
  · intro h φ _
    exact φ.existsUnique_acceleration ⟨⟨V, fun z => (h z).1⟩, hV, fun z => (h z).2⟩
  · intro h z
    let φ := ConfigurationChart.centeredAt (D.configuration z)
    have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
    obtain ⟨a, ha, _⟩ := h φ ⟨z, (φ.mem_stateChart_source D z).mpr hz⟩
    apply (φ.secondOrder_components_iff z hz (V z)).mp
    rw [ha z hz]
    exact ⟨rfl, rfl⟩

/-- Every coordinate configuration direction lifts to a state tangent vector. -/
theorem exists_configurationDirection (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    ∃ w : TangentSpace Q.evolutionModel z,
      φ.stateDerivative z w = (0, (EuclideanSpace.single i 1, 0)) := by
  have he : (φ.stateChart D).MDifferentiable Q.evolutionModel
      𝓘(ℝ, Coordinates.State Q.ModelSpace) :=
    ⟨(φ.stateChart_smooth D).mdifferentiableOn (by simp),
      (φ.stateChart_symm_smooth D).mdifferentiableOn (by simp)⟩
  exact (he.mfderiv_bijective ((φ.mem_stateChart_source D z).mpr hz)).2 _


end AOCM.ConfigurationChart
