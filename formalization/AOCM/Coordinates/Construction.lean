/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Motion

/-!
# Mechanical models from coordinate accelerations

On an admitted domain contained in a single configuration chart, pull a C¹
coordinate acceleration back to an actual second-order field on D.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (φ : ConfigurationChart Q)

/-- The field obtained by differentiating the inverse state chart. -/
def pullbackField (a : Coordinates.State Q.ModelSpace → Q.ModelSpace)
    (z : D.Point) : TangentSpace Q.evolutionModel z :=
  mfderiv 𝓘(ℝ, Coordinates.State Q.ModelSpace) Q.evolutionModel (φ.stateChart D).symm
    (φ.stateChart D z) (Coordinates.field a (φ.stateChart D z))

set_option backward.isDefEq.respectTransparency false in
/-- The pulled-back field has exactly the prescribed coordinate expression. -/
theorem pullbackField_coordinates (a : Coordinates.State Q.ModelSpace → Q.ModelSpace)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    φ.stateDerivative z (φ.pullbackField a z) = Coordinates.field a (φ.stateChart D z) := by
  have he : (φ.stateChart D).MDifferentiable Q.evolutionModel
      𝓘(ℝ, Coordinates.State Q.ModelSpace) :=
    ⟨(φ.stateChart_smooth D).mdifferentiableOn (by simp),
      (φ.stateChart_symm_smooth D).mdifferentiableOn (by simp)⟩
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have h := he.comp_symm_deriv ((φ.stateChart D).map_source hs)
  rw [(φ.stateChart D).left_inv hs] at h
  exact congrArg (fun L => L (Coordinates.field a (φ.stateChart D z))) h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback section preserves every finite regularity order, and smoothness. -/
theorem pullbackField_regular (hD : ∀ z : D.Point, D.configuration z ∈ φ.chart.source)
    (n : ℕ∞) (a : Coordinates.State Q.ModelSpace → Q.ModelSpace) (ha : ContDiff ℝ n a) :
    ContMDiff Q.evolutionModel Q.evolutionModel.tangent n
      (fun z => (⟨z, φ.pullbackField a z⟩ : TangentBundle Q.evolutionModel D.Point)) := by
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  let S := Coordinates.State Q.ModelSpace
  have hχ : ContMDiff Q.evolutionModel 𝓘(ℝ, S) n (φ.stateChart D) :=
    fun z => (φ.stateChart_contMDiffAt z (hD z)).of_le hn
  have hmk : ContMDiff 𝓘(ℝ, S × S) 𝓘(ℝ, S).tangent ∞
      (fun p : S × S => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, S) S)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, S)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  have hsection : ContMDiff Q.evolutionModel 𝓘(ℝ, S).tangent n
      (fun z : D.Point => (⟨φ.stateChart D z, Coordinates.field a (φ.stateChart D z)⟩ :
        TangentBundle 𝓘(ℝ, S) S)) := (hmk.of_le hn).comp
    (hχ.prodMk_space ((Coordinates.field_contDiff ha).contMDiff.comp hχ))
  have hT := tangentMap_contMDiffOn_open (φ.stateChart_symm_smooth D)
    (φ.stateChart D).open_target
  have hcomp : ContMDiff Q.evolutionModel Q.evolutionModel.tangent n
      (fun z => tangentMap 𝓘(ℝ, S) Q.evolutionModel (φ.stateChart D).symm
        ⟨φ.stateChart D z, Coordinates.field a (φ.stateChart D z)⟩) := by
    intro z
    have hz := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr (hD z))
    have htz := (hT ⟨φ.stateChart D z, Coordinates.field a (φ.stateChart D z)⟩ hz).contMDiffAt
      (((φ.stateChart D).open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hz)
    exact (htz.of_le hn).comp z (hsection z)
  convert! hcomp using 1
  funext z
  apply Bundle.TotalSpace.ext ((φ.stateChart D).left_inv
    ((φ.mem_stateChart_source D z).mpr (hD z))).symm
  rfl

/-- A C¹ acceleration in a chart covering D determines a second-order law. -/
def lawFromAcceleration (hD : ∀ z : D.Point, D.configuration z ∈ φ.chart.source)
    (a : Coordinates.State Q.ModelSpace → Q.ModelSpace) (ha : ContDiff ℝ 1 a) :
    SecondOrderField D where
  toEvolutionField := {
    toFun := φ.pullbackField a
    time_component := fun z => ((φ.secondOrder_components_iff z (hD z) _).mp
      (by rw [φ.pullbackField_coordinates a z (hD z)]; exact ⟨rfl, rfl⟩)).1 }
  regular := φ.pullbackField_regular hD 1 a ha
  configuration_component := fun z => ((φ.secondOrder_components_iff z (hD z) _).mp
    (by rw [φ.pullbackField_coordinates a z (hD z)]; exact ⟨rfl, rfl⟩)).2

theorem lawFromAcceleration_coordinates
    (hD : ∀ z : D.Point, D.configuration z ∈ φ.chart.source)
    (a : Coordinates.State Q.ModelSpace → Q.ModelSpace) (ha : ContDiff ℝ 1 a) (z : D.Point) :
    φ.acceleration (φ.lawFromAcceleration hD a ha) (φ.coordinateState z (hD z)) =
      a (φ.stateChart D z) := by
  rw [φ.acceleration_at_state]
  exact congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2)
    (φ.pullbackField_coordinates a z (hD z))

end AOCM.ConfigurationChart

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.ConfigurationChart
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (φ : ConfigurationChart Q)

/-- Local regularity of a coordinate acceleration gives the same regularity of its intrinsic pullback, including smoothness. -/
theorem pullbackField_contMDiffAt (n : ℕ∞) (a : Coordinates.State Q.ModelSpace → Q.ModelSpace)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source)
    (ha : ContDiffAt ℝ n a (φ.stateChart D z)) :
    ContMDiffAt Q.evolutionModel Q.evolutionModel.tangent n
      (fun y => (⟨y, φ.pullbackField a y⟩ : TangentBundle Q.evolutionModel D.Point)) z := by
  let S := Coordinates.State Q.ModelSpace
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hw := (φ.stateChart D).map_source hs
  have hχ := (φ.stateChart_contMDiffAt z hz).of_le hn
  have hfield : ContDiffAt ℝ n (Coordinates.field a) (φ.stateChart D z) :=
    contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk ha)
  have hmk : ContMDiff 𝓘(ℝ, S × S) 𝓘(ℝ, S).tangent ∞
      (fun p : S × S => (⟨p.1,p.2⟩ : TangentBundle 𝓘(ℝ, S) S)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,S)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  have hsection : ContMDiffAt Q.evolutionModel 𝓘(ℝ,S).tangent n
      (fun y : D.Point => (⟨φ.stateChart D y,Coordinates.field a (φ.stateChart D y)⟩ :
        TangentBundle 𝓘(ℝ,S) S)) z :=
    ((hmk.of_le hn).contMDiffAt).comp z (hχ.prodMk_space (hfield.contMDiffAt.comp z hχ))
  have hT := tangentMap_contMDiffOn_open (φ.stateChart_symm_smooth D) (φ.stateChart D).open_target
  have htz := (hT ⟨φ.stateChart D z,Coordinates.field a (φ.stateChart D z)⟩ hw).contMDiffAt
    (((φ.stateChart D).open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hw)
  have hcomp := (htz.of_le hn).comp z hsection
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(φ.stateChart D).open_source.mem_nhds hs] with y hy
  apply Bundle.TotalSpace.ext ((φ.stateChart D).left_inv hy).symm
  rfl
end AOCM.ConfigurationChart
