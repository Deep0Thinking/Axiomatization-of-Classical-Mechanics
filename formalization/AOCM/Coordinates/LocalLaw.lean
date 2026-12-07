/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Transformation

/-!
# Local fields from coordinate-domain accelerations

An acceleration is supplied only on its actual coordinate image. A total
representative is used internally; no regularity outside that image is needed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (φ : ConfigurationChart Q)

/-- The prescribed C¹ acceleration has exactly the paper's coordinate domain. -/
abbrev CoordinateAcceleration :=
  ContMDiffMap 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
    (φ.coordinateDomain (D := D)) Q.ModelSpace 1

/-- An auxiliary representative; its outside values have no mechanical meaning. -/
def extendAcceleration (a : φ.CoordinateAcceleration (D := D))
    (w : Coordinates.State Q.ModelSpace) : Q.ModelSpace := by
  classical
  exact if h : w ∈ φ.coordinateDomain (D := D) then a ⟨w, h⟩ else 0

@[simp] theorem extendAcceleration_apply (a : φ.CoordinateAcceleration (D := D))
    (w : φ.coordinateDomain (D := D)) : φ.extendAcceleration a w = a w := by
  simp [extendAcceleration, w.property]

/-- A C¹ map on the open coordinate image has a locally C¹ total representative there. -/
theorem extendAcceleration_contDiffOn (a : φ.CoordinateAcceleration (D := D)) :
    ContDiffOn ℝ 1 (φ.extendAcceleration a) (φ.stateChart D).target := by
  intro w hw
  have he : (fun w : φ.coordinateDomain (D := D) => φ.extendAcceleration a w) = a :=
    funext (φ.extendAcceleration_apply a)
  have h := a.contMDiff (⟨w, hw⟩ : φ.coordinateDomain (D := D))
  rw [← he] at h
  exact (contMDiffAt_subtype_iff.mp h).contDiffAt.contDiffWithinAt

/-- The local intrinsic field represented by the coordinate acceleration. -/
def localField (a : φ.CoordinateAcceleration (D := D))
    (z : D.Point) : TangentSpace Q.evolutionModel z :=
  φ.pullbackField (φ.extendAcceleration a) z

theorem localField_coordinates (a : φ.CoordinateAcceleration (D := D))
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    φ.stateDerivative z (φ.localField a z) =
      (1, ((φ.stateChart D z).2.2, a (φ.coordinateState z hz))) := by
  have h := φ.pullbackField_coordinates (φ.extendAcceleration a) z hz
  change φ.stateDerivative z (φ.localField a z) =
    (1, ((φ.stateChart D z).2.2, φ.extendAcceleration a (φ.coordinateState z hz))) at h
  simpa only [φ.extendAcceleration_apply] using h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- C¹ regularity holds locally on the chart source; global extension is not assumed. -/
theorem localField_contMDiffAt (a : φ.CoordinateAcceleration (D := D))
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel Q.evolutionModel.tangent 1
      (fun y => (⟨y, φ.localField a y⟩ : TangentBundle Q.evolutionModel D.Point)) z := by
  let S := Coordinates.State Q.ModelSpace
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hw := (φ.stateChart D).map_source hs
  have hχ := (φ.stateChart_contMDiffAt z hz).of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)
  have ha := (φ.extendAcceleration_contDiffOn a _ hw).contDiffAt
    ((φ.stateChart D).open_target.mem_nhds hw)
  have hfield : ContDiffAt ℝ 1 (Coordinates.field (φ.extendAcceleration a)) (φ.stateChart D z) :=
    contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk ha)
  have hmk : ContMDiff 𝓘(ℝ, S × S) 𝓘(ℝ, S).tangent ∞
      (fun p : S × S => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, S) S)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, S)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  have hsection : ContMDiffAt Q.evolutionModel 𝓘(ℝ, S).tangent 1
      (fun y : D.Point => (⟨φ.stateChart D y, Coordinates.field (φ.extendAcceleration a)
        (φ.stateChart D y)⟩ : TangentBundle 𝓘(ℝ, S) S)) z :=
    ((hmk.of_le (by norm_num)).contMDiffAt).comp z (hχ.prodMk_space (hfield.contMDiffAt.comp z hχ))
  have hT := tangentMap_contMDiffOn_open (φ.stateChart_symm_smooth D) (φ.stateChart D).open_target
  have htz := (hT ⟨φ.stateChart D z,
    Coordinates.field (φ.extendAcceleration a) (φ.stateChart D z)⟩ hw).contMDiffAt
    (((φ.stateChart D).open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hw)
  have hcomp := (htz.of_le (show (1 : ℕ∞ω) ≤ ∞ by norm_num)).comp z hsection
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(φ.stateChart D).open_source.mem_nhds hs] with y hy
  apply Bundle.TotalSpace.ext ((φ.stateChart D).left_inv hy).symm
  rfl

end AOCM.ConfigurationChart
