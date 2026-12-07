/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.LocalLaw
public import AOCM.Force.ConnectorCoordinates

/-!
# Constructing a law from prescribed covariant acceleration

Subtract the connection term in each chart, pull back the local second-order
field, and prove overlap agreement using the intrinsic connection operator.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q) {D : EvolutionDomain Q}
  (conn : ReferenceConnection Q) (A : (z : D.Point) → Q.Velocity (D.configuration z))
  (hA : ContMDiff Q.evolutionModel Q.model.tangent 1
    (fun z => (⟨D.configuration z, A z⟩ : Q.KinematicState)))

def correctedAcceleration (z : D.Point) : Q.Velocity (D.configuration z) :=
  A z - φ.connectionTerm conn z

include hA in
theorem correctedAcceleration_contMDiffAt (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, φ.correctedAcceleration conn A y⟩ : Q.KinematicState)) z := by
  have h := D.vector_contMDiffAt_add A (fun y => (-1 : ℝ) • φ.connectionTerm conn y) z (hA z)
    (D.vector_contMDiffAt_smul (fun _ => (-1 : ℝ)) _ z contMDiffAt_const
      (φ.connectionTerm_contMDiffAt conn z hz))
  simpa only [correctedAcceleration, sub_eq_add_neg, neg_one_smul] using h

def accelerationFromVectorAt (z : D.Point) : Q.ModelSpace :=
  mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (φ.correctedAcceleration conn A z)

include hA in
theorem accelerationFromVectorAt_contMDiffAt (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, Q.ModelSpace) 1 (φ.accelerationFromVectorAt conn A) z := by
  have hs : (⟨D.configuration z, φ.correctedAcceleration conn A z⟩ : Q.KinematicState) ∈
      φ.kinematicChart.source := by
    simpa only [φ.kinematicChart_source, Set.mem_preimage] using hz
  have hk := (((φ.kinematicChart_smooth _ hs).contMDiffAt
    (φ.kinematicChart.open_source.mem_nhds hs)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp z
      (φ.correctedAcceleration_contMDiffAt conn A hA z hz)
  exact contDiff_snd.contDiffAt.contMDiffAt.comp z hk

/-- The required C¹ acceleration, on exactly the admitted coordinate image. -/
def accelerationFromVector : φ.CoordinateAcceleration (D := D) :=
  ⟨fun w => φ.accelerationFromVectorAt conn A ((φ.stateChart D).symm w), by
    intro w
    have hz := (φ.mem_stateChart_source D _).mp ((φ.stateChart D).map_target w.property)
    have hi := ((φ.stateChart_symm_smooth D _ w.property).contMDiffAt
      ((φ.stateChart D).open_target.mem_nhds w.property)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
    exact (φ.accelerationFromVectorAt_contMDiffAt conn A hA _ hz).comp w
      (hi.comp w (contMDiff_subtype_val w))⟩

theorem accelerationFromVector_at_state (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    φ.accelerationFromVector conn A hA (φ.coordinateState z hz) = φ.accelerationFromVectorAt conn A z := by
  change φ.accelerationFromVectorAt conn A ((φ.stateChart D).symm (φ.stateChart D z)) = _
  rw [(φ.stateChart D).left_inv ((φ.mem_stateChart_source D z).mpr hz)]

theorem fieldFromVector_secondOrder (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z
        (φ.localField (φ.accelerationFromVector conn A hA) z) = (1 : ℝ) ∧
      mfderiv Q.evolutionModel Q.model D.configuration z
        (φ.localField (φ.accelerationFromVector conn A hA) z) = D.velocity z := by
  apply (φ.secondOrder_components_iff z hz _).mp
  rw [φ.localField_coordinates _ z hz]
  exact ⟨rfl, rfl⟩

/-- Subtracting the connection term gives exactly the prescribed intrinsic acceleration. -/
theorem fieldFromVector_connector (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    conn.connector z (φ.localField (φ.accelerationFromVector conn A hA) z) = A z := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  apply he.mfderiv_injective hz
  change (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
    (conn.connector z (φ.localField (φ.accelerationFromVector conn A hA) z))) =
      (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (A z))
  rw [φ.connector_coordinates conn z hz _ (φ.fieldFromVector_secondOrder conn A hA z hz).2,
    φ.localField_coordinates _ z hz]
  change (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (φ.connectionTerm conn z)) +
    φ.accelerationFromVector conn A hA (φ.coordinateState z hz) = _
  rw [φ.accelerationFromVector_at_state conn A hA z hz]
  unfold accelerationFromVectorAt correctedAcceleration
  rw [map_sub]
  abel

end AOCM.ConfigurationChart

namespace AOCM.ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {D : EvolutionDomain Q}
  (A : (z : D.Point) → Q.Velocity (D.configuration z))
  (hA : ContMDiff Q.evolutionModel Q.model.tangent 1
    (fun z => (⟨D.configuration z, A z⟩ : Q.KinematicState)))

/-- Local constructions agree without adding any chart compatibility premise. -/
theorem fieldFromVector_overlap (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    φ.localField (φ.accelerationFromVector conn A hA) z =
      ψ.localField (ψ.accelerationFromVector conn A hA) z := by
  have hp := φ.fieldFromVector_secondOrder conn A hA z hφ
  have hs := ψ.fieldFromVector_secondOrder conn A hA z hψ
  apply conn.connector_injective_secondOrder z _ _ hp.1 hs.1 hp.2 hs.2
  rw [φ.fieldFromVector_connector conn A hA z hφ, ψ.fieldFromVector_connector conn A hA z hψ]

def fieldFromVector (z : D.Point) : TangentSpace Q.evolutionModel z :=
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  φ.localField (φ.accelerationFromVector conn A hA) z

theorem fieldFromVector_eq_local (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    conn.fieldFromVector A hA z = φ.localField (φ.accelerationFromVector conn A hA) z :=
  conn.fieldFromVector_overlap A hA _ φ z (mem_chart_source _ _) hz

theorem fieldFromVector_regular : ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
    (fun z => (⟨z, conn.fieldFromVector A hA z⟩ : TangentBundle Q.evolutionModel D.Point)) := by
  intro z
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
  apply (φ.localField_contMDiffAt (φ.accelerationFromVector conn A hA) z hz).congr_of_eventuallyEq
  filter_upwards [(φ.stateChart D).open_source.mem_nhds ((φ.mem_stateChart_source D z).mpr hz)] with y hy
  exact congrArg (fun w => (⟨y, w⟩ : TangentBundle Q.evolutionModel D.Point))
    (conn.fieldFromVector_eq_local A hA φ y ((φ.mem_stateChart_source D y).mp hy))

theorem fieldFromVector_secondOrder (z : D.Point) :
    mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z (conn.fieldFromVector A hA z) = (1 : ℝ) ∧
      mfderiv Q.evolutionModel Q.model D.configuration z (conn.fieldFromVector A hA z) = D.velocity z :=
  (ConfigurationChart.centeredAt (D.configuration z)).fieldFromVector_secondOrder conn A hA z
    (mem_chart_source _ _)

/-- Every C¹ prescribed covariant acceleration determines a genuine second-order law. -/
def lawFromVector : SecondOrderField D where
  toEvolutionField := {
    toFun := conn.fieldFromVector A hA
    time_component := fun z => (conn.fieldFromVector_secondOrder A hA z).1 }
  regular := conn.fieldFromVector_regular A hA
  configuration_component := fun z => (conn.fieldFromVector_secondOrder A hA z).2

theorem lawFromVector_acceleration (z : D.Point) :
    conn.lawAcceleration (conn.lawFromVector A hA) z = A z := by
  rw [conn.lawAcceleration_eq_connector]
  exact (ConfigurationChart.centeredAt (D.configuration z)).fieldFromVector_connector conn A hA z
    (mem_chart_source _ _)

omit A hA in
/-- Covariant acceleration, with the fixed connection, identifies the evolution law. -/
theorem lawAcceleration_injective : Function.Injective (conn.lawAcceleration (D := D)) := by
  intro Γ Δ h
  apply SecondOrderField.ext
  funext z
  apply conn.connector_injective_secondOrder z _ _ (Γ.time_component z) (Δ.time_component z)
    (Γ.configuration_component z) (Δ.configuration_component z)
  rw [← conn.lawAcceleration_eq_connector Γ z, ← conn.lawAcceleration_eq_connector Δ z, h]

end AOCM.ReferenceConnection
