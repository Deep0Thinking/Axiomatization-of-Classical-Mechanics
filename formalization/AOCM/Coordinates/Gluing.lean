/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.LocalLaw
public import AOCM.Dynamics.LocalMotion

/-!
# Gluing compatible coordinate accelerations

Gluing compatible second-order fields (`prop:gluing-laws`). A chart family covers the admitted states, and each C¹
acceleration is defined on precisely that chart's coordinate image. The
explicit second-derivative compatibility rule produces one unique global law.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM

universe v

/-- A family of smooth configuration charts and coordinate-domain accelerations covering D. -/
structure CoordinateLawCover {Q : ConfigurationManifold} (D : EvolutionDomain Q) where
  Index : Type v
  chart : Index → ConfigurationChart Q
  covers : ∀ z : D.Point, ∃ i, D.configuration z ∈ (chart i).chart.source
  acceleration : (i : Index) → (chart i).CoordinateAcceleration (D := D)

namespace CoordinateLawCover

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (A : CoordinateLawCover D)

/-- Compatibility is the paper's explicit acceleration transformation formula. -/
def Compatible : Prop :=
  ∀ (i j : A.Index) (z : D.Point)
    (hi : D.configuration z ∈ (A.chart i).chart.source)
    (hj : D.configuration z ∈ (A.chart j).chart.source),
    A.acceleration j ((A.chart j).coordinateState z hj) =
      fderiv ℝ ((A.chart i).transition (A.chart j)) ((A.chart i).chart (D.configuration z))
        (A.acceleration i ((A.chart i).coordinateState z hi)) +
      fderiv ℝ (fderiv ℝ ((A.chart i).transition (A.chart j)))
        ((A.chart i).chart (D.configuration z))
        ((A.chart i).stateChart D z).2.2 ((A.chart i).stateChart D z).2.2

/-- Compatible coordinate formulas represent the same tangent vector on every overlap. -/
theorem localField_eq (hA : A.Compatible) (i j : A.Index) (z : D.Point)
    (hi : D.configuration z ∈ (A.chart i).chart.source)
    (hj : D.configuration z ∈ (A.chart j).chart.source) :
    (A.chart i).localField (A.acceleration i) z = (A.chart j).localField (A.acceleration j) z := by
  apply (A.chart j).stateChart_derivative_injective D z hj
  change (A.chart j).stateDerivative z _ = (A.chart j).stateDerivative z _
  rw [(A.chart j).localField_coordinates (A.acceleration j) z hj,
    (A.chart i).secondOrder_transition (A.chart j) z _ hi hj _
      ((A.chart i).localField_coordinates (A.acceleration i) z hi), hA i j z hi hj]

/-- A chart containing the specified admitted state. Its selection is auxiliary. -/
def chosenChart (z : D.Point) : A.Index := Classical.choose (A.covers z)

theorem chosenChart_mem (z : D.Point) :
    D.configuration z ∈ (A.chart (A.chosenChart z)).chart.source := Classical.choose_spec (A.covers z)

/-- The candidate field, using a chart selected separately at each point. -/
def gluedField (z : D.Point) : TangentSpace Q.evolutionModel z :=
  (A.chart (A.chosenChart z)).localField (A.acceleration (A.chosenChart z)) z

/-- The field agrees with every local representative, so chart selection has no effect. -/
theorem gluedField_eq_local (hA : A.Compatible) (i : A.Index) (z : D.Point)
    (hi : D.configuration z ∈ (A.chart i).chart.source) :
    A.gluedField z = (A.chart i).localField (A.acceleration i) z :=
  A.localField_eq hA (A.chosenChart z) i z (A.chosenChart_mem z) hi

/-- Local agreement on open chart sources proves C¹ regularity of the global section. -/
theorem gluedField_regular (hA : A.Compatible) :
    ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
      (fun z => (⟨z, A.gluedField z⟩ : TangentBundle Q.evolutionModel D.Point)) := by
  intro z
  let i := A.chosenChart z
  have hi := A.chosenChart_mem z
  apply ((A.chart i).localField_contMDiffAt (A.acceleration i) z hi).congr_of_eventuallyEq
  filter_upwards [((A.chart i).stateChart D).open_source.mem_nhds
    (((A.chart i).mem_stateChart_source D z).mpr hi)] with y hy
  exact congrArg (fun w => (⟨y, w⟩ : TangentBundle Q.evolutionModel D.Point))
    (A.gluedField_eq_local hA i y (((A.chart i).mem_stateChart_source D y).mp hy))

/-- The intrinsic second-order conditions also hold locally and hence everywhere. -/
theorem gluedField_secondOrder (hA : A.Compatible) (z : D.Point) :
    mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z (A.gluedField z) = (1 : ℝ) ∧
    mfderiv Q.evolutionModel Q.model D.configuration z (A.gluedField z) = D.velocity z := by
  let i := A.chosenChart z
  have hi := A.chosenChart_mem z
  apply ((A.chart i).secondOrder_components_iff z hi (A.gluedField z)).mp
  rw [A.gluedField_eq_local hA i z hi, (A.chart i).localField_coordinates (A.acceleration i) z hi]
  exact ⟨rfl, rfl⟩

/-- The compatible coordinate accelerations define a global second-order law. -/
def law (hA : A.Compatible) : SecondOrderField D where
  toEvolutionField := {
    toFun := A.gluedField
    time_component := fun z => (A.gluedField_secondOrder hA z).1 }
  regular := A.gluedField_regular hA
  configuration_component := fun z => (A.gluedField_secondOrder hA z).2

/-- The constructed law reproduces the complete supplied map on every coordinate domain. -/
theorem law_acceleration (hA : A.Compatible) (i : A.Index) :
    (A.chart i).acceleration (A.law hA) = A.acceleration i := by
  ext w : 1
  let z := ((A.chart i).stateChart D).symm w
  have hz := ((A.chart i).mem_stateChart_source D z).mp
    (((A.chart i).stateChart D).map_target w.property)
  have hw : (A.chart i).coordinateState z hz = w :=
    Subtype.ext (((A.chart i).stateChart D).right_inv w.property)
  rw [← hw, (A.chart i).acceleration_at_state]
  change ((A.chart i).stateDerivative z (A.gluedField z)).2.2 = _
  rw [A.gluedField_eq_local hA i z hz, (A.chart i).localField_coordinates (A.acceleration i) z hz]

/-- Gluing compatible second-order fields (`prop:gluing-laws`): existence and uniqueness with the prescribed coordinate accelerations. -/
theorem existsUnique_law (hA : A.Compatible) :
    ∃! Γ : SecondOrderField D, ∀ i, (A.chart i).acceleration Γ = A.acceleration i := by
  refine ⟨A.law hA, A.law_acceleration hA, ?_⟩
  intro Γ hΓ
  apply SecondOrderField.ext
  funext z
  let i := A.chosenChart z
  have hi := A.chosenChart_mem z
  apply (A.chart i).stateChart_derivative_injective D z hi
  change (A.chart i).stateDerivative z _ = (A.chart i).stateDerivative z _
  rw [(A.chart i).stateDerivative_eq Γ z hi, (A.chart i).stateDerivative_eq (A.law hA) z hi,
    hΓ i, A.law_acceleration hA i]

/-- Any law with the supplied accelerations necessarily satisfies the compatibility formula. -/
theorem compatible_of_law (Γ : SecondOrderField D)
    (hΓ : ∀ i, (A.chart i).acceleration Γ = A.acceleration i) : A.Compatible := by
  intro i j z hi hj
  rw [← hΓ i, ← hΓ j]
  exact (A.chart i).acceleration_transform (A.chart j) Γ z hi hj

/-- Compatibility is exactly the existence of a unique law with these coordinate maps. -/
theorem compatible_iff_existsUnique_law : A.Compatible ↔
    ∃! Γ : SecondOrderField D, ∀ i, (A.chart i).acceleration Γ = A.acceleration i := by
  constructor
  · exact A.existsUnique_law
  · rintro ⟨Γ, hΓ, _⟩
    exact A.compatible_of_law Γ hΓ

omit A in
/-- The selected manifold atlas, equipped with the coordinate accelerations of a given law. -/
def ofLaw (Γ : SecondOrderField D) : CoordinateLawCover D where
  Index := Q.Carrier
  chart := ConfigurationChart.centeredAt
  covers := fun z => ⟨D.configuration z, mem_chart_source _ _⟩
  acceleration := fun q => (ConfigurationChart.centeredAt q).acceleration Γ

omit A in
/-- Existing laws supply compatible coordinate data on their actual manifold atlas. -/
theorem ofLaw_compatible (Γ : SecondOrderField D) : (ofLaw Γ).Compatible :=
  (ofLaw Γ).compatible_of_law Γ (fun _ => rfl)

omit A in
/-- The gluing construction recovers the original intrinsic law. -/
theorem ofLaw_reconstruct (Γ : SecondOrderField D) : (ofLaw Γ).law (ofLaw_compatible Γ) = Γ := by
  obtain ⟨Γ₀, hΓ₀, huniq⟩ := (ofLaw Γ).existsUnique_law (ofLaw_compatible Γ)
  exact (huniq _ ((ofLaw Γ).law_acceleration (ofLaw_compatible Γ))).trans
    (huniq Γ (fun _ => rfl)).symm

end CoordinateLawCover

end AOCM
