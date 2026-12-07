/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.MaximalMotion
public import AOCM.Force.StateRegularity

/-!
# Covariant acceleration of an evolution law

The covariant acceleration of a second-order field is implemented using the proved maximal motion. The local
formula then proves C¹ regularity and agreement with every motion (A.4–A.5).
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- Compatibility packaging of the evolution data and its second-order certificate. -/
def model (Γ : SecondOrderField D) : MechanicalModel := MechanicalModel.mk Q D Γ

end SecondOrderField

namespace MaximalMotion

variable (M : MechanicalModel) (z : M.domain.Point)

/-- The state's recorded time belongs to its maximal motion domain by local existence. -/
def initialTime : (interval M z).Point := ⟨M.domain.time z, initial_time_mem M z⟩

theorem state_initialTime : (motion M z).admissibleHistory.stateHistory (initialTime M z) = z :=
  (motion M z).state_at_initial (hasInitialState M z) _ rfl

end MaximalMotion

namespace EvolutionDomain

variable {Q : ConfigurationManifold} (D : EvolutionDomain Q)

/-- Transport a tangent vector only along a proved equality of its recorded states. -/
def transportVector {z w : D.Point} (h : z = w) (v : Q.Velocity (D.configuration z)) :
    Q.Velocity (D.configuration w) := h ▸ v

theorem transportVector_family (A : (z : D.Point) → Q.Velocity (D.configuration z))
    {z w : D.Point} (h : z = w) : D.transportVector h (A z) = A w := by
  cases h
  rfl

end EvolutionDomain

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {D : EvolutionDomain Q}

/-- Evaluate covariant acceleration on the maximal motion through the state. -/
def lawAcceleration (Γ : SecondOrderField D) (z : D.Point) : Q.Velocity (D.configuration z) :=
  D.transportVector (MaximalMotion.state_initialTime Γ.model z)
    (conn.acceleration (MaximalMotion.motion Γ.model z).admissibleHistory.history
      (MaximalMotion.initialTime Γ.model z))

/-- The maximal-motion definition agrees with the local state formula in any chart. -/
theorem lawAcceleration_eq_local (Γ : SecondOrderField D) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    conn.lawAcceleration Γ z = φ.localLawAcceleration conn Γ z := by
  let γ := MaximalMotion.motion Γ.model z
  let t := MaximalMotion.initialTime Γ.model z
  have hs : γ.admissibleHistory.stateHistory t = z := MaximalMotion.state_initialTime Γ.model z
  have ht : γ.admissibleHistory.history t ∈ φ.chart.source := by
    change D.configuration (γ.admissibleHistory.stateHistory t) ∈ φ.chart.source
    rw [hs]
    exact hz
  have ha := φ.motion_acceleration_eq_local conn Γ γ.admissibleHistory γ.equation t ht
  change D.transportVector hs (conn.acceleration γ.admissibleHistory.history t) = _
  rw [ha]
  exact D.transportVector_family (φ.localLawAcceleration conn Γ) hs

/-- Restriction of the law's acceleration is the motion's actual acceleration. -/
theorem lawAcceleration_on_motion (Γ : SecondOrderField D) {I : TimeInterval}
    (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ) (t : I.Point) :
    conn.lawAcceleration Γ (γ.stateHistory t) = conn.acceleration γ.history t := by
  let φ := ConfigurationChart.centeredAt (γ.history t)
  have ht : γ.history t ∈ φ.chart.source := mem_chart_source Q.ModelSpace (γ.history t)
  rw [conn.lawAcceleration_eq_local Γ φ (γ.stateHistory t) ht]
  exact (φ.motion_acceleration_eq_local conn Γ γ hγ t ht).symm

/-- The maximal-motion construction is C¹ as a tangent family on D. -/
theorem lawAcceleration_contMDiff (Γ : SecondOrderField D) :
    ContMDiff Q.evolutionModel Q.model.tangent 1
      (fun z => (⟨D.configuration z, conn.lawAcceleration Γ z⟩ : Q.KinematicState)) := by
  intro z
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source Q.ModelSpace (D.configuration z)
  apply (φ.localLawAcceleration_contMDiffAt conn Γ z hz).congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
    (φ.chart.open_source.mem_nhds hz)] with y hy
  exact congrArg (fun v => (⟨D.configuration y, v⟩ : Q.KinematicState))
    (conn.lawAcceleration_eq_local Γ φ y hy)

/-- The covariant-acceleration component formula, at an admitted state in any smooth chart. -/
theorem lawAcceleration_components (Γ : SecondOrderField D) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) (k : Fin Q.dim) :
    (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
      (conn.lawAcceleration Γ z)) k =
      (φ.acceleration Γ (φ.coordinateState z hz)) k +
        ∑ i, ∑ j, φ.connectionCoefficient conn i j k (φ.chart (D.configuration z)) *
          φ.velocityComponent i z * φ.velocityComponent j z := by
  rw [conn.lawAcceleration_eq_local Γ φ z hz]
  exact φ.localLawAcceleration_components conn Γ z hz k

/-- The same covariant-acceleration formula on the coordinate-state domain. -/
theorem lawAcceleration_coordinate_components (Γ : SecondOrderField D) (φ : ConfigurationChart Q)
    (w : φ.coordinateDomain (D := D)) (k : Fin Q.dim) :
    (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart
      (D.configuration ((φ.stateChart D).symm w))
      (conn.lawAcceleration Γ ((φ.stateChart D).symm w))) k =
      (φ.acceleration Γ w) k +
        ∑ i, ∑ j, φ.connectionCoefficient conn i j k w.val.2.1 * w.val.2.2 i * w.val.2.2 j := by
  let z := (φ.stateChart D).symm w
  have hz : D.configuration z ∈ φ.chart.source :=
    (φ.mem_stateChart_source D z).mp ((φ.stateChart D).map_target w.property)
  have hs : φ.stateChart D z = w.val := (φ.stateChart D).right_inv w.property
  have hw : φ.coordinateState z hz = w := Subtype.ext hs
  have hq : φ.chart (D.configuration z) = w.val.2.1 := congrArg (fun s => s.2.1) hs
  have hv (i : Fin Q.dim) : φ.velocityComponent i z = w.val.2.2 i :=
    congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2 i) hs
  have h := conn.lawAcceleration_components Γ φ z hz k
  simpa only [hw, hq, hv] using h

/-- Two chart formulas give the same tangent vector wherever both charts are valid. -/
theorem localLawAcceleration_overlap (Γ : SecondOrderField D) (φ ψ : ConfigurationChart Q)
    (z : D.Point) (hφ : D.configuration z ∈ φ.chart.source)
    (hψ : D.configuration z ∈ ψ.chart.source) :
    φ.localLawAcceleration conn Γ z = ψ.localLawAcceleration conn Γ z :=
  (conn.lawAcceleration_eq_local Γ φ z hφ).symm.trans (conn.lawAcceleration_eq_local Γ ψ z hψ)

end ReferenceConnection

end AOCM
