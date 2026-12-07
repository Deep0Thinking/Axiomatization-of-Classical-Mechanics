/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.StateConnector

/-!
# Coordinate characterization of the state connection operator
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q) {D : EvolutionDomain Q}

/-- The connection term before taking its chart components. -/
def connectionTerm (conn : ReferenceConnection Q) (z : D.Point) : Q.Velocity (D.configuration z) :=
  ∑ j, φ.velocityComponent j z • conn.cov (φ.coordinateVector j) (D.configuration z) (D.velocity z)

theorem connectionTerm_contMDiffAt (conn : ReferenceConnection Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, φ.connectionTerm conn y⟩ : Q.KinematicState)) z := by
  have hbase := (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)) z
  apply D.vector_contMDiffAt_sum Finset.univ
  intro j _
  apply D.vector_contMDiffAt_smul _ _ z ((φ.velocityComponent_contMDiffAt j z hz).of_le (by simp))
  exact (((((conn.cov_contMDiffOn (φ.coordinateVector j) φ.chart.source φ.chart.open_source
    (φ.coordinateVector_smooth j)) (D.configuration z) hz).contMDiffAt
      (φ.chart.open_source.mem_nhds hz)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp z hbase).clm_bundle_apply
          (D.velocity_smooth.of_le (by simp) z)

/-- Coordinate acceleration is the free component after the second-order constraint. -/
theorem connector_eq (conn : ReferenceConnection Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (w : TangentSpace Q.evolutionModel z)
    (hw : mfderiv Q.evolutionModel Q.model D.configuration z w = D.velocity z) :
    conn.connector z w = φ.connectionTerm conn z +
      ∑ j, (φ.stateDerivative z w).2.2 j • φ.coordinateVector j (D.configuration z) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have he : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hY (j : Fin Q.dim) := ((φ.coordinateVector_smooth j (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hf (j : Fin Q.dim) := (φ.velocityComponent_contMDiffAt j z hz).mdifferentiableAt (by simp)
  have hexp : ∀ᶠ y in 𝓝 z, D.velocity y =
      ∑ j, φ.velocityComponent j y • φ.coordinateVector j (D.configuration y) := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds hz)] with y hy
    exact φ.coordinateVector_expansion (D.configuration y) hy (D.velocity y)
  have h := conn.localStateDerivative_expansion e b D.velocity φ.coordinateVector
    φ.velocityComponent z w he hY hf hexp
  simpa only [hw, EvolutionDomain.scalarRate, φ.velocityComponent_derivative _ z hz w,
    Finset.sum_add_distrib, connectionTerm, ReferenceConnection.connector, e, b] using h

theorem derivative_coordinateVector_sum (q : Q.Carrier) (hq : q ∈ φ.chart.source)
    (a : Q.ModelSpace) :
    mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q
      (∑ j, a j • φ.coordinateVector j q) = a := by
  simp only [map_sum, map_smul, φ.derivative_coordinateVector _ q hq]
  exact (EuclideanSpace.basisFun (Fin Q.dim) ℝ).sum_repr a

/-- The actual tangent-vector acceleration has coordinate components a+C(u,u). -/
theorem connector_coordinates (conn : ReferenceConnection Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (w : TangentSpace Q.evolutionModel z)
    (hw : mfderiv Q.evolutionModel Q.model D.configuration z w = D.velocity z) :
    (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (conn.connector z w)) =
      (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (φ.connectionTerm conn z)) +
        (φ.stateDerivative z w).2.2 := by
  rw [φ.connector_eq conn z hz w hw, map_add, φ.derivative_coordinateVector_sum _ hz]

/-- A pure configuration direction differentiates the base in that direction. -/
theorem configurationDirection_base (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim)
    (w : TangentSpace Q.evolutionModel z)
    (hw : φ.stateDerivative z w = (0, (EuclideanSpace.single i 1, 0))) :
    mfderiv Q.evolutionModel Q.model D.configuration z w =
      φ.coordinateVector i (D.configuration z) := by
  apply (show φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) from
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩).mfderiv_injective hz
  rw [← φ.stateDerivative_configuration z hz w, hw, φ.derivative_coordinateVector i _ hz]
  simp [EuclideanSpace.basisFun_apply]

/-- A torsion-free connector in a pure configuration direction differentiates the coordinate vector along the velocity. -/
theorem connector_configurationDirection (conn : ReferenceConnection Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim)
    (w : TangentSpace Q.evolutionModel z)
    (hw : φ.stateDerivative z w = (0, (EuclideanSpace.single i 1, 0))) :
    conn.connector z w = conn.cov (φ.coordinateVector i) (D.configuration z) (D.velocity z) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have he : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hY (j : Fin Q.dim) := ((φ.coordinateVector_smooth j (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hf (j : Fin Q.dim) := (φ.velocityComponent_contMDiffAt j z hz).mdifferentiableAt (by simp)
  have hexp : ∀ᶠ y in 𝓝 z, D.velocity y =
      ∑ j, φ.velocityComponent j y • φ.coordinateVector j (D.configuration y) := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds hz)] with y hy
    exact φ.coordinateVector_expansion (D.configuration y) hy (D.velocity y)
  have h := conn.localStateDerivative_expansion e b D.velocity φ.coordinateVector
    φ.velocityComponent z w he hY hf hexp
  simp only [EvolutionDomain.scalarRate, φ.velocityComponent_derivative _ z hz w,
    hw, PiLp.zero_apply, zero_smul, add_zero, φ.configurationDirection_base z hz i w hw] at h
  change conn.connector z w = _ at h
  rw [h]
  simp_rw [φ.cov_coordinateVector_symmetric conn i _ _ hz]
  rw [φ.coordinateVector_expansion (D.configuration z) hz (D.velocity z), map_sum]
  simp only [map_smul]
  rfl


end AOCM.ConfigurationChart

namespace AOCM.ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {D : EvolutionDomain Q}

/-- On an evolution law the connection operator agrees with the maximal-motion definition. -/
theorem lawAcceleration_eq_connector (Γ : SecondOrderField D) (z : D.Point) :
    conn.lawAcceleration Γ z = conn.connector z (Γ.toFun z) := by
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source Q.ModelSpace (D.configuration z)
  rw [conn.lawAcceleration_eq_local Γ φ z hz, φ.connector_eq conn z hz _ (Γ.configuration_component z)]
  simp only [ConfigurationChart.localLawAcceleration, ConfigurationChart.connectionTerm,
    Finset.sum_add_distrib]

/-- The second-order conditions and covariant acceleration determine the state tangent vector. -/
theorem connector_injective_secondOrder (z : D.Point) (w v : TangentSpace Q.evolutionModel z)
    (hwt : mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z w = (1 : ℝ))
    (hvt : mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z v = (1 : ℝ))
    (hwq : mfderiv Q.evolutionModel Q.model D.configuration z w = D.velocity z)
    (hvq : mfderiv Q.evolutionModel Q.model D.configuration z v = D.velocity z)
    (h : conn.connector z w = conn.connector z v) : w = v := by
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source Q.ModelSpace (D.configuration z)
  have hc : (show Q.ModelSpace from
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (conn.connector z w)) =
      (show Q.ModelSpace from
        mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) (conn.connector z v)) :=
    congrArg (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)) h
  rw [φ.connector_coordinates conn z hz w hwq, φ.connector_coordinates conn z hz v hvq] at hc
  have ha := add_left_cancel hc
  apply φ.stateChart_derivative_injective D z hz
  change φ.stateDerivative z w = φ.stateDerivative z v
  apply Prod.ext
  · rw [φ.stateDerivative_time z hz w, φ.stateDerivative_time z hz v, hwt, hvt]
  · apply Prod.ext
    · rw [φ.stateDerivative_configuration z hz w, φ.stateDerivative_configuration z hz v, hwq, hvq]
    · exact ha

end AOCM.ReferenceConnection
