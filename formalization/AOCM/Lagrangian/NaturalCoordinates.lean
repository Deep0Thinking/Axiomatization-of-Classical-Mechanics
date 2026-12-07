/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Dynamics
public import AOCM.Lagrangian.NaturalBasic

/-!
# Covariant calculus of natural Lagrangians

The actual state differential of kinetic energy and metric compatibility
identify the Euler–Lagrange residual with covariant acceleration plus the
potential differential. All coordinate arguments use only a chart neighborhood
of the admitted state; no global chart or complete flow is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q) (U : SmoothPotential Q)
  {D : EvolutionDomain Q}

/-- A natural coordinate momentum component is metric pairing with its coordinate vector. -/
theorem natural_partialV_at (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    (g.naturalLagrangian U D).partialV φ i (φ.stateChart D z) =
      g.form (D.configuration z) (D.velocity z) (φ.coordinateVector i (D.configuration z)) := by
  have h := congrArg (fun p => p (φ.coordinateVector i (D.configuration z)))
    ((g.naturalLagrangian U D).momentum_coordinate φ z hz)
  rw [g.natural_momentum] at h
  change _ = (g.naturalLagrangian U D).coordinateMomentum φ (φ.stateChart D z)
    (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
      (φ.coordinateVector i (D.configuration z))) at h
  rw [φ.derivative_coordinateVector i _ hz] at h
  simpa [Lagrangian.partialV, Lagrangian.coordinateMomentum, EuclideanSpace.basisFun_apply] using h.symm

end AOCM.MassMetric

namespace AOCM.SmoothPotential
variable {Q : ConfigurationManifold} (U : SmoothPotential Q) {D : EvolutionDomain Q}

/-- A state direction with fixed time differentiates only the configuration dependence. -/
theorem onStates_scalarRate_of_time_zero (z : D.Point) (w : TangentSpace Q.evolutionModel z)
    (ht : mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z w = 0) :
    D.scalarRate (U.onStates D) z w = U.toPotential.configurationDifferential
      (D.time z) (D.configuration z) (mfderiv Q.evolutionModel Q.model D.configuration z w) := by
  have htime := D.time_smooth.mdifferentiable (by simp) z
  have hq := D.configuration_smooth.mdifferentiable (by simp) z
  have h := mfderiv_comp_apply z (U.contMDiff.mdifferentiable (by simp) _)
    (htime.prodMk hq) w
  rw [mfderiv_prodMk htime hq] at h
  change D.scalarRate (U.onStates D) z w =
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (D.time z, D.configuration z)
      (mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z w,
       mfderiv Q.evolutionModel Q.model D.configuration z w) at h
  rw [ht] at h
  exact h

end AOCM.SmoothPotential

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q) (U : SmoothPotential Q)
  {D : EvolutionDomain Q}

/-- The configuration partial of a natural Lagrangian separates its connection and potential terms. -/
theorem natural_partialX_at (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (φ : ConfigurationChart Q) (z : D.Point) (hz : D.configuration z ∈ φ.chart.source)
    (i : Fin Q.dim) :
    (g.naturalLagrangian U D).partialX φ i (φ.stateChart D z) =
      g.form (D.configuration z) (D.velocity z)
        (conn.cov (φ.coordinateVector i) (D.configuration z) (D.velocity z)) -
      U.toPotential.configurationDifferential (D.time z) (D.configuration z)
        (φ.coordinateVector i (D.configuration z)) := by
  obtain ⟨w, hw⟩ := φ.exists_configurationDirection z hz i
  have hbase := φ.configurationDirection_base z hz i w hw
  have htime : mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z w = 0 := by
    rw [← φ.stateDerivative_time z hz w, hw]
  have hd := (g.naturalLagrangian U D).scalarRate_eq_inChart_derivative φ z hz w
  rw [hw] at hd
  change D.scalarRate (g.naturalLagrangian U D) z w =
    (g.naturalLagrangian U D).partialX φ i (φ.stateChart D z) at hd
  rw [← hd]
  have hsub := congrArg (fun A : TangentSpace Q.evolutionModel z →L[ℝ] ℝ => A w)
    (mvfderiv_sub (g.kineticEnergy_smooth.mdifferentiable (by simp) z)
      ((U.onStates_smooth D).mdifferentiable (by simp) z))
  change D.scalarRate (g.naturalLagrangian U D) z w =
    D.scalarRate (g.kineticEnergy D) z w - D.scalarRate (U.onStates D) z w at hsub
  rw [hsub, g.compatible_kinetic_scalarRate conn hc,
    φ.connector_configurationDirection conn z hz i w hw,
    U.onStates_scalarRate_of_time_zero z w htime, hbase]

/-- The derivative of natural momentum is covariant acceleration paired with a coordinate vector, plus its frame variation. -/
theorem natural_partialV_derivative (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (φ : ConfigurationChart Q) (Γ : SecondOrderField D) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    fderiv ℝ ((g.naturalLagrangian U D).partialV φ i) (φ.stateChart D z)
      (φ.stateDerivative z (Γ.toFun z)) =
      g.form (D.configuration z) (conn.lawAcceleration Γ z) (φ.coordinateVector i (D.configuration z)) +
      g.form (D.configuration z) (D.velocity z)
        (conn.cov (φ.coordinateVector i) (D.configuration z) (D.velocity z)) := by
  let L := g.naturalLagrangian U D
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hP := ((L.partialV_contDiffAt φ ((φ.stateChart D).map_source hs) i).differentiableAt
    (by simp)).mdifferentiableAt
  have hφ := (φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z hP hφ (Γ.toFun z)
  rw [mfderiv_eq_fderiv] at hd
  change D.scalarRate (L.partialV φ i ∘ (φ.stateChart D)) z (Γ.toFun z) =
    fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z (Γ.toFun z)) at hd
  rw [← hd]
  have heq : L.partialV φ i ∘ (φ.stateChart D) =ᶠ[𝓝 z]
      (fun y => g.form (D.configuration y) (D.velocity y) (φ.coordinateVector i (D.configuration y))) := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds hz)] with y hy
    exact g.natural_partialV_at U φ y hy i
  rw [D.scalarRate_congr (Γ.toFun z) heq]
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have he : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hE := ((φ.coordinateVector_smooth i (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have hv := D.velocity_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z
  have hEV := hE.comp z (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z)
  rw [g.compatible_pairing_rate conn hc e b D.velocity
    (fun y => φ.coordinateVector i (D.configuration y)) z (Γ.toFun z) he hv hEV,
    conn.localStateDerivative_restriction e b (φ.coordinateVector i) z (Γ.toFun z) he
      (hE.mdifferentiableAt (by norm_num)), Γ.configuration_component,
    conn.lawAcceleration_eq_connector]
  rfl

/-- Natural Euler–Lagrange dynamics have the force prescribed by the potential. -/
theorem natural_dynamics_acceleration (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (z : D.Point) :
    g.flat (D.configuration z)
      (conn.lawAcceleration ((g.naturalLagrangian U D).dynamics (g.natural_regular U D)) z) =
      -U.toPotential.configurationDifferential (D.time z) (D.configuration z) := by
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source Q.ModelSpace (D.configuration z)
  have hi (i : Fin Q.dim) := (g.naturalLagrangian U D).dynamics_coordinate
    (g.natural_regular U D) φ z hz i
  simp_rw [g.natural_partialV_derivative U conn hc φ _ z hz,
    g.natural_partialX_at U conn hc φ z hz] at hi
  ext v
  rw [φ.coordinateVector_expansion (D.configuration z) hz v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change g.form (D.configuration z) _ (φ.coordinateVector i (D.configuration z)) =
    -U.toPotential.configurationDifferential (D.time z) (D.configuration z)
      (φ.coordinateVector i (D.configuration z))
  linarith [hi i]

end AOCM.MassMetric
