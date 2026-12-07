/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.FullDomain
public import AOCM.Lagrangian.NaturalCoordinates

/-!
# Natural residuals on compatible state tangents

The metric-lowered connection connector equals the natural variational
residual, with the potential differential added. The kinetic specialization
uses the actual Levi–Civita connection on the full state domain.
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

/-- The natural momentum derivative identity for any tangent with the recorded configuration velocity. -/
theorem natural_partialV_tangent (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (φ : ConfigurationChart Q) (z : D.Point) (W : TangentSpace Q.evolutionModel z)
    (hW : mfderiv Q.evolutionModel Q.model D.configuration z W = D.velocity z)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    fderiv ℝ ((g.naturalLagrangian U D).partialV φ i) (φ.stateChart D z)
      (φ.stateDerivative z W) =
      g.form (D.configuration z) (conn.connector z W) (φ.coordinateVector i (D.configuration z)) +
      g.form (D.configuration z) (D.velocity z)
        (conn.cov (φ.coordinateVector i) (D.configuration z) (D.velocity z)) := by
  let L := g.naturalLagrangian U D
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hP := ((L.partialV_contDiffAt φ ((φ.stateChart D).map_source hs) i).differentiableAt
    (by simp)).mdifferentiableAt
  have hφ := (φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z hP hφ W
  rw [mfderiv_eq_fderiv] at hd
  change D.scalarRate (L.partialV φ i ∘ (φ.stateChart D)) z W =
    fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z W) at hd
  rw [← hd]
  have heq : L.partialV φ i ∘ (φ.stateChart D) =ᶠ[𝓝 z]
      (fun y => g.form (D.configuration y) (D.velocity y) (φ.coordinateVector i (D.configuration y))) := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds hz)] with y hy
    exact g.natural_partialV_at U φ y hy i
  rw [D.scalarRate_congr W heq]
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have he : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hE := ((φ.coordinateVector_smooth i (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have hv := D.velocity_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z
  have hEV := hE.comp z (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z)
  rw [g.compatible_pairing_rate conn hc e b D.velocity
    (fun y => φ.coordinateVector i (D.configuration y)) z W he hv hEV,
    conn.localStateDerivative_restriction e b (φ.coordinateVector i) z W he
      (hE.mdifferentiableAt (by norm_num)), hW]
  rfl


end AOCM.MassMetric

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q) (U : SmoothPotential Q)
  {D : EvolutionDomain Q}

/-- The natural Euler–Lagrange residual on arbitrary compatible state tangents. -/
theorem natural_residual_tangent (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (φ : ConfigurationChart Q) (z : D.Point) (hz : D.configuration z ∈ φ.chart.source)
    (W : TangentSpace Q.evolutionModel z)
    (hW : mfderiv Q.evolutionModel Q.model D.configuration z W = D.velocity z)
    (u : Q.ModelSpace) :
    fderiv ℝ ((g.naturalLagrangian U D).coordinateMomentum φ) (φ.stateChart D z)
        (φ.stateDerivative z W) u -
      (g.naturalLagrangian U D).coordinateConfigurationPartial φ (φ.stateChart D z) u =
      (g.flat (D.configuration z) (conn.connector z W) +
        U.toPotential.configurationDifferential (D.time z) (D.configuration z))
        (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)) u) := by
  let L := g.naturalLagrangian U D
  let A := fderiv ℝ (L.coordinateMomentum φ) (φ.stateChart D z) (φ.stateDerivative z W) -
    L.coordinateConfigurationPartial φ (φ.stateChart D z)
  let B := (g.flat (D.configuration z) (conn.connector z W) +
      U.toPotential.configurationDifferential (D.time z) (D.configuration z)).comp
    (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)))
  have he : A = B := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    have hy := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)
    have hp := g.natural_partialV_tangent U conn hc φ z W hW hz i
    rw [L.partialV_fderiv φ hy] at hp
    have hx := g.natural_partialX_at U conn hc φ z hz i
    have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
      ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
    have hv : mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z))
        (EuclideanSpace.basisFun (Fin Q.dim) ℝ i) = φ.coordinateVector i (D.configuration z) := by
      apply hd.mfderiv_injective hz
      rw [φ.derivative_coordinateVector i _ hz]
      have hi := congrArg (fun A => A (EuclideanSpace.basisFun (Fin Q.dim) ℝ i))
        (hd.comp_symm_deriv (φ.chart.map_source hz))
      rw [φ.chart.left_inv hz] at hi
      exact hi
    change A (EuclideanSpace.basisFun (Fin Q.dim) ℝ i) =
      (g.flat (D.configuration z) (conn.connector z W) +
        U.toPotential.configurationDifferential (D.time z) (D.configuration z))
        (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z))
          (EuclideanSpace.basisFun (Fin Q.dim) ℝ i))
    rw [hv]
    simp only [EuclideanSpace.basisFun_apply]
    change fderiv ℝ (L.coordinateMomentum φ) (φ.stateChart D z) (φ.stateDerivative z W)
        (EuclideanSpace.single i 1) - L.partialX φ i (φ.stateChart D z) =
      g.form (D.configuration z) (conn.connector z W) (φ.coordinateVector i (D.configuration z)) +
        U.toPotential.configurationDifferential (D.time z) (D.configuration z)
          (φ.coordinateVector i (D.configuration z))
    linarith
  exact congrArg (fun p => p u) he

end AOCM.MassMetric

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The natural Lagrangian with zero potential on the full state domain. -/
def kineticLagrangian : Lagrangian (Examples.fullDomain Q) :=
  g.naturalLagrangian (ContMDiffMap.const (0 : ℝ)) (Examples.fullDomain Q)

theorem kineticLagrangian_apply (z : (Examples.fullDomain Q).Point) :
    g.kineticLagrangian z = (1/2 : ℝ) * g.form z.val.2.proj z.val.2.snd z.val.2.snd := by
  change (1/2 : ℝ) * g.form z.val.2.proj z.val.2.snd z.val.2.snd - 0 = _
  exact sub_zero _

theorem kinetic_residual_tangent (φ : ConfigurationChart Q) (z : (Examples.fullDomain Q).Point)
    (hz : z.val.2.proj ∈ φ.chart.source) (W : TangentSpace Q.evolutionModel z)
    (hW : mfderiv Q.evolutionModel Q.model (Examples.fullDomain Q).configuration z W = z.val.2.snd)
    (u : Q.ModelSpace) :
    fderiv ℝ (g.kineticLagrangian.coordinateMomentum φ) (φ.stateChart (Examples.fullDomain Q) z)
        (φ.stateDerivative z W) u -
      g.kineticLagrangian.coordinateConfigurationPartial φ (φ.stateChart (Examples.fullDomain Q) z) u =
      g.form z.val.2.proj (g.leviCivita.connector z W)
        (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart z.val.2.proj) u) := by
  let U : SmoothPotential Q := ContMDiffMap.const (0 : ℝ)
  have hzero : U.toPotential.configurationDifferential z.val.1 z.val.2.proj = 0 := by
    rw [U.configurationDifferential_eq_mfderiv]
    exact mfderiv_const
  have h := g.natural_residual_tangent U g.leviCivita g.leviCivita_compatible φ z hz W hW u
  change _ = (g.flat z.val.2.proj (g.leviCivita.connector z W) +
    U.toPotential.configurationDifferential z.val.1 z.val.2.proj) _ at h
  simpa only [hzero, add_zero, U, kineticLagrangian, MassMetric.flat, EvolutionDomain.configuration] using h

end AOCM.MassMetric
