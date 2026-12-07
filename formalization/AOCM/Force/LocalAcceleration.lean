/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.CoordinateAcceleration

/-!
# Local acceleration of a law

The coordinate expression is evaluated at an admitted state. Its agreement
with history acceleration is proved for every motion, using only a chart
neighborhood of the evaluation point.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)
  {D : EvolutionDomain Q}

/-- A recorded velocity component in the induced state chart. -/
def velocityComponent (i : Fin Q.dim) (z : D.Point) : ℝ := (φ.stateChart D z).2.2 i

theorem velocityComponent_contMDiffAt (i : Fin Q.dim) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) ∞ (φ.velocityComponent i) z :=
  ((PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i).contMDiff (n := ∞) _).comp z
    ((contDiff_snd.snd).contDiffAt.contMDiffAt.comp z (φ.stateChart_contMDiffAt z hz))

/-- The state-chart derivative differentiates each velocity component. -/
theorem velocityComponent_derivative (i : Fin Q.dim) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (w : TangentSpace Q.evolutionModel z) :
    mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) (φ.velocityComponent i) z w =
      (φ.stateDerivative z w).2.2 i := by
  let L : Coordinates.State Q.ModelSpace →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ Q.ModelSpace Q.ModelSpace).comp
        (ContinuousLinearMap.snd ℝ ℝ (Q.ModelSpace × Q.ModelSpace)))
  have h := mfderiv_comp z ((L.contMDiff (n := 1)).mdifferentiable (by norm_num) (φ.stateChart D z))
    ((φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact congrArg (fun A => A w) h

/-- Covariant acceleration reconstructed locally from the state and the law. -/
def localLawAcceleration (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    (z : D.Point) : Q.Velocity (D.configuration z) :=
  ∑ j, (φ.velocityComponent j z •
      conn.cov (φ.coordinateVector j) (D.configuration z) (D.velocity z) +
    (φ.stateDerivative z (Γ.toFun z)).2.2 j • φ.coordinateVector j (D.configuration z))

/-- The state equation identifies the local expression with the motion's actual acceleration. -/
theorem motion_acceleration_eq_local (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ) (t : I.Point)
    (ht : γ.history t ∈ φ.chart.source) :
    conn.acceleration γ.history t = φ.localLawAcceleration conn Γ (γ.stateHistory t) := by
  let f (j : Fin Q.dim) := φ.velocityComponent (D := D) j ∘ γ.stateHistory
  have hY (j : Fin Q.dim) := ((φ.coordinateVector_smooth j (γ.history t) ht).contMDiffAt
    (φ.chart.open_source.mem_nhds ht)).mdifferentiableAt (by simp)
  have hf (j : Fin Q.dim) := ((φ.velocityComponent_contMDiffAt j (γ.stateHistory t) ht).mdifferentiableAt (by simp)).comp t (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t)
  have he : ∀ᶠ s in 𝓝 t, γ.history.velocityField.toFun s =
      ∑ j, f j s • φ.coordinateVector j (γ.history s) := by
    filter_upwards [γ.history.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds ht)] with s hs
    exact φ.coordinateVector_expansion (γ.history s) hs (γ.history.velocity s)
  have hd (j : Fin Q.dim) : TimeInterval.scalarDeriv (f j) t =
      (φ.stateDerivative (γ.stateHistory t) (Γ.toFun (γ.stateHistory t))).2.2 j := by
    unfold TimeInterval.scalarDeriv
    rw [show f j = φ.velocityComponent j ∘ γ.stateHistory from rfl,
      mfderiv_comp t ((φ.velocityComponent_contMDiffAt j (γ.stateHistory t) ht).mdifferentiableAt (by simp))
        (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t)]
    change mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) (φ.velocityComponent j) (γ.stateHistory t)
      (mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel γ.stateHistory t (1 : ℝ)) = _
    rw [hγ t, φ.velocityComponent_derivative j (γ.stateHistory t) ht]
  have h := conn.along_expansion γ.history.velocityField φ.coordinateVector f t hY hf he
  simpa only [hd, ReferenceConnection.acceleration, localLawAcceleration, f,
    Function.comp_apply, AdmissibleHistory.stateHistory_configuration,
    AdmissibleHistory.stateHistory_velocity] using h

/-- The local expression has the paper's acceleration plus quadratic connection components. -/
theorem localLawAcceleration_components (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) (k : Fin Q.dim) :
    (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
      (φ.localLawAcceleration conn Γ z)) k =
      (φ.acceleration Γ (φ.coordinateState z hz)) k +
        ∑ i, ∑ j, φ.connectionCoefficient conn i j k (φ.chart (D.configuration z)) *
          φ.velocityComponent i z * φ.velocityComponent j z := by
  classical
  let l : Q.Velocity (D.configuration z) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) k).comp
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z))
  have hd (j : Fin Q.dim) :
      l (conn.cov (φ.coordinateVector j) (D.configuration z) (D.velocity z)) =
        ∑ i, φ.velocityComponent i z *
          φ.connectionCoefficient conn i j k (φ.chart (D.configuration z)) := by
    conv_lhs => rw [φ.coordinateVector_expansion (D.configuration z) hz (D.velocity z)]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [φ.connectionCoefficient_at conn i j k (D.configuration z) hz]
    rfl
  have hb (j : Fin Q.dim) : l (φ.coordinateVector j (D.configuration z)) =
      if j = k then 1 else 0 := by
    change (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
      (φ.coordinateVector j (D.configuration z))) k = _
    rw [φ.derivative_coordinateVector j (D.configuration z) hz]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  change l (φ.localLawAcceleration conn Γ z) = _
  simp only [localLawAcceleration, map_sum, map_add, map_smul, smul_eq_mul, hd, hb,
    Finset.sum_add_distrib]
  rw [φ.acceleration_at_state]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [add_comm]
  apply congrArg ((φ.stateDerivative z (Γ.toFun z)).2.2 k + ·)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end AOCM.ConfigurationChart
