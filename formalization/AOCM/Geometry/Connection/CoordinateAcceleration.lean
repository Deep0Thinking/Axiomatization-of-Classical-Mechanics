/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Motion
public import AOCM.Geometry.Connection.CoordinateFrame
public import AOCM.Geometry.Connection.Expansion

/-!
# Covariant acceleration in configuration coordinates

The covariant-acceleration coordinate formula uses the actual derivatives of the coordinate history and the
connection coefficients of the chosen smooth configuration chart.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace IntervalCoordinates

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- Every component of the coordinate velocity is C¹. -/
theorem velocity_component_contMDiff (ξ : History I Q.ModelSpace) (k : Fin Q.dim) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t => velocity ξ t k) :=
  (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) k).contMDiff.comp (velocity_contMDiff ξ)

/-- Differentiation commutes with extraction of a coordinate velocity component. -/
theorem velocity_component_derivative (ξ : History I Q.ModelSpace) (k : Fin Q.dim)
    (t : I.Point) :
    TimeInterval.scalarDeriv (fun s => velocity ξ s k) t = acceleration ξ t k :=
  (linearMap_mfderiv (velocity ξ) (velocity_contMDiff ξ)
    (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) k) t).symm

end IntervalCoordinates

namespace ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)
  {I : TimeInterval} (γ : ConfigurationHistory Q I)
  (hγ : ∀ t : I.Point, γ t ∈ φ.chart.source)

/-- The tangent velocity expands in the chart frame with actual coordinate derivatives. -/
theorem history_velocity_expansion (t : I.Point) :
    γ.velocity t = ∑ i,
      IntervalCoordinates.velocity (γ.inCoordinates φ.chart φ.smooth_two hγ) t i •
        φ.coordinateVector i (γ t) := by
  rw [γ.inCoordinates_velocity]
  exact φ.coordinateVector_expansion (γ t) (hγ t) (γ.velocity t)

/-- The connection product rule applied to the actual differentiated history velocity. -/
theorem history_acceleration_expansion (conn : ReferenceConnection Q) (t : I.Point) :
    conn.acceleration γ t = ∑ j,
      (IntervalCoordinates.velocity (γ.inCoordinates φ.chart φ.smooth_two hγ) t j •
          conn.cov (φ.coordinateVector j) (γ t) (γ.velocity t) +
        IntervalCoordinates.acceleration (γ.inCoordinates φ.chart φ.smooth_two hγ) t j •
          φ.coordinateVector j (γ t)) := by
  let ξ := γ.inCoordinates φ.chart φ.smooth_two hγ
  have hY (j : Fin Q.dim) := ((φ.coordinateVector_smooth j (γ t) (hγ t)).contMDiffAt
    (φ.chart.open_source.mem_nhds (hγ t))).mdifferentiableAt (by simp)
  have hf (j : Fin Q.dim) :=
    (IntervalCoordinates.velocity_component_contMDiff ξ j).mdifferentiable (by norm_num) t
  have he : ∀ᶠ s in 𝓝 t, γ.velocityField.toFun s =
      ∑ j, IntervalCoordinates.velocity ξ s j • φ.coordinateVector j (γ s) :=
    Filter.Eventually.of_forall (φ.history_velocity_expansion γ hγ)
  have h := conn.along_expansion γ.velocityField φ.coordinateVector
    (fun j s => IntervalCoordinates.velocity ξ s j) t hY hf he
  simpa only [IntervalCoordinates.velocity_component_derivative, ReferenceConnection.acceleration, ξ] using h

/-- In coordinates, covariant acceleration is coordinate acceleration plus C(v,v). -/
theorem history_acceleration_components (conn : ReferenceConnection Q) (t : I.Point)
    (k : Fin Q.dim) :
    (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (γ t)
      (conn.acceleration γ t)) k =
      IntervalCoordinates.acceleration (γ.inCoordinates φ.chart φ.smooth_two hγ) t k +
        ∑ i, ∑ j, φ.connectionCoefficient conn i j k (φ.chart (γ t)) *
          IntervalCoordinates.velocity (γ.inCoordinates φ.chart φ.smooth_two hγ) t i *
          IntervalCoordinates.velocity (γ.inCoordinates φ.chart φ.smooth_two hγ) t j := by
  classical
  let ξ := γ.inCoordinates φ.chart φ.smooth_two hγ
  let l : Q.Velocity (γ t) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) k).comp
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (γ t))
  have hd (j : Fin Q.dim) : l (conn.cov (φ.coordinateVector j) (γ t) (γ.velocity t)) =
      ∑ i, IntervalCoordinates.velocity ξ t i *
        φ.connectionCoefficient conn i j k (φ.chart (γ t)) := by
    conv_lhs => rw [φ.history_velocity_expansion γ hγ t]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [φ.connectionCoefficient_at conn i j k (γ t) (hγ t)]
    rfl
  have hb (j : Fin Q.dim) : l (φ.coordinateVector j (γ t)) = if j = k then 1 else 0 := by
    change (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (γ t)
      (φ.coordinateVector j (γ t))) k = _
    rw [φ.derivative_coordinateVector j (γ t) (hγ t)]
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  have h := congrArg l (φ.history_acceleration_expansion γ hγ conn t)
  simp only [map_sum, map_add, map_smul, smul_eq_mul, hd, hb, Finset.sum_add_distrib] at h
  have h' : l (conn.acceleration γ t) = IntervalCoordinates.acceleration ξ t k +
      ∑ j, IntervalCoordinates.velocity ξ t j *
        ∑ i, IntervalCoordinates.velocity ξ t i *
          φ.connectionCoefficient conn i j k (φ.chart (γ t)) := by
    simpa [mul_ite, add_comm] using h
  change l (conn.acceleration γ t) = _
  rw [h']
  apply congrArg (IntervalCoordinates.acceleration ξ t k + ·)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end ConfigurationChart

end AOCM
