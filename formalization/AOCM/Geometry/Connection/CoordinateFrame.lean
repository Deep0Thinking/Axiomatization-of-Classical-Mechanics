/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.StateChart
public import AOCM.Geometry.Connection.Local
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Coordinate frames of arbitrary smooth configuration charts

The coordinate vectors are pulled back by the actual derivative of the chart.
Invertibility and regularity are proved on its source, not assumed as extra data.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- A constant vector field on a normed model space is a smooth tangent section. -/
theorem modelConstantField_smooth (Q : ConfigurationManifold) (v : Q.ModelSpace) :
    ContMDiff Q.model Q.model.tangent ∞
      (fun x : Q.ModelSpace => (⟨x, v⟩ : TangentBundle Q.model Q.ModelSpace)) := by
  have hm : ContMDiff 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) Q.model.tangent ∞
      (fun p : Q.ModelSpace × Q.ModelSpace => (⟨p.1, p.2⟩ : TangentBundle Q.model Q.ModelSpace)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := Q.model) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  exact hm.comp (contMDiff_id.prodMk_space contMDiff_const)

namespace ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- The derivative of a configuration chart is invertible on its source. -/
theorem derivative_isInvertible (q : Q.Carrier) (hq : q ∈ φ.chart.source) :
    (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q).IsInvertible := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  exact ⟨he.mfderiv hq, rfl⟩

/-- The i-th coordinate vector field, defined by the inverse chart differential. -/
def coordinateVector (i : Fin Q.dim) : VectorField Q :=
  _root_.VectorField.mpullback Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart
    (fun _ => EuclideanSpace.basisFun (Fin Q.dim) ℝ i)

/-- The coordinate vector maps to the corresponding standard basis vector. -/
theorem derivative_coordinateVector (i : Fin Q.dim) (q : Q.Carrier) (hq : q ∈ φ.chart.source) :
    mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q (φ.coordinateVector i q) =
      EuclideanSpace.basisFun (Fin Q.dim) ℝ i :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse (φ.derivative_isInvertible q hq) _

/-- Coordinate vector fields are smooth on precisely the chart source used here. -/
theorem coordinateVector_smooth (i : Fin Q.dim) :
    ContMDiffOn Q.model Q.model.tangent ∞
      (fun q => (⟨q, φ.coordinateVector i q⟩ : Q.KinematicState)) φ.chart.source := by
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  exact (modelConstantField_smooth Q (EuclideanSpace.basisFun (Fin Q.dim) ℝ i) (φ.chart q)).mpullback_vectorField_preimage
      ((φ.smooth q hq).contMDiffAt (φ.chart.open_source.mem_nhds hq))
      (φ.derivative_isInvertible q hq) (by simp)

/-- Every tangent vector is reconstructed from its actual chart-velocity components. -/
theorem coordinateVector_expansion (q : Q.Carrier) (hq : q ∈ φ.chart.source) (v : Q.Velocity q) :
    v = ∑ i, (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v) i • φ.coordinateVector i q := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  apply he.mfderiv_injective hq
  simp only [map_sum, map_smul, φ.derivative_coordinateVector _ q hq]
  exact ((EuclideanSpace.basisFun (Fin Q.dim) ℝ).sum_repr _).symm

/-- The chart's connection coefficient C^k_ij, as a function of coordinate position.
Its geometric interpretation and regularity are asserted only on the chart target. -/
def connectionCoefficient (conn : ReferenceConnection Q) (i j k : Fin Q.dim)
    (x : Q.ModelSpace) : ℝ :=
  (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (φ.chart.symm x)
    (conn.apply (φ.coordinateVector i) (φ.coordinateVector j) (φ.chart.symm x))) k

theorem connectionCoefficient_at (conn : ReferenceConnection Q) (i j k : Fin Q.dim)
    (q : Q.Carrier) (hq : q ∈ φ.chart.source) :
    φ.connectionCoefficient conn i j k (φ.chart q) =
      (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q
        (conn.cov (φ.coordinateVector j) q (φ.coordinateVector i q))) k := by
  exact congrArg (fun p => (show Q.ModelSpace from
    mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart p
      (conn.apply (φ.coordinateVector i) (φ.coordinateVector j) p)) k) (φ.chart.left_inv hq)

/-- Chart connection coefficients are smooth on their actual coordinate domain. -/
theorem connectionCoefficient_smooth (conn : ReferenceConnection Q) (i j k : Fin Q.dim) :
    ContMDiffOn 𝓘(ℝ, Q.ModelSpace) 𝓘(ℝ, ℝ) ∞
      (φ.connectionCoefficient conn i j k) φ.chart.target := by
  intro x hx
  let q := φ.chart.symm x
  have hq : q ∈ φ.chart.source := φ.chart.map_target hx
  let Y := conn.apply (φ.coordinateVector i) (φ.coordinateVector j)
  have hY := ((conn.apply_contMDiffOn (φ.coordinateVector i) (φ.coordinateVector j)
    φ.chart.source φ.chart.open_source (φ.coordinateVector_smooth i)
      (φ.coordinateVector_smooth j)) q hq).contMDiffAt (φ.chart.open_source.mem_nhds hq)
  have hz : (⟨q, Y q⟩ : Q.KinematicState) ∈ φ.kinematicChart.source := by
    simpa only [φ.kinematicChart_source, Set.mem_preimage] using hq
  have hk := ((φ.kinematicChart_smooth _ hz).contMDiffAt
    (φ.kinematicChart.open_source.mem_nhds hz)).comp q hY
  let L : (Q.ModelSpace × Q.ModelSpace) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) k).comp
      (ContinuousLinearMap.snd ℝ Q.ModelSpace Q.ModelSpace)
  have hl := (L.contMDiff (n := ∞) _).comp q hk
  have hi := (φ.smooth_symm x hx).contMDiffAt (φ.chart.open_target.mem_nhds hx)
  exact (hl.comp x hi).contMDiffWithinAt

/-- Actual coordinate vector fields commute on the chart source. -/
theorem coordinateVector_lieBracket (i j : Fin Q.dim) (q : Q.Carrier)
    (hq : q ∈ φ.chart.source) :
    _root_.VectorField.mlieBracket Q.model (φ.coordinateVector i) (φ.coordinateVector j) q = 0 := by
  let : IsManifold Q.model (minSmoothness ℝ 2) Q.Carrier := by
    simpa using (inferInstance : IsManifold Q.model 2 Q.Carrier)
  let : IsManifold 𝓘(ℝ, Q.ModelSpace) (minSmoothness ℝ 2) Q.ModelSpace := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, Q.ModelSpace) 2 Q.ModelSpace)
  have hφ := (φ.smooth q hq).contMDiffAt (φ.chart.open_source.mem_nhds hq)
  have hi := (modelConstantField_smooth Q (EuclideanSpace.basisFun (Fin Q.dim) ℝ i)).mdifferentiable (by simp) (φ.chart q)
  have hj := (modelConstantField_smooth Q (EuclideanSpace.basisFun (Fin Q.dim) ℝ j)).mdifferentiable (by simp) (φ.chart q)
  have h := _root_.VectorField.mpullback_mlieBracket hi hj hφ (by simp)
  change _ = _root_.VectorField.mlieBracket Q.model (φ.coordinateVector i) (φ.coordinateVector j) q at h
  rw [← h]
  have hz : _root_.VectorField.mlieBracket Q.model
      (fun _ : Q.ModelSpace => EuclideanSpace.basisFun (Fin Q.dim) ℝ i)
      (fun _ : Q.ModelSpace => EuclideanSpace.basisFun (Fin Q.dim) ℝ j) = 0 := by
    funext x
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    simp [_root_.VectorField.lieBracket]
  rw [hz]
  simp [_root_.VectorField.mpullback]

/-- Torsion-free differentiation is symmetric on coordinate vector fields. -/
theorem cov_coordinateVector_symmetric (conn : ReferenceConnection Q)
    (i j : Fin Q.dim) (q : Q.Carrier) (hq : q ∈ φ.chart.source) :
    conn.cov (φ.coordinateVector j) q (φ.coordinateVector i q) =
      conn.cov (φ.coordinateVector i) q (φ.coordinateVector j q) := by
  have hi := ((φ.coordinateVector_smooth i q hq).contMDiffAt
    (φ.chart.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hj := ((φ.coordinateVector_smooth j q hq).contMDiffAt
    (φ.chart.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have h := conn.torsion_identity (φ.coordinateVector i) (φ.coordinateVector j) q hi hj
  rw [φ.coordinateVector_lieBracket i j q hq] at h
  exact sub_eq_zero.mp h


/-- The constant coordinate vector pulled back to the chart source. -/
def constantCoordinateField (v : Q.ModelSpace) : VectorField Q :=
  _root_.VectorField.mpullback Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (fun _ => v)

theorem derivative_constantCoordinateField (v : Q.ModelSpace) (q : Q.Carrier)
    (hq : q ∈ φ.chart.source) :
    mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q (φ.constantCoordinateField v q) = v :=
  ContinuousLinearMap.IsInvertible.self_apply_inverse (φ.derivative_isInvertible q hq) _

theorem constantCoordinateField_smooth (v : Q.ModelSpace) (q : Q.Carrier)
    (hq : q ∈ φ.chart.source) :
    ContMDiffAt Q.model Q.model.tangent ∞
      (fun r => (⟨r, φ.constantCoordinateField v r⟩ : Q.KinematicState)) q := by
  exact (modelConstantField_smooth Q v (φ.chart q)).mpullback_vectorField_preimage
    ((φ.smooth q hq).contMDiffAt (φ.chart.open_source.mem_nhds hq))
    (φ.derivative_isInvertible q hq) (by simp)

end ConfigurationChart

end AOCM
