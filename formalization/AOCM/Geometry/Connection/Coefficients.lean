/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Frames
public import AOCM.Geometry.Connection.Local

/-!
# Connection coefficients in compatible local frames

The coefficient functions are extracted from the supplied connection and
proved smooth. An arbitrary local frame need not be a coordinate frame.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {ι : Type*} [Fintype ι]
  (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

/-- C^k_ij is the k-th component of the derivative of the j-th frame field
in the direction of the i-th frame field. -/
def coefficient (i j k : ι) (q : Q.Carrier) : ℝ :=
  frameCoefficient e b (conn.apply (e.localFrame b i) (e.localFrame b j)) k q

omit [Fintype ι] in
/-- Smoothness is derived from the connection and the local frame. -/
theorem coefficient_smooth (i j k : ι) :
    ContMDiffOn Q.model 𝓘(ℝ, ℝ) ∞ (conn.coefficient e b i j k) e.baseSet := by
  have hi := e.contMDiffOn_localFrame_baseSet (I := Q.model) ∞ b i
  have hj := e.contMDiffOn_localFrame_baseSet (I := Q.model) ∞ b j
  exact contMDiffOn_baseSet_localFrameCoeff b
    (conn.apply_contMDiffOn _ _ e.baseSet e.open_baseSet hi hj) k

/-- The coefficients reconstruct the connection on the frame fields. -/
theorem on_frame (i j : ι) (q : Q.Carrier) (hq : q ∈ e.baseSet) :
    conn.apply (e.localFrame b i) (e.localFrame b j) q =
      ∑ k, conn.coefficient e b i j k q • e.localFrame b k q :=
  e.eq_sum_localFrameCoeff_smul (I := Q.model) (b := b) hq

omit [Fintype ι] in
/-- In a general frame, torsion-freeness relates the antisymmetric coefficient
part to the Lie bracket. Symmetry requires a commuting frame. -/
theorem coefficient_torsion (i j k : ι) (q : Q.Carrier) (hq : q ∈ e.baseSet) :
    conn.coefficient e b i j k q - conn.coefficient e b j i k q =
      e.localFrameCoeff Q.model b k q
        (_root_.VectorField.mlieBracket Q.model (e.localFrame b i) (e.localFrame b j) q) := by
  have hi := (contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b i hq).mdifferentiableAt
    (by simp)
  have hj := (contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b j hq).mdifferentiableAt
    (by simp)
  have h := congrArg (e.localFrameCoeff Q.model b k q)
    (conn.torsion_identity (e.localFrame b i) (e.localFrame b j) q hi hj)
  simpa only [coefficient, frameCoefficient, map_sub] using h

omit conn [Fintype ι] in
open scoped Classical in
/-- A frame field has the expected unit coordinate vector. -/
theorem frameCoefficient_frame (i k : ι) (q : Q.Carrier) (hq : q ∈ e.baseSet) :
    frameCoefficient e b (e.localFrame b i) k q = if i = k then 1 else 0 := by
  classical
  unfold frameCoefficient
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hq (e.localFrame b i) k,
    e.localFrame_apply_of_mem_baseSet b hq]
  exact (e.basisAt b hq).repr_self_apply i k

set_option backward.isDefEq.respectTransparency false in
/-- Components of the covariant derivative in a compatible local frame. -/
theorem field_components (X Y : VectorField Q) (k : ι) (q : Q.Carrier) (hq : q ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) q) :
    frameCoefficient e b (conn.apply X Y) k q =
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Y k) q (X q)) +
      ∑ j, frameCoefficient e b Y j q *
        ∑ i, frameCoefficient e b X i q * conn.coefficient e b i j k q := by
  classical
  let l := e.localFrameCoeff Q.model b k q
  have hd (j : ι) : l (conn.cov (e.localFrame b j) q (X q)) =
      ∑ i, frameCoefficient e b X i q * conn.coefficient e b i j k q := by
    conv_lhs => rw [e.eq_sum_localFrameCoeff_smul (I := Q.model) (b := b) (s := X) hq]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hf (j : ι) : l (e.localFrame b j q) = if j = k then 1 else 0 :=
    frameCoefficient_frame e b j k q hq
  have h := congrArg l (conn.cov_frame e b Y q hq hY (X q))
  simp only [map_sum, map_add, map_smul, smul_eq_mul, hd, hf, Finset.sum_add_distrib] at h
  change l (conn.cov Y q (X q)) = _
  simpa [mul_ite, add_comm] using h

omit [Fintype ι] in
/-- For a commuting frame, the connection coefficients are symmetric in i and j. -/
theorem coefficient_symmetric_of_commuting (i j k : ι) (q : Q.Carrier) (hq : q ∈ e.baseSet)
    (hcomm : _root_.VectorField.mlieBracket Q.model (e.localFrame b i) (e.localFrame b j) q = 0) :
    conn.coefficient e b i j k q = conn.coefficient e b j i k q := by
  have h := conn.coefficient_torsion e b i j k q hq
  rw [hcomm, map_zero] at h
  exact sub_eq_zero.mp h

end AOCM.ReferenceConnection
