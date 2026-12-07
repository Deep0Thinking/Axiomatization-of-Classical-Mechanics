/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth finite matrix inversion

Smoothness follows from the determinant and adjugate polynomials and
reciprocal of a nonzero determinant. The base is an arbitrary charted space
and the differentiability order is arbitrary.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {r : WithTop ℕ∞}

/-- A finite determinant depends smoothly on any smooth family of matrix entries. -/
theorem matrix_det_contMDiff
    {n : ℕ} {A : N → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) r (fun z => A z a b)) :
    ContMDiff I 𝓘(ℝ, ℝ) r (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  apply ContMDiff.sum
  intro σ _
  exact contMDiff_const.mul (ContMDiff.prod (fun a _ => hA (σ a) a))

/-- The actual nonsingular matrix inverse is smooth wherever the determinants are nonzero. -/
theorem matrix_inv_contMDiff
    {n : ℕ} {A : N → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) r (fun z => A z a b))
    (hn : ∀ z, (A z).det ≠ 0) (a b : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) r (fun z => (A z)⁻¹ a b) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ((matrix_det_contMDiff hA).inv₀ hn).mul
  apply matrix_det_contMDiff
  intro c d
  by_cases h : c = b
  · subst c
    simpa only [Matrix.updateRow_self] using
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) r (fun _ : N => Pi.single (M := fun _ : Fin n => ℝ) a 1 d))
  · simpa only [Matrix.updateRow_ne h] using hA c d

end AOCM
