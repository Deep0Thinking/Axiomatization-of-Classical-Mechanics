/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.CartesianVariational

/-!
# A singular Lagrangian with exactly one stationary history

For L(q,v)=q₀q₁ the actual velocity Hessian vanishes, while the intrinsic
Euler–Lagrange criterion forces the complete configuration history to be zero.
No Hessian regularity or unique-evolution theorem is used.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples

/-- The singular example's scalar function in Cartesian state coordinates. -/
def singularFormula (y : Coordinates.State (Cartesian.Space 2)) : ℝ := y.2.1 0 * y.2.1 1

theorem singularFormula_smooth : ContDiff ℝ ∞ singularFormula :=
  (positionEvaluation (0 : Fin 2)).contDiff.mul (positionEvaluation (1 : Fin 2)).contDiff

/-- The smooth position-only formula on the actual full state domain. -/
def singularLagrangian : Lagrangian (Cartesian.domain 2) :=
  Cartesian.lagrangian singularFormula singularFormula_smooth

theorem singularLagrangian_apply (z : (Cartesian.domain 2).Point) :
    singularLagrangian z = position 2 z 0 * position 2 z 1 := by
  change singularFormula ((Cartesian.chart 2).stateChart (Cartesian.domain 2) z) = _
  rw [Cartesian.stateChart_apply]
  rfl

/-- Since the formula is independent of velocity, its actual velocity Hessian is zero. -/
theorem singularLagrangian_hessian (z : (Cartesian.domain 2).Point) :
    singularLagrangian.velocityHessian z = 0 := by
  rw [singularLagrangian, Cartesian.lagrangian_velocityHessian]
  change fderiv ℝ (fderiv ℝ (fun _ : Cartesian.Space 2 => position 2 z 0 * position 2 z 1)) _ = 0
  have hd : fderiv ℝ (fun _ : Cartesian.Space 2 => position 2 z 0 * position 2 z 1) =
      fun _ => (0 : Cartesian.Space 2 →L[ℝ] ℝ) := by
    funext v
    exact (hasFDerivAt_const (position 2 z 0 * position 2 z 1) v).fderiv
  rw [hd]
  exact (hasFDerivAt_const (0 : Cartesian.Space 2 →L[ℝ] ℝ) (velocity 2 z)).fderiv

/-- The singular example's configuration differential is computed from the product rule. -/
theorem singularFormula_fderiv (y w : Coordinates.State (Cartesian.Space 2)) :
    fderiv ℝ singularFormula y w = y.2.1 0 * w.2.1 1 + y.2.1 1 * w.2.1 0 := by
  have h := (((positionEvaluation (0 : Fin 2)).hasFDerivAt (x := y)).mul
    (positionEvaluation (1 : Fin 2)).hasFDerivAt).fderiv
  exact congrArg (fun A => A w) h

theorem singularLagrangian_partialV (i : Fin 2) :
    singularLagrangian.partialV (Cartesian.chart 2) i = 0 := by
  funext y
  simp only [Lagrangian.partialV, singularLagrangian, Cartesian.lagrangian_inChart]
  change fderiv ℝ singularFormula y (0, (0, EuclideanSpace.single i 1)) = 0
  rw [singularFormula_fderiv]
  simp

theorem singularLagrangian_partialX (y : Coordinates.State (Cartesian.Space 2)) (i : Fin 2) :
    singularLagrangian.partialX (Cartesian.chart 2) i y =
      y.2.1 0 * (EuclideanSpace.single i 1) 1 + y.2.1 1 * (EuclideanSpace.single i 1) 0 := by
  simp only [Lagrangian.partialX, singularLagrangian, Cartesian.lagrangian_inChart]
  exact singularFormula_fderiv y (0, (EuclideanSpace.single i 1, 0))

/-- The original stationary-action predicate singles out the zero history. -/
theorem singularLagrangian_stationary {I : TimeInterval}
    (γ : AdmissibleHistory (Cartesian.domain 2) I) :
    singularLagrangian.IsStationary γ ↔ ∀ t, γ.history t = (0 : Cartesian.Space 2) := by
  rw [singularLagrangian.stationary_iff_eulerLagrange_chart γ (Cartesian.chart 2)
    (fun _ => Set.mem_univ _)]
  simp_rw [singularLagrangian_partialV]
  have hzero (t : I.Point) : I.scalarDeriv (fun _ : I.Point => (0 : ℝ)) t = 0 := by
    simp [TimeInterval.scalarDeriv, mfderiv_const]
  simp only [Pi.zero_apply, hzero, singularLagrangian_partialX, Cartesian.stateChart_apply]
  change (∀ (t : I.Point) (i : Fin 2), 0 =
    (show Cartesian.Space 2 from γ.history t) 0 * (EuclideanSpace.single i (1 : ℝ)) 1 +
    (show Cartesian.Space 2 from γ.history t) 1 * (EuclideanSpace.single i (1 : ℝ)) 0) ↔ _
  constructor
  · intro h t
    have h0 := h t 0
    have h1 := h t 1
    simp at h0 h1
    change (show Cartesian.Space 2 from γ.history t) = 0
    ext i
    fin_cases i
    · simpa using h1.symm
    · simpa using h0.symm
  · intro h t i
    rw [h t]
    simp

end AOCM.VariationalExamples

namespace AOCM.VariationalExamples

/-- Singular Lagrangian: the stationary histories are exactly the constant zero histories. -/
theorem singular_unique_history : ∃ L : Lagrangian (Cartesian.domain 2),
    (∀ z, L z = position 2 z 0 * position 2 z 1) ∧
    (∀ z, L.velocityHessian z = 0) ∧ L.IsSingular ∧
    (∀ (I : TimeInterval) (γ : AdmissibleHistory (Cartesian.domain 2) I),
      L.IsStationary γ ↔ ∀ t, γ.history t = (0 : Cartesian.Space 2)) := by
  refine ⟨singularLagrangian, singularLagrangian_apply, singularLagrangian_hessian, ?_,
    fun _ γ => singularLagrangian_stationary γ⟩
  intro hr
  let z : (Cartesian.domain 2).Point :=
    ⟨(Cartesian.configuration 2).state 0 (0 : Cartesian.Space 2) (0 : Cartesian.Space 2), Set.mem_univ _⟩
  have h := (hr z).1 (show singularLagrangian.velocityHessian z
      (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1) =
      singularLagrangian.velocityHessian z 0 by rw [singularLagrangian_hessian]; rfl)
  have he := congrArg (fun v : Cartesian.Space 2 => v 0) h
  norm_num [PiLp.single_apply] at he

end AOCM.VariationalExamples
