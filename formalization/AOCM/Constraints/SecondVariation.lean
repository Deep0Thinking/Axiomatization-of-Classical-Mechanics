/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Equations
public import AOCM.Constraints.Equilibrium
public import AOCM.Lagrangian.MetricHessianCoordinates
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Constrained second variation and local minimum tests

The original multiplier equation makes the actual augmented potential
critical. Its pullback equals the original constrained potential, so the
critical-point Hessian chain rule gives the stated second variation.
The original strict sufficient and semidefinite necessary tests are retained.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} (C : HolonomicNewtonianModel n) {k : ℕ} (f : ConstraintEquations C.constraint k)

def augmentedPotential (V : SmoothScalar C.ambient) (coeff : Fin k → ℝ) : SmoothScalar C.ambient :=
  V - ∑ a, coeff a • f.component a

/-- Evaluation of the original augmented potential. -/
theorem augmentedPotential_apply (V : SmoothScalar C.ambient) (coeff : Fin k → ℝ)
    (x : C.ambient.Carrier) :
    C.augmentedPotential f V coeff x = V x - ∑ a, coeff a * f.component a x := by
  change V x - ContMDiffMap.coeFnAddMonoidHom (∑ a, coeff a • f.component a) x = _
  rw [map_sum]
  simp only [Finset.sum_apply]
  rfl

/-- The actual augmented potential has the same pullback on the constraint. -/
theorem augmentedPotential_pullback (V : SmoothScalar C.ambient) (coeff : Fin k → ℝ)
    (q : C.configuration.Carrier) :
    C.augmentedPotential f V coeff (C.constraint.toFun q) = C.pullScalar V q := by
  rw [C.augmentedPotential_apply]
  have hz (a : Fin k) : f.component a (C.constraint.toFun q) = 0 := by
    change f.function (C.constraint.toFun q) a = 0
    rw [f.function_zero]
    rfl
  simp only [hz, mul_zero, Finset.sum_const_zero, sub_zero]
  rfl

/-- The original multiplier equation makes the augmented potential critical. -/
theorem augmentedPotential_critical (V : SmoothScalar C.ambient)
    (coeff : Fin k → ℝ) (q : C.configuration.Carrier)
    (hc : mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q) =
      ∑ a, coeff a • f.differential a (C.constraint.toFun q)) :
    mfderiv C.ambient.model 𝓘(ℝ, ℝ) (C.augmentedPotential f V coeff) (C.constraint.toFun q) = 0 := by
  have hsum := HasMFDerivAt.sum (t := Finset.univ) (fun a _ =>
    ((f.component a).contMDiff.mdifferentiable (by simp) (C.constraint.toFun q)).hasMFDerivAt.const_smul (coeff a))
  have hV := (V.contMDiff.mdifferentiable (by simp) (C.constraint.toFun q)).hasMFDerivAt
  have h := (hV.sub hsum).mfderiv
  have he : (fun x => V x - (∑ a, coeff a • (f.component a : C.ambient.Carrier → ℝ)) x) =
      C.augmentedPotential f V coeff := by
    funext x
    rw [C.augmentedPotential_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change mfderiv C.ambient.model 𝓘(ℝ, ℝ)
    (fun x => V x - (∑ a, coeff a • (f.component a : C.ambient.Carrier → ℝ)) x) (C.constraint.toFun q) = _ at h
  rw [he] at h
  change mfderiv C.ambient.model 𝓘(ℝ, ℝ) (C.augmentedPotential f V coeff) (C.constraint.toFun q) =
    (show C.ambient.Covector (C.constraint.toFun q) from mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q)) -
      ∑ a, coeff a • f.differential a (C.constraint.toFun q) at h
  rw [h, hc, sub_self]

/-- The constrained Hessian identity at the specified critical multiplier. -/
theorem second_variation (V : SmoothScalar C.ambient) (q₀ : C.configuration.Carrier)
    (coeff : Fin k → ℝ)
    (hc : mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q₀) =
      ∑ a, coeff a • f.differential a (C.constraint.toFun q₀))
    (u w : C.configuration.Velocity q₀) :
    C.metric.hessian (C.pullScalar V) q₀ u w =
      C.ambientMetric.hessian (C.augmentedPotential f V coeff) (C.constraint.toFun q₀)
        (C.constraint.differential q₀ u) (C.constraint.differential q₀ w) := by
  exact C.metric.hessian_pullback_of_critical C.ambientMetric C.constraint.toFun
    C.constraint.embedding.contMDiff (C.augmentedPotential f V coeff) (C.pullScalar V)
    (fun q => (C.augmentedPotential_pullback f V coeff q).symm) q₀
    (C.augmentedPotential_critical f V coeff q₀ hc) u w

/-- Both the sufficient positive-definite and necessary semidefinite tests. -/
theorem constrained_minimum_test (V : SmoothScalar C.ambient) (q₀ : C.configuration.Carrier)
    (hc : mfderiv C.configuration.model 𝓘(ℝ, ℝ) (C.pullScalar V) q₀ = 0) :
    ((∀ u : C.configuration.Velocity q₀, u ≠ 0 → 0 < C.metric.hessian (C.pullScalar V) q₀ u u) →
      ∀ᶠ q in 𝓝 q₀, q ≠ q₀ → C.pullScalar V q₀ < C.pullScalar V q) ∧
    (IsLocalMin (C.pullScalar V) q₀ →
      ∀ u : C.configuration.Velocity q₀, 0 ≤ C.metric.hessian (C.pullScalar V) q₀ u u) := by
  exact C.metric.hessian_minimum_test (C.pullScalar V) q₀ hc

end AOCM.HolonomicNewtonianModel
