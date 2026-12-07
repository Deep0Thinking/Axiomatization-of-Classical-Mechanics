/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Legendre
public import AOCM.Models.CartesianVariational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A regular Lagrangian without a global Legendre inverse

For L(v)=exp(v₀)cos(v₁), the actual velocity Hessian is bijective everywhere,
with determinant -exp(2v₀). The momentum never vanishes and is periodic in v₁;
distinct actual states therefore have the same Legendre value.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples

/-- The velocity-only function with a periodic second velocity coordinate. -/
def expCos (v : Cartesian.Space 2) : ℝ := Real.exp (v 0) * Real.cos (v 1)

theorem expCos_smooth : ContDiff ℝ ∞ expCos :=
  ((evaluation (0 : Fin 2)).contDiff.exp).mul ((evaluation (1 : Fin 2)).contDiff.cos)

/-- The actual fiber derivative represented as a continuous covector. -/
def expCosGradient (v : Cartesian.Space 2) : Cartesian.Space 2 →L[ℝ] ℝ :=
  (Real.exp (v 0) * Real.cos (v 1)) • evaluation 0 -
    (Real.exp (v 0) * Real.sin (v 1)) • evaluation 1

theorem expCosGradient_apply (v w : Cartesian.Space 2) :
    expCosGradient v w = Real.exp (v 0) *
      (Real.cos (v 1) * w 0 - Real.sin (v 1) * w 1) := by
  change (Real.exp (v 0) * Real.cos (v 1)) * w 0 -
    (Real.exp (v 0) * Real.sin (v 1)) * w 1 = _
  ring

theorem expCos_hasFDerivAt (v : Cartesian.Space 2) :
    HasFDerivAt expCos (expCosGradient v) v := by
  have h := (((evaluation (0 : Fin 2)).hasFDerivAt (x := v)).exp).mul
    ((evaluation (1 : Fin 2)).hasFDerivAt.cos)
  convert! h using 1
  ext w
  change Real.exp (v 0) * Real.cos (v 1) * w 0 - Real.exp (v 0) * Real.sin (v 1) * w 1 =
    Real.exp (v 0) * (-Real.sin (v 1) * w 1) + Real.cos (v 1) * (Real.exp (v 0) * w 0)
  ring

/-- Differentiate the actual gradient; its Hessian has negative determinant everywhere. -/
theorem expCosGradient_fderiv (v u w : Cartesian.Space 2) :
    fderiv ℝ expCosGradient v u w = Real.exp (v 0) *
      ((Real.cos (v 1) * u 0 - Real.sin (v 1) * u 1) * w 0 -
       (Real.sin (v 1) * u 0 + Real.cos (v 1) * u 1) * w 1) := by
  have ha := expCos_hasFDerivAt v
  have hb := (((evaluation (0 : Fin 2)).hasFDerivAt (x := v)).exp).mul
    ((evaluation (1 : Fin 2)).hasFDerivAt.sin)
  have h := ((ha.smul_const (evaluation (0 : Fin 2))).sub
    (hb.smul_const (evaluation (1 : Fin 2)))).fderiv
  have he := congrArg (fun A => A u w) h
  change fderiv ℝ expCosGradient v u w = _ at he
  rw [he]
  change expCosGradient v u * w 0 -
    (Real.exp (v 0) * (Real.cos (v 1) * u 1) + Real.sin (v 1) * (Real.exp (v 0) * u 0)) * w 1 = _
  rw [expCosGradient_apply]
  ring

/-- The regular example as an actual Lagrangian. -/
def expCosLagrangian : Lagrangian (Cartesian.domain 2) :=
  Cartesian.lagrangian (fun y => expCos y.2.2) (expCos_smooth.comp (contDiff_snd.snd))

theorem expCosLagrangian_apply (z : (Cartesian.domain 2).Point) :
    expCosLagrangian z = Real.exp (velocity 2 z 0) * Real.cos (velocity 2 z 1) := by
  change expCos (((Cartesian.chart 2).stateChart (Cartesian.domain 2) z).2.2) = _
  rw [Cartesian.stateChart_apply]
  rfl

theorem expCosLagrangian_momentum (z : (Cartesian.domain 2).Point) :
    expCosLagrangian.momentum z = expCosGradient (velocity 2 z) := by
  rw [expCosLagrangian, Cartesian.lagrangian_momentum]
  exact (expCos_hasFDerivAt _).fderiv

theorem expCosLagrangian_hessian (z : (Cartesian.domain 2).Point)
    (u w : Cartesian.Space 2) :
    expCosLagrangian.velocityHessian z u w = Real.exp (velocity 2 z 0) *
      ((Real.cos (velocity 2 z 1) * u 0 - Real.sin (velocity 2 z 1) * u 1) * w 0 -
       (Real.sin (velocity 2 z 1) * u 0 + Real.cos (velocity 2 z 1) * u 1) * w 1) := by
  rw [expCosLagrangian, Cartesian.lagrangian_velocityHessian]
  change fderiv ℝ (fderiv ℝ expCos) (velocity 2 z) u w = _
  rw [show fderiv ℝ expCos = expCosGradient from funext (fun v => (expCos_hasFDerivAt v).fderiv)]
  exact expCosGradient_fderiv _ _ _

theorem expCosLagrangian_det (z : (Cartesian.domain 2).Point) :
    Matrix.det (fun i j : Fin 2 => expCosLagrangian.velocityHessian z
      (show Cartesian.Space 2 from EuclideanSpace.single i 1)
      (show Cartesian.Space 2 from EuclideanSpace.single j 1)) = -Real.exp (2 * velocity 2 z 0) := by
  rw [Matrix.det_fin_two]
  simp only [expCosLagrangian_hessian]
  norm_num [PiLp.single_apply]
  rw [show 2 * velocity 2 z 0 = velocity 2 z 0 + velocity 2 z 0 by ring, Real.exp_add]
  nlinarith [Real.sin_sq_add_cos_sq (velocity 2 z 1),
    congrArg (fun a : ℝ => Real.exp (velocity 2 z 0)^2 * a) (Real.sin_sq_add_cos_sq (velocity 2 z 1))]

/-- Nondegeneracy is proved for the actual Hessian map, not inferred from a displayed formula. -/
theorem expCosLagrangian_regular : expCosLagrangian.IsRegular := by
  intro z
  have hinj : Function.Injective (expCosLagrangian.velocityHessian z) := by
    apply (expCosLagrangian.velocityHessian z).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have h0 := congrArg (fun p => p (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1)) hu
    have h1 := congrArg (fun p => p (show Cartesian.Space 2 from EuclideanSpace.single (1 : Fin 2) 1)) hu
    erw [expCosLagrangian_hessian] at h0 h1
    norm_num [PiLp.single_apply] at h0 h1
    have hc0 : Real.cos (velocity 2 z 1) * (show Cartesian.Space 2 from u) 0 -
        Real.sin (velocity 2 z 1) * (show Cartesian.Space 2 from u) 1 = 0 :=
      h0
    have hc1 : Real.sin (velocity 2 z 1) * (show Cartesian.Space 2 from u) 0 +
        Real.cos (velocity 2 z 1) * (show Cartesian.Space 2 from u) 1 = 0 := by
      linarith [h1]
    have hu0 : (show Cartesian.Space 2 from u) 0 = 0 := by
      linear_combination Real.cos (velocity 2 z 1) * hc0 + Real.sin (velocity 2 z 1) * hc1 -
        (show Cartesian.Space 2 from u) 0 * (Real.sin_sq_add_cos_sq (velocity 2 z 1))
    have hu1 : (show Cartesian.Space 2 from u) 1 = 0 := by
      linear_combination -Real.sin (velocity 2 z 1) * hc0 + Real.cos (velocity 2 z 1) * hc1 -
        (show Cartesian.Space 2 from u) 1 * (Real.sin_sq_add_cos_sq (velocity 2 z 1))
    change (show Cartesian.Space 2 from u) = 0
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
  have hd : Module.finrank ℝ (Cartesian.Space 2) =
      Module.finrank ℝ (Cartesian.Space 2 →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (Cartesian.Space 2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Cartesian.Space 2 →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

/-- No velocity maps to the zero momentum covector. -/
theorem expCosLagrangian_momentum_ne_zero (z : (Cartesian.domain 2).Point) :
    expCosLagrangian.momentum z ≠ 0 := by
  intro h
  have h0 := congrArg (fun p => p (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1)) h
  have h1 := congrArg (fun p => p (show Cartesian.Space 2 from EuclideanSpace.single (1 : Fin 2) 1)) h
  rw [expCosLagrangian_momentum] at h0 h1
  change expCosGradient (velocity 2 z) (EuclideanSpace.single (0 : Fin 2) 1) = 0 at h0
  change expCosGradient (velocity 2 z) (EuclideanSpace.single (1 : Fin 2) 1) = 0 at h1
  rw [expCosGradient_apply] at h0 h1
  norm_num [PiLp.single_apply] at h0 h1
  have hc := h0
  have hs := h1
  have ht := Real.sin_sq_add_cos_sq (velocity 2 z 1)
  rw [hc, hs] at ht
  norm_num at ht

/-- Periodic velocity coordinates give exactly the same base-retaining Legendre value. -/
theorem expCosLagrangian_periodic (t : ℝ) (q v : Cartesian.Space 2) :
    expCosLagrangian.legendre ⟨(Cartesian.configuration 2).state t q v, Set.mem_univ _⟩ =
      expCosLagrangian.legendre ⟨(Cartesian.configuration 2).state t q
        (v + (2*Real.pi) • EuclideanSpace.single 1 1), Set.mem_univ _⟩ := by
  unfold Lagrangian.legendre
  simp only [expCosLagrangian_momentum]
  have hg : expCosGradient v = expCosGradient (v + (2*Real.pi) • EuclideanSpace.single 1 1) := by
    ext w
    rw [expCosGradient_apply, expCosGradient_apply]
    simp [PiLp.add_apply, PiLp.smul_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact congrArg (fun p : Cartesian.Space 2 →L[ℝ] ℝ =>
    (t, (⟨q, p⟩ : (Cartesian.configuration 2).PhaseSpace))) hg

/-- The distinct periodic states rule out injectivity of the actual Legendre map. -/
theorem expCosLagrangian_not_injective : ¬ Function.Injective expCosLagrangian.legendre := by
  intro h
  have he := h (expCosLagrangian_periodic 0 (0 : Cartesian.Space 2) (0 : Cartesian.Space 2))
  have hv := congrArg (fun z => velocity 2 z 1) he
  change (0 : Cartesian.Space 2) 1 =
    ((0 : Cartesian.Space 2) + (2*Real.pi) • EuclideanSpace.single 1 1 : Cartesian.Space 2) 1 at hv
  norm_num at hv

/-- Hyperregularity would force the original Legendre map to be injective. -/
theorem expCosLagrangian_not_hyperregular : ¬ expCosLagrangian.IsHyperregular := by
  rintro ⟨e,he⟩
  apply expCosLagrangian_not_injective
  intro z w h
  apply e.injective
  exact (he z).trans (h.trans (he w).symm)

end AOCM.VariationalExamples

namespace AOCM.VariationalExamples

/-- Regularity need not give global Legendre invertibility. -/
theorem regular_not_hyperregular : ∃ L : Lagrangian (Cartesian.domain 2),
    (∀ z, L z = Real.exp (velocity 2 z 0) * Real.cos (velocity 2 z 1)) ∧
    (∀ z (w : Cartesian.Space 2), L.momentum z w =
      Real.exp (velocity 2 z 0) * (Real.cos (velocity 2 z 1) * w 0 - Real.sin (velocity 2 z 1) * w 1)) ∧
    (∀ z, Matrix.det (fun i j : Fin 2 =>
      L.velocityHessian z (show Cartesian.Space 2 from EuclideanSpace.single i 1)
        (show Cartesian.Space 2 from EuclideanSpace.single j 1)) = -Real.exp (2 * velocity 2 z 0)) ∧
    L.IsRegular ∧ ¬ L.IsHyperregular ∧ ¬ Function.Injective L.legendre ∧
    (∀ z, L.momentum z ≠ 0) ∧
    (∀ (t : ℝ) (q v : Cartesian.Space 2),
      L.legendre ⟨(Cartesian.configuration 2).state t q v, Set.mem_univ _⟩ =
        L.legendre ⟨(Cartesian.configuration 2).state t q (v + (2*Real.pi) • EuclideanSpace.single 1 1), Set.mem_univ _⟩) := by
  refine ⟨expCosLagrangian, expCosLagrangian_apply, ?_, expCosLagrangian_det,
    expCosLagrangian_regular, expCosLagrangian_not_hyperregular, expCosLagrangian_not_injective,
    expCosLagrangian_momentum_ne_zero, expCosLagrangian_periodic⟩
  intro z w
  rw [expCosLagrangian_momentum]
  exact expCosGradient_apply _ _
end AOCM.VariationalExamples
