/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Basic

/-!
# Coordinate momentum and the velocity Hessian

These identities differentiate the original fiber function on its admitted
open neighborhood. No global extension regularity or invertibility is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The coordinate Lagrangian is smooth on the original admitted chart target. -/
theorem inChart_contDiffAt (φ : ConfigurationChart Q) {y : Coordinates.State Q.ModelSpace}
    (hy : y ∈ (φ.stateChart D).target) : ContDiffAt ℝ ∞ (L.inChart φ) y :=
  (L.contMDiff.contMDiffAt.comp y
    ((φ.stateChart_symm_smooth D y hy).contMDiffAt ((φ.stateChart D).open_target.mem_nhds hy))).contDiffAt

/-- The coordinate representative agrees with the Lagrangian at every admitted chart state. -/
theorem inChart_at (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) : L.inChart φ (φ.stateChart D z) = L z := by
  unfold inChart
  rw [Function.comp_apply, (φ.stateChart D).left_inv ((φ.mem_stateChart_source D z).mpr hz)]

/-- The velocity partial derivative of the coordinate Lagrangian, as a covector. -/
def coordinateMomentum (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) :
    Q.ModelSpace →L[ℝ] ℝ :=
  (fderiv ℝ (L.inChart φ) y).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
      (ContinuousLinearMap.inr ℝ Q.ModelSpace Q.ModelSpace))

/-- Near an admitted velocity, fixing time and configuration gives the induced coordinate fiber formula. -/
theorem fiber_inChart_eventually_eq (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    L.fiberFunction (D.time z) (D.configuration z) =ᶠ[𝓝 (D.velocity z)]
      (fun w => L.inChart φ (D.time z, (φ.chart (D.configuration z),
        mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) w))) := by
  filter_upwards [D.eventually_state_mem z] with w hw
  let z' : D.Point := ⟨Q.state (D.time z) (D.configuration z) w, hw⟩
  exact (L.extend_at z').trans (L.inChart_at φ z' hz).symm

/-- The actual momentum is the coordinate velocity derivative pulled back by the chart differential. -/
theorem momentum_coordinate (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    L.momentum z = (L.coordinateMomentum φ (φ.stateChart D z)).comp
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  let A : Q.Velocity (D.configuration z) →L[ℝ] Q.ModelSpace := mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
  let f : Q.Velocity (D.configuration z) → Coordinates.State Q.ModelSpace :=
    fun w => (D.time z, (φ.chart (D.configuration z), A w))
  have hf : HasFDerivAt f
      ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
        ((ContinuousLinearMap.inr ℝ Q.ModelSpace Q.ModelSpace).comp A)) (D.velocity z) := by
    convert! (hasFDerivAt_const (D.time z) (D.velocity z)).prodMk
      ((hasFDerivAt_const (φ.chart (D.configuration z)) (D.velocity z)).prodMk A.hasFDerivAt) using 1
  have hy := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)
  have hc := (((L.inChart_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt.comp
    (D.velocity z) hf).fderiv
  unfold momentum
  rw [(L.fiber_inChart_eventually_eq φ z hz).fderiv_eq]
  exact hc

/-- Coordinate momentum is smooth on the admitted chart target. -/
theorem coordinateMomentum_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.coordinateMomentum φ) y :=
  ((L.inChart_contDiffAt φ hy).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- Coordinate momentum evaluates the original covector on inverse-chart tangent vectors. -/
theorem coordinateMomentum_apply (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (w : Q.ModelSpace) :
    L.coordinateMomentum φ (φ.stateChart D z) w = L.momentum z
      (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)) w) := by
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  rw [L.momentum_coordinate φ z hz]
  have hi := congrArg (fun B => B w) (he.comp_symm_deriv (φ.chart.map_source hz))
  rw [φ.chart.left_inv hz] at hi
  change _ = (L.coordinateMomentum φ (φ.stateChart D z)) _
  exact (congrArg (L.coordinateMomentum φ (φ.stateChart D z)) hi).symm

/-- The actual velocity Hessian is the vertical derivative of coordinate momentum in the chart basis. -/
theorem velocityHessian_coordinate (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source)
    (u v : Q.Velocity (D.configuration z)) :
    L.velocityHessian z u v =
      fderiv ℝ (L.coordinateMomentum φ) (φ.stateChart D z)
        (0, (0, mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) u))
        (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z) v) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  let A : Q.Velocity (D.configuration z) →L[ℝ] Q.ModelSpace := mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (D.configuration z)
  let f : Q.Velocity (D.configuration z) → Coordinates.State Q.ModelSpace :=
    fun w => (D.time z, (φ.chart (D.configuration z), A w))
  have hf : HasFDerivAt f
      ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
        ((ContinuousLinearMap.inr ℝ Q.ModelSpace Q.ModelSpace).comp A)) (D.velocity z) := by
    convert! (hasFDerivAt_const (D.time z) (D.velocity z)).prodMk
      ((hasFDerivAt_const (φ.chart (D.configuration z)) (D.velocity z)).prodMk A.hasFDerivAt) using 1
  have heq : fderiv ℝ (L.fiberFunction (D.time z) (D.configuration z)) =ᶠ[𝓝 (D.velocity z)]
      (fun w => (L.coordinateMomentum φ (f w)).comp A) := by
    filter_upwards [D.eventually_state_mem z] with w hw
    exact L.momentum_coordinate φ ⟨Q.state (D.time z) (D.configuration z) w, hw⟩ hz
  have hy := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)
  have hp := ((L.coordinateMomentum_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt.comp
    (D.velocity z) hf
  have hc := (hp.clm_comp (hasFDerivAt_const A (D.velocity z))).fderiv
  change fderiv ℝ (fun w => (L.coordinateMomentum φ (f w)).comp A) (D.velocity z) = _ at hc
  unfold velocityHessian
  rw [heq.fderiv_eq, hc]
  simp
  rfl
/-- A Lagrangian's state differential agrees with its chart derivative. -/
theorem scalarRate_eq_inChart_derivative (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (w : TangentSpace Q.evolutionModel z) :
    D.scalarRate L z w = fderiv ℝ (L.inChart φ) (φ.stateChart D z) (φ.stateDerivative z w) := by
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hL := ((L.inChart_contDiffAt φ ((φ.stateChart D).map_source hs)).differentiableAt
    (by simp)).mdifferentiableAt
  have hφ := (φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp)
  have he : L =ᶠ[𝓝 z] L.inChart φ ∘ (φ.stateChart D) := by
    filter_upwards [(φ.stateChart D).open_source.mem_nhds hs] with y hy
    exact (L.inChart_at φ y ((φ.mem_stateChart_source D y).mp hy)).symm
  rw [D.scalarRate_congr w he]
  change mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) _ z w = _
  rw [mfderiv_comp_apply z hL hφ w, mfderiv_eq_fderiv]
  rfl


end Lagrangian
end AOCM

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The vertical derivative of coordinate momentum. -/
def coordinateVelocityHessian (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) :
    Q.ModelSpace →L[ℝ] (Q.ModelSpace →L[ℝ] ℝ) :=
  (fderiv ℝ (L.coordinateMomentum φ) y).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
      (ContinuousLinearMap.inr ℝ Q.ModelSpace Q.ModelSpace))

/-- Invertibility of the velocity Hessian is unchanged by the induced coordinate bases. -/
theorem coordinateVelocityHessian_bijective_iff (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    Function.Bijective (L.coordinateVelocityHessian φ (φ.stateChart D z)) ↔
      Function.Bijective (L.velocityHessian z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  have he : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  let A : Q.Velocity (D.configuration z) ≃L[ℝ] Q.ModelSpace := he.mfderiv hz
  let R := A.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let B := L.coordinateVelocityHessian φ (φ.stateChart D z)
  have hEq : (L.velocityHessian z : Q.Velocity (D.configuration z) → Q.Covector (D.configuration z)) =
      R ∘ B ∘ A := by
    funext u
    ext v
    exact L.velocityHessian_coordinate φ z hz u v
  rw [hEq]
  constructor
  · intro hB
    exact R.bijective.comp (hB.comp A.bijective)
  · intro h
    have hi : Function.Injective B := by
      intro u v huv
      apply A.symm.injective
      apply h.1
      change R (B (A (A.symm u))) = R (B (A (A.symm v)))
      rw [A.apply_symm_apply, A.apply_symm_apply, huv]
    have hs : Function.Surjective B := by
      intro w
      obtain ⟨u, hu⟩ := h.2 (R w)
      exact ⟨A u, R.injective hu⟩
    exact ⟨hi, hs⟩

end AOCM.Lagrangian
