/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Construction
public import AOCM.Lagrangian.EulerLagrange

/-!
# Local dynamics of a regular Lagrangian

On the admitted chart target, inversion of the actual velocity Hessian gives
one smooth acceleration solving the Euler–Lagrange equations. Its intrinsic
pullback is second order and characterizes original stationary histories.
No global coordinate extension or chart-independent gluing is assumed here.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The configuration partial of the coordinate Lagrangian, as a covector. -/
def coordinateConfigurationPartial (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) :
    Q.ModelSpace →L[ℝ] ℝ :=
  (fderiv ℝ (L.inChart φ) y).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
      (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.ModelSpace))

/-- The configuration partial minus the momentum rate from the time and configuration components alone. -/
def coordinateLagrangeRhs (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) :
    Q.ModelSpace →L[ℝ] ℝ :=
  L.coordinateConfigurationPartial φ y - fderiv ℝ (L.coordinateMomentum φ) y (1,(y.2.2,0))

/-- The inverse-Hessian acceleration formula; only its values on admitted regular chart states are used. -/
def regularAcceleration (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) : Q.ModelSpace :=
  (L.coordinateVelocityHessian φ y).inverse (L.coordinateLagrangeRhs φ y)

/-- The coordinate configuration partial is smooth on the actual admitted chart target. -/
theorem coordinateConfigurationPartial_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.coordinateConfigurationPartial φ) y :=
  ((L.inChart_contDiffAt φ hy).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- The coordinate velocity Hessian is smooth on the actual admitted chart target. -/
theorem coordinateVelocityHessian_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.coordinateVelocityHessian φ) y :=
  ((L.coordinateMomentum_contDiffAt φ hy).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- The right-hand side of the acceleration equation is smooth on the admitted chart target. -/
theorem coordinateLagrangeRhs_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.coordinateLagrangeRhs φ) y :=
  (L.coordinateConfigurationPartial_contDiffAt φ hy).sub
    (((L.coordinateMomentum_contDiffAt φ hy).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_const)))

/-- Original fiber regularity gives bijectivity of the coordinate velocity Hessian at every admitted chart state. -/
theorem coordinateVelocityHessian_bijective (hL : L.IsRegular) (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    Function.Bijective (L.coordinateVelocityHessian φ y) := by
  let z := (φ.stateChart D).symm y
  have hz := (φ.mem_stateChart_source D z).mp ((φ.stateChart D).map_target hy)
  have h := (L.coordinateVelocityHessian_bijective_iff φ z hz).mpr (hL z)
  rwa [(φ.stateChart D).right_inv hy] at h

/-- Inversion of the regular velocity Hessian gives a smooth local acceleration. -/
theorem regularAcceleration_contDiffAt (hL : L.IsRegular) (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.regularAcceleration φ) y := by
  let A := ContinuousLinearEquiv.ofBijective (L.coordinateVelocityHessian φ y)
    (LinearMap.ker_eq_bot.mpr (L.coordinateVelocityHessian_bijective hL φ hy).1)
    (LinearMap.range_eq_top.mpr (L.coordinateVelocityHessian_bijective hL φ hy).2)
  exact ((contDiffAt_map_inverse A).comp y (L.coordinateVelocityHessian_contDiffAt φ hy)).clm_apply
    (L.coordinateLagrangeRhs_contDiffAt φ hy)

/-- The inverse-Hessian formula solves the acceleration equation on the original admitted domain. -/
theorem coordinateVelocityHessian_regularAcceleration (hL : L.IsRegular) (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    L.coordinateVelocityHessian φ y (L.regularAcceleration φ y) = L.coordinateLagrangeRhs φ y := by
  let A := ContinuousLinearEquiv.ofBijective (L.coordinateVelocityHessian φ y)
    (LinearMap.ker_eq_bot.mpr (L.coordinateVelocityHessian_bijective hL φ hy).1)
    (LinearMap.range_eq_top.mpr (L.coordinateVelocityHessian_bijective hL φ hy).2)
  change A ((A : Q.ModelSpace →L[ℝ] (Q.ModelSpace →L[ℝ] ℝ)).inverse (L.coordinateLagrangeRhs φ y)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact A.apply_symm_apply _

/-- The momentum rate splits into the drift term and the velocity-Hessian term. -/
theorem coordinateMomentum_secondOrder (φ : ConfigurationChart Q)
    (y : Coordinates.State Q.ModelSpace) (a : Q.ModelSpace) :
    fderiv ℝ (L.coordinateMomentum φ) y (1,(y.2.2,a)) =
      fderiv ℝ (L.coordinateMomentum φ) y (1,(y.2.2,0)) + L.coordinateVelocityHessian φ y a := by
  change _ = _ + fderiv ℝ (L.coordinateMomentum φ) y (0,(0,a))
  rw [← map_add]
  congr 1
  simp

/-- The original momentum equation determines exactly the inverse-Hessian acceleration. -/
theorem regularAcceleration_iff (hL : L.IsRegular) (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) (a : Q.ModelSpace) :
    fderiv ℝ (L.coordinateMomentum φ) y (1,(y.2.2,a)) = L.coordinateConfigurationPartial φ y ↔
      a = L.regularAcceleration φ y := by
  rw [L.coordinateMomentum_secondOrder]
  constructor
  · intro h
    apply (L.coordinateVelocityHessian_bijective hL φ hy).1
    rw [L.coordinateVelocityHessian_regularAcceleration hL φ hy]
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)
  · rintro rfl
    rw [L.coordinateVelocityHessian_regularAcceleration hL φ hy]
    unfold coordinateLagrangeRhs
    abel

/-- Differentiating a coordinate velocity partial evaluates the derivative of coordinate momentum. -/
theorem partialV_fderiv (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target)
    (i : Fin Q.dim) (w : Coordinates.State Q.ModelSpace) :
    fderiv ℝ (L.partialV φ i) y w =
      fderiv ℝ (L.coordinateMomentum φ) y w (EuclideanSpace.single i 1) := by
  have hP := ((L.coordinateMomentum_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt
  have hd := (hP.clm_apply (hasFDerivAt_const (EuclideanSpace.single i 1) y)).fderiv
  have h := congrArg (fun A => A w) hd
  change fderiv ℝ (L.partialV φ i) y w = L.coordinateMomentum φ y 0 +
    fderiv ℝ (L.coordinateMomentum φ) y w (EuclideanSpace.single i 1) at h
  simpa only [map_zero,zero_add] using h

/-- The coordinate Euler–Lagrange equations uniquely determine the local acceleration. -/
theorem coordinateEulerLagrange_iff_regularAcceleration (hL : L.IsRegular) (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) (a : Q.ModelSpace) :
    (∀ i : Fin Q.dim, fderiv ℝ (L.partialV φ i) y (1,(y.2.2,a)) = L.partialX φ i y) ↔
      a = L.regularAcceleration φ y := by
  rw [← L.regularAcceleration_iff hL φ hy a]
  simp only [L.partialV_fderiv φ hy]
  constructor
  · intro h
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    simpa [coordinateConfigurationPartial,partialX] using h i
  · intro h i
    exact congrArg (fun p => p (EuclideanSpace.single i 1)) h

end AOCM.Lagrangian

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Each coordinate velocity partial is smooth near every admitted chart state. -/
theorem partialV_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) (i : Fin Q.dim) :
    ContDiffAt ℝ ∞ (L.partialV φ i) y :=
  ((L.inChart_contDiffAt φ hy).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Along an original admitted history, the intrinsic momentum-component rate is its state differential applied to the actual state tangent. -/
theorem partialV_scalarDeriv_eq_stateDerivative {I : TimeInterval} (γ : AdmissibleHistory D I)
    (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) (i : Fin Q.dim) :
    I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
      fderiv ℝ (L.partialV φ i) (φ.stateChart D (γ.stateHistory t))
        (φ.stateDerivative (γ.stateHistory t) (γ.stateTangent t)) := by
  have hy := (φ.stateChart D).map_source ((φ.mem_stateChart_source D (γ.stateHistory t)).mpr hφ)
  have hP := ((L.partialV_contDiffAt φ hy i).differentiableAt (by simp)).mdifferentiableAt
  have hχ := (φ.stateChart_contMDiffAt (γ.stateHistory t) hφ).mdifferentiableAt (by simp)
  have hγ := (γ.stateHistory_contMDiff t).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply t hχ hγ (1:ℝ)
  have hc := mfderiv_comp_apply t hP (hχ.comp t hγ) (1:ℝ)
  rw [mfderiv_eq_fderiv] at hc
  exact hc.trans (congrArg (fderiv ℝ (L.partialV φ i) (φ.stateChart D (γ.stateHistory t))) hd)

/-- The local intrinsic tangent field obtained by pulling back the inverse-Hessian acceleration. -/
def regularFieldInChart (φ : ConfigurationChart Q) (z : D.Point) : TangentSpace Q.evolutionModel z :=
  φ.pullbackField (L.regularAcceleration φ) z

/-- The local Lagrangian field is smooth on its actual chart source. -/
theorem regularFieldInChart_contMDiffAt (hL : L.IsRegular) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel Q.evolutionModel.tangent ∞
      (fun y => (⟨y,L.regularFieldInChart φ y⟩ : TangentBundle Q.evolutionModel D.Point)) z :=
  φ.pullbackField_contMDiffAt (⊤ : ℕ∞) (L.regularAcceleration φ) z hz
    (L.regularAcceleration_contDiffAt hL φ
      ((φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)))

/-- The local Lagrangian field has coordinate components (1,v,a). -/
theorem regularFieldInChart_coordinates (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    φ.stateDerivative z (L.regularFieldInChart φ z) =
      (1,((φ.stateChart D z).2.2,L.regularAcceleration φ (φ.stateChart D z))) :=
  φ.pullbackField_coordinates (L.regularAcceleration φ) z hz

/-- The pulled-back local field satisfies the intrinsic time and configuration conditions. -/
theorem regularFieldInChart_secondOrder (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    mfderiv Q.evolutionModel 𝓘(ℝ,ℝ) D.time z (L.regularFieldInChart φ z) = (1:ℝ) ∧
      mfderiv Q.evolutionModel Q.model D.configuration z (L.regularFieldInChart φ z) = D.velocity z := by
  apply (φ.secondOrder_components_iff z hz _).mp
  rw [L.regularFieldInChart_coordinates φ z hz]
  exact ⟨rfl,rfl⟩

/-- The local Lagrangian field satisfies every Euler–Lagrange component equation in its chart. -/
theorem regularFieldInChart_eulerLagrange (hL : L.IsRegular) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z (L.regularFieldInChart φ z)) =
      L.partialX φ i (φ.stateChart D z) := by
  rw [L.regularFieldInChart_coordinates φ z hz]
  exact (L.coordinateEulerLagrange_iff_regularAcceleration hL φ
    ((φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)) _).mpr rfl i

/-- The second-order conditions and the coordinate Euler–Lagrange equations uniquely determine the local tangent vector. -/
theorem secondOrder_eulerLagrange_iff_eq_regularFieldInChart (hL : L.IsRegular)
    (φ : ConfigurationChart Q) (z : D.Point) (hz : D.configuration z ∈ φ.chart.source)
    (X : TangentSpace Q.evolutionModel z)
    (ht : mfderiv Q.evolutionModel 𝓘(ℝ,ℝ) D.time z X = (1:ℝ))
    (hq : mfderiv Q.evolutionModel Q.model D.configuration z X = D.velocity z) :
    (∀ i : Fin Q.dim, fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z X) =
      L.partialX φ i (φ.stateChart D z)) ↔ X = L.regularFieldInChart φ z := by
  have hc := (φ.secondOrder_components_iff z hz X).mpr ⟨ht,hq⟩
  have hs : φ.stateDerivative z X = (1,((φ.stateChart D z).2.2,(φ.stateDerivative z X).2.2)) :=
    Prod.ext hc.1 (Prod.ext hc.2 rfl)
  constructor
  · intro h
    have ha := (L.coordinateEulerLagrange_iff_regularAcceleration hL φ
      ((φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz))
      (φ.stateDerivative z X).2.2).mp (by simpa only [← hs] using h)
    apply φ.stateChart_derivative_injective D z hz
    change φ.stateDerivative z X = φ.stateDerivative z (L.regularFieldInChart φ z)
    rw [hs,L.regularFieldInChart_coordinates φ z hz,ha]
  · rintro rfl
    exact L.regularFieldInChart_eulerLagrange hL φ z hz

/-- Original stationary histories are exactly the histories whose state tangents agree with every valid local Lagrangian field. -/
theorem stationary_iff_regularFieldInChart (hL : L.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    L.IsStationary γ ↔ ∀ (φ : ConfigurationChart Q) (t : I.Point), γ.history t ∈ φ.chart.source →
      γ.stateTangent t = L.regularFieldInChart φ (γ.stateHistory t) := by
  rw [L.stationary_iff_eulerLagrange]
  constructor
  · intro h φ t hφ
    apply (L.secondOrder_eulerLagrange_iff_eq_regularFieldInChart hL φ (γ.stateHistory t) hφ
      (γ.stateTangent t) (γ.stateTangent_time t) (γ.stateTangent_configuration t)).mp
    intro i
    rw [← L.partialV_scalarDeriv_eq_stateDerivative γ φ t hφ i]
    exact h φ t hφ i
  · intro h φ t hφ i
    rw [L.partialV_scalarDeriv_eq_stateDerivative γ φ t hφ i, h φ t hφ]
    exact L.regularFieldInChart_eulerLagrange hL φ (γ.stateHistory t) hφ i

end AOCM.Lagrangian
