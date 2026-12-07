/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.FirstVariation
public import AOCM.Lagrangian.FundamentalLemma
public import AOCM.Lagrangian.TestVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary action and the Euler–Lagrange equations

A single intrinsic momentum–variation pairing is evaluated in local charts.
The original Euler–Lagrange equation makes its time derivative the first
variation. Its endpoint values vanish. No single chart for the whole variation,
regular Hessian, or initial-curve equality beyond the test segment is assumed.
Conversely, admitted local coordinate tests give an integral identity;
integration by parts and a fixed-sign residual argument recover every component
equation. Both directions use the original histories and variations.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian.Variation
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Variation γ a b)

/-- The intrinsic scalar pairing of momentum with the variation vector, defined through the original fiber derivative. -/
def momentumPairing (L : Lagrangian D) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (L.fiberFunction p.2 (V.toFun p)) (V.velocityVector p) (V.parameterVector p)

/-- Coordinate momentum along the actual two-parameter variation state. -/
def coordinateMomentumMap (L : Lagrangian D) (φ : ConfigurationChart Q) :
    ℝ × ℝ → Q.ModelSpace →L[ℝ] ℝ := L.coordinateMomentum φ ∘ V.coordinateStateMap φ

/-- The coordinate variation vector at fixed physical time. -/
def coordinateParameterMap (φ : ConfigurationChart Q) (p : ℝ × ℝ) : Q.ModelSpace :=
  fderiv ℝ (V.coordinateMap φ) p (1,0)

/-- The intrinsic momentum pairing equals its coordinate expression wherever the variation state is admitted. -/
theorem momentumPairing_inChart (L : Lagrangian D) (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hD : V.stateMap p ∈ D.openSet)
    (hφ : V.toFun p ∈ φ.chart.source) :
    V.momentumPairing L p = V.coordinateMomentumMap L φ p (V.coordinateParameterMap φ p) := by
  let z : D.Point := ⟨V.stateMap p,hD⟩
  have h := congrArg (fun A => A (V.parameterVector p)) (L.momentum_coordinate φ z hφ)
  change V.momentumPairing L p = L.coordinateMomentum φ (φ.ambientStateChart (V.stateMap p))
    (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (V.toFun p) (V.parameterVector p)) at h
  rw [← V.coordinateStateMap_eq φ hp hφ] at h
  exact h.trans (congrArg (L.coordinateMomentum φ (V.coordinateStateMap φ p))
    (V.coordinateMap_fderiv φ hp hφ (1,0)).symm)

/-- The momentum pairing agrees with its coordinate formula on an open neighborhood of every admitted chart state. -/
theorem momentumPairing_eventually_inChart (L : Lagrangian D) (φ : ConfigurationChart Q)
    {p : ℝ × ℝ} (hp : p ∈ V.neighborhood) (hD : V.stateMap p ∈ D.openSet)
    (hφ : V.toFun p ∈ φ.chart.source) :
    V.momentumPairing L =ᶠ[𝓝 p]
      (fun y => V.coordinateMomentumMap L φ y (V.coordinateParameterMap φ y)) := by
  have hs := ((V.stateMap_contMDiffOn p hp).contMDiffAt
    (V.open_neighborhood.mem_nhds hp)).continuousAt
  have hq := ((V.regular p hp).contMDiffAt (V.open_neighborhood.mem_nhds hp)).continuousAt
  filter_upwards [V.open_neighborhood.mem_nhds hp,
    hs (D.openSet.isOpen.mem_nhds hD),hq (φ.chart.open_source.mem_nhds hφ)] with y hy hyD hyφ
  exact V.momentumPairing_inChart L φ hy hyD hyφ

/-- Coordinate momentum along the variation is C¹ at admitted chart states. -/
theorem coordinateMomentumMap_contDiffAt (L : Lagrangian D) (φ : ConfigurationChart Q)
    {p : ℝ × ℝ} (hp : p ∈ V.neighborhood) (hD : V.stateMap p ∈ D.openSet)
    (hφ : V.toFun p ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (V.coordinateMomentumMap L φ) p := by
  have hy : V.coordinateStateMap φ p ∈ (φ.stateChart D).target := by
    rw [V.coordinateStateMap_eq φ hp hφ]
    exact (φ.stateChart D).map_source ((φ.mem_stateChart_source D ⟨V.stateMap p,hD⟩).mpr hφ)
  exact ((L.coordinateMomentum_contDiffAt φ hy).of_le (by simp)).comp p
    (V.coordinateStateMap_contDiffAt φ hp hφ)

/-- The coordinate variation vector is C¹ where the variation is C² in the chart. -/
theorem coordinateParameterMap_contDiffAt (φ : ConfigurationChart Q)
    {p : ℝ × ℝ} (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (V.coordinateParameterMap φ) p :=
  ((V.coordinateMap_contDiffAt φ hp hφ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The intrinsic momentum pairing is jointly C¹ throughout the original variation strip. -/
theorem momentumPairing_contDiffAt (L : Lagrangian D) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b) :
    ContDiffAt ℝ 1 (V.momentumPairing L) p := by
  let φ := ConfigurationChart.centeredAt (V.toFun p)
  have hφ : V.toFun p ∈ φ.chart.source := mem_chart_source _ _
  exact ((V.coordinateMomentumMap_contDiffAt L φ (V.strip_subset hp) (V.stateMap_admitted hp) hφ).clm_apply
    (V.coordinateParameterMap_contDiffAt φ (V.strip_subset hp) hφ)).congr_of_eventuallyEq
      (V.momentumPairing_eventually_inChart L φ (V.strip_subset hp) (V.stateMap_admitted hp) hφ)

/-- The product rule differentiates the actual scalar momentum pairing in any valid local chart. -/
theorem momentumPairing_time_fderiv (L : Lagrangian D) (φ : ConfigurationChart Q)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b)
    (hφ : V.toFun p ∈ φ.chart.source) :
    fderiv ℝ (V.momentumPairing L) p (0,1) =
      fderiv ℝ (V.coordinateMomentumMap L φ) p (0,1) (V.coordinateParameterMap φ p) +
      V.coordinateMomentumMap L φ p (fderiv ℝ (V.coordinateParameterMap φ) p (0,1)) := by
  have hP := ((V.coordinateMomentumMap_contDiffAt L φ (V.strip_subset hp)
    (V.stateMap_admitted hp) hφ).differentiableAt (by norm_num)).hasFDerivAt
  have hη := ((V.coordinateParameterMap_contDiffAt φ (V.strip_subset hp) hφ).differentiableAt
    (by norm_num)).hasFDerivAt
  rw [(V.momentumPairing_eventually_inChart L φ (V.strip_subset hp)
    (V.stateMap_admitted hp) hφ).fderiv_eq, (hP.clm_apply hη).fderiv]
  exact add_comm _ _

/-- The momentum pairing vanishes at each fixed endpoint. -/
theorem momentumPairing_endpoint (L : Lagrangian D) (hab : a ≤ b) {e t : ℝ}
    (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) (ht : t = a ∨ t = b) :
    V.momentumPairing L (e,t) = 0 := by
  unfold momentumPairing
  rw [V.parameterVector_endpoint hab he ht,map_zero]


/-- On the interior of the varied segment, the initial position and velocity agree with the original history. -/
theorem initial_stateMap {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) :
    V.stateMap (0,t) = (γ.stateHistory ⟨t,hI ⟨ht.1.le,ht.2.le⟩⟩).val := by
  let τ : I.Point := ⟨t,hI ⟨ht.1.le,ht.2.le⟩⟩
  have heq : (fun s => V.toFun (0,s)) =ᶠ[𝓝 t] I.extend γ.history := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact V.initial s ⟨hs.1.le,hs.2.le⟩
  have hq : V.toFun (0,t) = γ.history τ := heq.eq_of_nhds.trans (I.extend_apply γ.history τ)
  have hd := congrArg (fun A : ℝ →L[ℝ] Q.ModelSpace => A 1)
    (heq.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := Q.model))
  rw [I.mfderiv_extend γ.history τ ((γ.history.contMDiff τ).of_le (by norm_num))] at hd
  have hp : (0,t) ∈ V.neighborhood := V.strip_subset
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,⟨ht.1.le,ht.2.le⟩⟩
  have hv : V.velocityVector (0,t) = γ.history.velocity τ := (V.slice_velocity hp).symm.trans hd
  exact Prod.ext rfl (Bundle.TotalSpace.ext hq (heq_of_eq hv))

/-- The initial coordinate variation state agrees with the admitted history state on the segment interior. -/
theorem initial_coordinateStateMap (φ : ConfigurationChart Q) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : V.toFun (0,t) ∈ φ.chart.source) :
    V.coordinateStateMap φ (0,t) = φ.stateChart D (γ.stateHistory ⟨t,hI ⟨ht.1.le,ht.2.le⟩⟩) := by
  have hp : (0,t) ∈ V.neighborhood := V.strip_subset
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,⟨ht.1.le,ht.2.le⟩⟩
  rw [V.coordinateStateMap_eq φ hp hφ,V.initial_stateMap ht hI]
  rfl

/-- The original Euler–Lagrange equations determine the time derivative of coordinate momentum on every test vector. -/
theorem initial_momentum_rate (L : Lagrangian D) (φ : ConfigurationChart Q)
    (hγ : L.SatisfiesEulerLagrange γ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) (hφ : V.toFun (0,t) ∈ φ.chart.source) (u : Q.ModelSpace) :
    fderiv ℝ (V.coordinateMomentumMap L φ) (0,t) (0,1) u =
      fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0,t)) (0,(u,0)) := by
  let τ : I.Point := ⟨t,hI ⟨ht.1.le,ht.2.le⟩⟩
  have hp : (0,t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,⟨ht.1.le,ht.2.le⟩⟩
  have hreg := V.coordinateMomentumMap_contDiffAt L φ (V.strip_subset hp) (V.stateMap_admitted hp) hφ
  have hq : V.toFun (0,t) = γ.history τ := (V.initial t hp.2).trans (I.extend_apply γ.history τ)
  have hφ' : γ.history τ ∈ φ.chart.source := by rwa [← hq]
  have hb (i : Fin Q.dim) :
      fderiv ℝ (V.coordinateMomentumMap L φ) (0,t) (0,1) (EuclideanSpace.single i 1) =
        fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0,t)) (0,(EuclideanSpace.single i 1,0)) := by
    let k : ℝ → ℝ := fun s => V.coordinateMomentumMap L φ (0,s) (EuclideanSpace.single i 1)
    have hi : HasFDerivAt (fun s : ℝ => (0,s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
      convert! (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t) using 1
    have hk := ((hreg.differentiableAt (by norm_num)).hasFDerivAt.comp t hi).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i 1) t)
    have hk' : ContDiffAt ℝ 1 k t :=
      (hreg.comp t (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    have heq : (fun s : I.Point => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) =ᶠ[𝓝 τ]
        (fun s : I.Point => k s.val) := by
      have hV := ((V.regular (0,t) (V.strip_subset hp)).contMDiffAt
        (V.open_neighborhood.mem_nhds (V.strip_subset hp))).continuousAt
      have hchart := hV (φ.chart.open_source.mem_nhds hφ)
      have hmap : ContinuousAt (fun s : I.Point => ((0:ℝ),s.val)) τ :=
        continuousAt_const.prodMk continuous_subtype_val.continuousAt
      filter_upwards [continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds ht),
        hmap hchart] with s hs hφs
      have hstate := V.initial_coordinateStateMap φ hs hI hφs
      change _ = L.coordinateMomentum φ (V.coordinateStateMap φ (0,s.val)) (EuclideanSpace.single i 1)
      rw [hstate]
      rfl
    have hc := ((hk'.differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt).comp τ (I.hasMFDerivAt_val τ)
    have hscalar : I.scalarDeriv (fun s : I.Point => k s.val) τ = deriv k t := by
      exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hc.mfderiv
    have he := hγ φ τ hφ' i
    have hdk := hk.hasDerivAt.deriv
    change deriv k t = _ at hdk
    rw [I.scalarDeriv_congr heq,hscalar,hdk] at he
    rw [V.initial_coordinateStateMap φ ht hI hφ]
    convert! he using 1
    simp
  let A : Q.ModelSpace →L[ℝ] ℝ := fderiv ℝ (V.coordinateMomentumMap L φ) (0,t) (0,1)
  let B : Q.ModelSpace →L[ℝ] ℝ := (fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0,t))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.ModelSpace))
  have he : A = B := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    simpa [A,B] using hb i
  exact congrArg (fun f => f u) he

/-- Along an Euler–Lagrange history, the first-variation integrand is the time derivative of the intrinsic momentum pairing. -/
theorem firstVariation_eq_pairing_rate (L : Lagrangian D)
    (hγ : L.SatisfiesEulerLagrange γ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) :
    fderiv ℝ (V.integrand L) (0,t) (1,0) = fderiv ℝ (V.momentumPairing L) (0,t) (0,1) := by
  let φ := ConfigurationChart.centeredAt (V.toFun (0,t))
  have hφ : V.toFun (0,t) ∈ φ.chart.source := mem_chart_source _ _
  have hp : (0,t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,⟨ht.1.le,ht.2.le⟩⟩
  rw [V.integrand_parameter_inChart L φ hp hφ, V.momentumPairing_time_fderiv L φ hp hφ,
    V.initial_momentum_rate L φ hγ ht hI hφ]
  let η := V.coordinateParameterMap φ (0,t)
  let η' := fderiv ℝ (V.coordinateParameterMap φ) (0,t) (0,1)
  let A := fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0,t))
  change A (0,(η,η')) = A (0,(η,0)) + A (0,(0,η'))
  rw [← map_add]
  congr 1
  simp

/-- The scalar momentum pairing has the first-variation integrand as its derivative on the segment interior. -/
theorem momentumPairing_hasDerivAt (L : Lagrangian D)
    (hγ : L.SatisfiesEulerLagrange γ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) :
    HasDerivAt (fun s => V.momentumPairing L (0,s))
      (fderiv ℝ (V.integrand L) (0,t) (1,0)) t := by
  have hp : (0,t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,⟨ht.1.le,ht.2.le⟩⟩
  have hi : HasFDerivAt (fun s : ℝ => (0,s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
    convert! (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t) using 1
  have h := ((V.momentumPairing_contDiffAt L hp).differentiableAt (by norm_num)).hasFDerivAt.comp t hi
  convert! h.hasDerivAt using 1
  exact V.firstVariation_eq_pairing_rate L hγ ht hI

/-- The fundamental theorem of calculus and fixed endpoints make every permitted first variation vanish. -/
theorem action_deriv_eq_zero_of_eulerLagrange (L : Lagrangian D)
    (hγ : L.SatisfiesEulerLagrange γ) (hab : a < b) (hI : Set.Icc a b ⊆ I.openSet) :
    deriv (fun e => L.action a b (fun t => V.toFun (e,t))) 0 = 0 := by
  have h0 : (0:ℝ) ∈ Set.Ioo (-V.epsilon) V.epsilon :=
    ⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩
  have hcont : ContinuousOn (fun t => V.momentumPairing L (0,t)) (Set.Icc a b) := by
    intro t ht
    exact ((V.momentumPairing_contDiffAt L ⟨h0,ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hG : ContinuousOn (fun t => fderiv ℝ (V.integrand L) (0,t) (1,0)) (Set.Icc a b) := by
    intro t ht
    have h : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (V.integrand L) p (1,0)) (0,t) :=
      (((V.integrand_contDiffAt L (p := (0,t)) ⟨h0,ht⟩).fderiv_right (m := 0)
      (by norm_num)).clm_apply contDiffAt_const).continuousAt
    exact (h.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont
    (fun t ht => V.momentumPairing_hasDerivAt L hγ ht hI) (hG.intervalIntegrable_of_Icc hab.le)
  rw [V.action_deriv L hab.le,h,V.momentumPairing_endpoint L hab.le h0 (Or.inr rfl),
    V.momentumPairing_endpoint L hab.le h0 (Or.inl rfl),sub_self]

end AOCM.Lagrangian.Variation
namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Every history satisfying the original Euler–Lagrange equations is stationary for every original admissible variation. -/
theorem stationary_of_eulerLagrange {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.SatisfiesEulerLagrange γ) : L.IsStationary γ := by
  intro a b hab hI V
  exact V.action_deriv_eq_zero_of_eulerLagrange L hγ hab hI
end AOCM.Lagrangian

namespace AOCM
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} (L : Lagrangian D)

/-- The original C² history has a C¹ coordinate state curve near each admitted chart point. -/
theorem stateHistory_inChart_contDiffAt (φ : ConfigurationChart Q)
    (γ : AdmissibleHistory D I) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (fun s => φ.stateChart D (I.extend γ.stateHistory s)) t := by
  have he : I.extend γ.stateHistory t = γ.stateHistory ⟨t,ht⟩ := I.extend_apply γ.stateHistory ⟨t,ht⟩
  have hq : I.extend γ.history t = γ.history ⟨t,ht⟩ := I.extend_apply γ.history ⟨t,ht⟩
  have hs : I.extend γ.stateHistory t ∈ (φ.stateChart D).source := by
    rw [he,φ.mem_stateChart_source]
    change γ.history ⟨t,ht⟩ ∈ φ.chart.source
    rw [← hq]
    exact hφ
  have hc := (I.contMDiffAt_extend_iff γ.stateHistory ⟨t,ht⟩).mpr
    (γ.stateHistory_contMDiff ⟨t,ht⟩)
  exact ((((φ.stateChart_smooth D _ hs).contMDiffAt
    ((φ.stateChart D).open_source.mem_nhds hs)).of_le (by simp)).comp t hc).contDiffAt

/-- The coordinate Lagrangian differential along the actual state history is C¹ locally. -/
theorem inChart_fderiv_stateHistory_contDiffAt (φ : ConfigurationChart Q)
    (γ : AdmissibleHistory D I) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (fun s => fderiv ℝ (L.inChart φ)
      (φ.stateChart D (I.extend γ.stateHistory s))) t := by
  have he : I.extend γ.stateHistory t = γ.stateHistory ⟨t,ht⟩ := I.extend_apply γ.stateHistory ⟨t,ht⟩
  have hq : I.extend γ.history t = γ.history ⟨t,ht⟩ := I.extend_apply γ.history ⟨t,ht⟩
  have hs : I.extend γ.stateHistory t ∈ (φ.stateChart D).source := by
    rw [he,φ.mem_stateChart_source]
    change γ.history ⟨t,ht⟩ ∈ φ.chart.source
    rw [← hq]
    exact hφ
  exact (((L.inChart_contDiffAt φ ((φ.stateChart D).map_source hs)).fderiv_right
    (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).comp t (stateHistory_inChart_contDiffAt φ γ ht hφ))

/-- Each coordinate momentum component along the state history is C¹ on a valid chart neighborhood. -/
theorem partialV_history_contDiffAt (φ : ConfigurationChart Q)
    (γ : AdmissibleHistory D I) (i : Fin Q.dim) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (fun s => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory s))) t :=
  (L.inChart_fderiv_stateHistory_contDiffAt φ γ ht hφ).clm_apply contDiffAt_const

/-- Each configuration partial along the state history is C¹ on a valid chart neighborhood. -/
theorem partialX_history_contDiffAt (φ : ConfigurationChart Q)
    (γ : AdmissibleHistory D I) (i : Fin Q.dim) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (fun s => L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory s))) t :=
  (L.inChart_fderiv_stateHistory_contDiffAt φ γ ht hφ).clm_apply contDiffAt_const

/-- The original intrinsic time derivative of coordinate momentum equals the ordinary derivative of its local real representative. -/
theorem partialV_scalarDeriv_eq_deriv_history (φ : ConfigurationChart Q)
    (γ : AdmissibleHistory D I) (i : Fin Q.dim) (t : I.Point)
    (hφ : γ.history t ∈ φ.chart.source) :
    I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
      deriv (fun s => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory s))) t := by
  let f : I.Point → ℝ := fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))
  let P : ℝ → ℝ := fun s => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory s))
  have hP : ContDiffAt ℝ 1 P t := L.partialV_history_contDiffAt φ γ i t.property
    (by simpa only [I.extend_apply] using hφ)
  have heq : I.extend f =ᶠ[𝓝 (t : ℝ)] P := by
    filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
    have hf : I.extend f s = f ⟨s,hs⟩ := I.extend_apply f ⟨s,hs⟩
    have hg : I.extend γ.stateHistory s = γ.stateHistory ⟨s,hs⟩ := I.extend_apply γ.stateHistory ⟨s,hs⟩
    rw [hf]
    simp only [f,P,hg]
  have hext : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) 1 (I.extend f) t :=
    (hP.congr_of_eventuallyEq heq).contMDiffAt
  have hf := (I.contMDiffAt_extend_iff f t).mp hext
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f t (1 : ℝ) = deriv P t
  rw [← I.mfderiv_extend f t hf, mfderiv_eq_fderiv,heq.fderiv_eq]
  rfl

end Lagrangian
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} (L : Lagrangian D)

/-- A coordinate basis perturbation extracts the scalar position–momentum first-variation identity from stationarity. -/
theorem integral_component_variation_eq_zero {γ : AdmissibleHistory D I}
    (hγ : L.IsStationary γ) (φ : ConfigurationChart Q) (i : Fin Q.dim)
    {a b : ℝ} (hab : a < b) (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : ∀ t ∈ Set.Icc a b, I.extend γ.history t ∈ φ.chart.source)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (ha : η a = 0) (hb : η b = 0) :
    (∫ t in a..b,
      L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory t)) * η t +
      L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory t)) * deriv η t) = 0 := by
  let e : Q.ModelSpace := EuclideanSpace.single i 1
  have hz := L.integral_coordinate_variation_eq_zero hγ φ hab hI hφ
    (η := fun t => η t • e) (hη.smul contDiff_const)
    (by simp [ha]) (by simp [hb])
  convert! hz using 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  have hd : deriv (fun s => η s • e) t = deriv η t • e :=
    ((hη.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.smul_const e).deriv
  rw [hd]
  have hv : ((0:ℝ),(η t • e,deriv η t • e)) =
      η t • ((0:ℝ),(e,(0:Q.ModelSpace))) + deriv η t • ((0:ℝ),((0:Q.ModelSpace),e)) := by simp
  rw [hv,map_add,map_smul,map_smul]
  change L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory t)) * η t +
      L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory t)) * deriv η t =
    η t * L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory t)) +
      deriv η t * L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory t))
  ring

/-- Every stationary admissible history satisfies the original Euler–Lagrange equations in every valid configuration chart. -/
theorem eulerLagrange_of_stationary (γ : AdmissibleHistory D I)
    (hγ : L.IsStationary γ) : L.SatisfiesEulerLagrange γ := by
  intro φ t hφ i
  let S := (I.openSet : Set ℝ) ∩ (I.extend γ.history) ⁻¹' φ.chart.source
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) Q.model 2 (I.extend γ.history) I.openSet := by
    intro s hs
    exact ((I.contMDiffAt_extend_iff γ.history ⟨s,hs⟩).mpr
      (γ.history.contMDiff ⟨s,hs⟩)).contMDiffWithinAt
  have hS : IsOpen S := hc.continuousOn.isOpen_inter_preimage I.openSet.isOpen φ.chart.open_source
  have htS : (t : ℝ) ∈ S := ⟨t.property,by
    change I.extend γ.history t ∈ φ.chart.source
    simpa only [I.extend_apply] using hφ⟩
  have hP : ∀ s ∈ S, ContDiffAt ℝ 1
      (fun u => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory u))) s :=
    fun s hs => L.partialV_history_contDiffAt φ γ i hs.1 hs.2
  have hB : ContinuousOn
      (fun u => L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory u))) S :=
    fun s hs => (L.partialX_history_contDiffAt φ γ i hs.1 hs.2).continuousAt.continuousWithinAt
  have heq := deriv_eq_of_integral_variations hS hP hB (fun a b hab hK η hη ha hb =>
    L.integral_component_variation_eq_zero hγ φ i hab (fun _ hs => (hK hs).1)
      (fun _ hs => (hK hs).2) hη ha hb) htS
  rw [L.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ]
  simpa only [I.extend_apply] using heq

end Lagrangian

namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Actual first-variation criterion, in both directions. -/
theorem stationary_iff_eulerLagrange {I : TimeInterval} (γ : AdmissibleHistory D I) :
    L.IsStationary γ ↔ L.SatisfiesEulerLagrange γ := by
  exact ⟨L.eulerLagrange_of_stationary γ, L.stationary_of_eulerLagrange γ⟩

end Lagrangian
end AOCM
