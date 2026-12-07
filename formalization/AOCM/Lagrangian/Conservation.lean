/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Motion
public import AOCM.Lagrangian.EulerLagrange

/-!
# Cyclic momentum and Lagrangian energy balance

The original stationary-history results follow from the checked Euler–Lagrange
criterion. Coordinate formulas are identified with the original momentum,
energy and explicit time derivative. No regular Hessian or global chart for
the energy balance is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The intrinsic momentum evaluated on a coordinate vector is the corresponding coordinate velocity partial. -/
theorem momentum_coordinateVector (φ : ConfigurationChart Q) (i : Fin Q.dim)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    L.momentum z (φ.coordinateVector i (D.configuration z)) =
      L.partialV φ i (φ.stateChart D z) := by
  have h := congrArg (fun A => A (φ.coordinateVector i (D.configuration z)))
    (L.momentum_coordinate φ z hz)
  change L.momentum z (φ.coordinateVector i (D.configuration z)) =
    L.coordinateMomentum φ (φ.stateChart D z)
      (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (D.configuration z)
        (φ.coordinateVector i (D.configuration z))) at h
  rw [φ.derivative_coordinateVector i _ hz] at h
  simpa [coordinateMomentum, partialV] using h

/-- The momentum conjugate to a cyclic coordinate is constant along a stationary history in that chart. -/
theorem cyclic_momentum_constant {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.IsStationary γ) (φ : ConfigurationChart Q) (i : Fin Q.dim)
    (hc : L.IsCyclic φ i) (hchart : ∀ t, γ.history t ∈ φ.chart.source) :
    ∃ c : ℝ, ∀ t, L.momentum (γ.stateHistory t)
      (φ.coordinateVector i (γ.history t)) = c := by
  let f : I.Point → ℝ := fun t => L.partialV φ i (φ.stateChart D (γ.stateHistory t))
  have hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) 1 f := by
    intro t
    have hP := L.partialV_history_contDiffAt φ γ i t.property
      (by simpa only [I.extend_apply] using hchart t)
    have h := hP.contMDiffAt.comp t (contMDiff_subtype_val t)
    simpa only [Function.comp_def,I.extend_apply] using h
  have he := L.eulerLagrange_of_stationary γ hγ
  have hd : ∀ t, I.scalarDeriv f t = 0 := by
    intro t
    exact (he φ t (hchart t) i).trans
      (hc _ ((φ.stateChart D).map_source ((φ.mem_stateChart_source D _).mpr (hchart t))))
  have hconst := (I.scalarDeriv_zero_iff_constant f hf).mp hd
  let t₀ : I.Point := ⟨I.nonempty.choose,I.nonempty.choose_spec⟩
  refine ⟨f t₀,fun t => ?_⟩
  exact (L.momentum_coordinateVector φ i (γ.stateHistory t) (hchart t)).trans (hconst t t₀)

/-- The momentum conjugate to a cyclic coordinate is constant on every
chart-contained open subinterval of a stationary history's original domain. -/
theorem cyclic_momentum_constantOn {I J : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.IsStationary γ) (hJI : J.openSet ≤ I.openSet)
    (φ : ConfigurationChart Q) (i : Fin Q.dim) (hc : L.IsCyclic φ i)
    (hchart : ∀ t : J.Point, γ.history (Set.inclusion hJI t) ∈ φ.chart.source) :
    ∃ c : ℝ, ∀ t : J.Point,
      L.momentum (γ.stateHistory (Set.inclusion hJI t))
        (φ.coordinateVector i (γ.history (Set.inclusion hJI t))) = c := by
  let k : ℝ → ℝ := fun s => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory s))
  let f : J.Point → ℝ := fun t => k t.val
  have hk (t : J.Point) : ContDiffAt ℝ 1 k t.val :=
    L.partialV_history_contDiffAt φ γ i (hJI t.property) (by
      have hext := I.extend_apply γ.history (Set.inclusion hJI t)
      change I.extend γ.history t.val = γ.history (Set.inclusion hJI t) at hext
      rw [hext]
      exact hchart t)
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f := fun t =>
    (hk t).contMDiffAt.comp t (contMDiff_subtype_val t)
  have hd : ∀ t, J.scalarDeriv f t = 0 := by
    intro t
    have he := L.eulerLagrange_of_stationary γ hγ φ (Set.inclusion hJI t) (hchart t) i
    rw [L.partialV_scalarDeriv_eq_deriv_history φ γ i (Set.inclusion hJI t) (hchart t)] at he
    have hzero : deriv k t.val = 0 := he.trans
      (hc _ ((φ.stateChart D).map_source
        ((φ.mem_stateChart_source D _).mpr (hchart t))))
    have hcomp := ((hk t).differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt.comp
      t (J.hasMFDerivAt_val t)
    have hscalar : J.scalarDeriv f t = deriv k t.val :=
      congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hcomp.mfderiv
    exact hscalar.trans hzero
  have hconst := (J.scalarDeriv_zero_iff_constant f hf).mp hd
  let t₀ : J.Point := ⟨J.nonempty.choose, J.nonempty.choose_spec⟩
  refine ⟨f t₀, fun t => ?_⟩
  have hp := L.momentum_coordinateVector φ i (γ.stateHistory (Set.inclusion hJI t)) (hchart t)
  have hext : f t = L.partialV φ i (φ.stateChart D (γ.stateHistory (Set.inclusion hJI t))) :=
    congrArg (fun z => L.partialV φ i (φ.stateChart D z))
      (I.extend_apply γ.stateHistory (Set.inclusion hJI t))
  exact hp.trans (hext.symm.trans (hconst t t₀))

/-- The original Lagrangian energy has the coordinate expression p(v) - L. -/
theorem energy_inChart (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    L.energy z = L.coordinateMomentum φ (φ.stateChart D z) (φ.stateChart D z).2.2 -
      L.inChart φ (φ.stateChart D z) := by
  unfold energy
  rw [L.momentum_coordinate φ z hz,L.inChart_at φ z hz]
  rfl

/-- Holding the intrinsic configuration and velocity fixed gives the coordinate partial time derivative. -/
theorem timeDerivative_inChart (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) :
    L.timeDerivative z = fderiv ℝ (L.inChart φ) (φ.stateChart D z) (1,(0,0)) := by
  let x := (φ.stateChart D z).2
  have heq : (fun s => L.extend (Q.state s (D.configuration z) (D.velocity z))) =ᶠ[𝓝 (D.time z)]
      (fun s : ℝ => L.inChart φ (s,x)) := by
    have hmem : ∀ᶠ s : ℝ in 𝓝 (D.time z), Q.state s (D.configuration z) (D.velocity z) ∈ D.openSet :=
      (continuous_id.prodMk continuous_const).continuousAt (D.openSet.isOpen.mem_nhds z.property)
    filter_upwards [hmem] with s hs
    let w : D.Point := ⟨Q.state s (D.configuration z) (D.velocity z),hs⟩
    exact (L.extend_at w).trans (L.inChart_at φ w hz).symm
  have hi : HasFDerivAt (fun s : ℝ => (s,x))
      (ContinuousLinearMap.inl ℝ ℝ (Q.ModelSpace × Q.ModelSpace)) (D.time z) := by
    convert! (hasFDerivAt_id (D.time z)).prodMk (hasFDerivAt_const x (D.time z)) using 1
  have hL := (L.inChart_contDiffAt φ ((φ.stateChart D).map_source
    ((φ.mem_stateChart_source D z).mpr hz))).differentiableAt (by simp)
  have hd := hL.hasFDerivAt.comp (D.time z) hi
  change deriv (fun s => L.extend (Q.state s (D.configuration z) (D.velocity z))) (D.time z) = _
  rw [heq.deriv_eq]
  exact hd.hasDerivAt.deriv

/-- The Euler–Lagrange equations determine the momentum rate on every coordinate tangent vector. -/
theorem coordinateMomentum_history_rate {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.SatisfiesEulerLagrange γ) (φ : ConfigurationChart Q) (t : I.Point)
    (hφ : γ.history t ∈ φ.chart.source) (u : Q.ModelSpace) :
    deriv (fun s : ℝ => L.coordinateMomentum φ (φ.stateChart D (I.extend γ.stateHistory s))) t u =
      fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t)) (0,(u,0)) := by
  let Z : ℝ → Coordinates.State Q.ModelSpace := fun s => φ.stateChart D (I.extend γ.stateHistory s)
  let P : ℝ → Q.ModelSpace →L[ℝ] ℝ := fun s => L.coordinateMomentum φ (Z s)
  have hZ : ContDiffAt ℝ 1 Z t := stateHistory_inChart_contDiffAt φ γ t.property
    (by simpa only [I.extend_apply] using hφ)
  have hz : Z t ∈ (φ.stateChart D).target := by
    simpa only [Z,I.extend_apply] using (φ.stateChart D).map_source
      ((φ.mem_stateChart_source D (γ.stateHistory t)).mpr hφ)
  have hP : ContDiffAt ℝ 1 P t :=
    ((L.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t:ℝ) hZ
  have hb (i : Fin Q.dim) : deriv P t (EuclideanSpace.single i 1) =
      fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t)) (0,(EuclideanSpace.single i 1,0)) := by
    have he := hγ φ t hφ i
    rw [L.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ] at he
    have hk := ((hP.differentiableAt (by norm_num)).hasDerivAt.clm_apply
      (hasDerivAt_const (t:ℝ) (EuclideanSpace.single i (1:ℝ)))).deriv
    change deriv (fun s => P s (EuclideanSpace.single i 1)) t = _ at hk
    change deriv (fun s => P s (EuclideanSpace.single i 1)) t = _ at he
    simp only [map_zero,add_zero] at hk
    exact hk.symm.trans he
  let A : Q.ModelSpace →L[ℝ] ℝ := deriv P t
  let B : Q.ModelSpace →L[ℝ] ℝ :=
    (fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t))).comp
      ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
        (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.ModelSpace))
  have he : A = B := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    simpa [A,B] using hb i
  exact congrArg (fun C => C u) he

/-- Along every original stationary history, the Lagrangian energy rate is minus the explicit time partial. -/
theorem energy_balance {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.IsStationary γ) (t : I.Point) :
    I.scalarDeriv (L.energy ∘ γ.stateHistory) t = -L.timeDerivative (γ.stateHistory t) := by
  let φ := ConfigurationChart.centeredAt (γ.history t)
  have hφ : γ.history t ∈ φ.chart.source := mem_chart_source _ _
  let Z : ℝ → Coordinates.State Q.ModelSpace := fun s => φ.stateChart D (I.extend γ.stateHistory s)
  let P : ℝ → Q.ModelSpace →L[ℝ] ℝ := fun s => L.coordinateMomentum φ (Z s)
  let E : ℝ → ℝ := fun s => P s (Z s).2.2 - L.inChart φ (Z s)
  have hZ : ContDiffAt ℝ 1 Z t := stateHistory_inChart_contDiffAt φ γ t.property
    (by simpa only [I.extend_apply] using hφ)
  have hz : Z t ∈ (φ.stateChart D).target := by
    simpa only [Z,I.extend_apply] using (φ.stateChart D).map_source
      ((φ.mem_stateChart_source D (γ.stateHistory t)).mpr hφ)
  have hP : ContDiffAt ℝ 1 P t :=
    ((L.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t:ℝ) hZ
  have hL := (L.inChart_contDiffAt φ hz).differentiableAt (by simp)
  have hZ' := (hZ.differentiableAt (by norm_num)).hasDerivAt
  have hP' := (hP.differentiableAt (by norm_num)).hasDerivAt
  have hLE := (hL.hasFDerivAt.comp (t:ℝ) (hZ.differentiableAt (by norm_num)).hasFDerivAt).hasDerivAt
  have hE := (hP'.clm_apply hZ'.snd.snd).sub hLE
  have hcomp := φ.extendedStateHistory_deriv_components γ t hφ
  have hfield : deriv Z t = (1,((Z t).2.2,(deriv Z t).2.2)) := by
    refine Prod.ext hcomp.1 (Prod.ext ?_ rfl)
    simpa only [Z,I.extend_apply] using hcomp.2
  have hrate := L.coordinateMomentum_history_rate γ (L.eulerLagrange_of_stationary γ hγ)
    φ t hφ (Z t).2.2
  have hrate' : deriv P t (Z t).2.2 = fderiv ℝ (L.inChart φ) (Z t) (0,((Z t).2.2,0)) := by
    simpa only [Z,I.extend_apply] using hrate
  have hval : deriv P t (Z t).2.2 + P t (deriv Z t).2.2 -
      fderiv ℝ (L.inChart φ) (Z t) (deriv Z t) =
        -fderiv ℝ (L.inChart φ) (Z t) (1,(0,0)) := by
    rw [hrate']
    change fderiv ℝ (L.inChart φ) (Z t) (0,((Z t).2.2,0)) +
      fderiv ℝ (L.inChart φ) (Z t) (0,(0,(deriv Z t).2.2)) -
      fderiv ℝ (L.inChart φ) (Z t) (deriv Z t) = _
    conv_lhs => arg 2; arg 2; rw [hfield]
    have hs : (1,((Z t).2.2,(deriv Z t).2.2)) =
        ((1:ℝ),((0:Q.ModelSpace),(0:Q.ModelSpace))) +
          ((0:ℝ),((Z t).2.2,(0:Q.ModelSpace))) + ((0:ℝ),((0:Q.ModelSpace),(deriv Z t).2.2)) := by simp
    rw [hs,map_add,map_add]
    ring
  have hEd : HasDerivAt E (-fderiv ℝ (L.inChart φ) (Z t) (1,(0,0))) t := by
    convert! hE using 1
    exact hval.symm
  have heq : (L.energy ∘ γ.stateHistory) =ᶠ[𝓝 t] (fun s : I.Point => E s) := by
    filter_upwards [γ.history.contMDiff.continuous.continuousAt
      (φ.chart.open_source.mem_nhds hφ)] with s hs
    simpa only [E,P,Z,I.extend_apply,Function.comp_def] using L.energy_inChart φ (γ.stateHistory s) hs
  have hscalar := hEd.hasFDerivAt.hasMFDerivAt.comp t (I.hasMFDerivAt_val t)
  rw [I.scalarDeriv_congr heq]
  have hs : I.scalarDeriv (fun s : I.Point => E s) t =
      -fderiv ℝ (L.inChart φ) (Z t) (1,(0,0)) :=
    by
      convert! congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hscalar.mfderiv using 1
      change -fderiv ℝ (L.inChart φ) (Z t) (1,(0,0)) =
        (1:ℝ) * (-fderiv ℝ (L.inChart φ) (Z t) (1,(0,0)))
      exact (one_mul _).symm
  rw [hs,L.timeDerivative_inChart φ (γ.stateHistory t) hφ]
  simp only [Z,I.extend_apply]

end AOCM.Lagrangian
