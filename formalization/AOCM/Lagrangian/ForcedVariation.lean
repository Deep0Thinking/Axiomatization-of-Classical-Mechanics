/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.ForcedWork

/-!
# The forced Euler–Lagrange equations imply the Lagrange–d'Alembert principle

The external-work term is included in the derivative of the intrinsic
momentum–variation pairing. Fixed endpoints and the fundamental theorem of
calculus then give the original action variation plus external work.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Lagrangian.Variation
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Variation γ a b)

/-- The forced equation gives the actual time derivative of momentum along a variation. -/
theorem initial_forced_momentum_rate (L : Lagrangian D) (F : GeneralizedForceLaw D) (φ : ConfigurationChart Q)
    (hγ : L.SatisfiesForcedEulerLagrange F γ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) (hφ : V.toFun (0, t) ∈ φ.chart.source) (u : Q.ModelSpace) :
    fderiv ℝ (V.coordinateMomentumMap L φ) (0, t) (0, 1) u =
      fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0, t)) (0, (u, 0)) +
        F.inChart φ (γ.stateHistory ⟨t, hI ⟨ht.1.le, ht.2.le⟩⟩) u := by
  let τ : I.Point := ⟨t, hI ⟨ht.1.le, ht.2.le⟩⟩
  have hp : (0, t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
    ⟨⟨neg_neg_of_pos V.epsilon_positive, V.epsilon_positive⟩, ⟨ht.1.le, ht.2.le⟩⟩
  have hreg := V.coordinateMomentumMap_contDiffAt L φ (V.strip_subset hp) (V.stateMap_admitted hp) hφ
  have hq : V.toFun (0, t) = γ.history τ := (V.initial t hp.2).trans (I.extend_apply γ.history τ)
  have hφ' : γ.history τ ∈ φ.chart.source := by rwa [← hq]
  have hb (i : Fin Q.dim) :
      fderiv ℝ (V.coordinateMomentumMap L φ) (0, t) (0, 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0, t)) (0, (EuclideanSpace.single i 1, 0)) +
          F.inChart φ (γ.stateHistory τ) (EuclideanSpace.single i 1) := by
    let k : ℝ → ℝ := fun s => V.coordinateMomentumMap L φ (0, s) (EuclideanSpace.single i 1)
    have hi : HasFDerivAt (fun s : ℝ => (0, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
      convert! (hasFDerivAt_const (0 : ℝ) t).prodMk (hasFDerivAt_id t) using 1
    have hk := ((hreg.differentiableAt (by norm_num)).hasFDerivAt.comp t hi).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i 1) t)
    have hk' : ContDiffAt ℝ 1 k t :=
      (hreg.comp t (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    have heq : (fun s : I.Point => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) =ᶠ[𝓝 τ]
        (fun s : I.Point => k s.val) := by
      have hV := ((V.regular (0, t) (V.strip_subset hp)).contMDiffAt
        (V.open_neighborhood.mem_nhds (V.strip_subset hp))).continuousAt
      have hchart := hV (φ.chart.open_source.mem_nhds hφ)
      have hmap : ContinuousAt (fun s : I.Point => ((0 : ℝ), s.val)) τ :=
        continuousAt_const.prodMk continuous_subtype_val.continuousAt
      filter_upwards [continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds ht),
        hmap hchart] with s hs hφs
      have hstate := V.initial_coordinateStateMap φ hs hI hφs
      change _ = L.coordinateMomentum φ (V.coordinateStateMap φ (0, s.val)) (EuclideanSpace.single i 1)
      rw [hstate]
      rfl
    have hc := ((hk'.differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt).comp τ (I.hasMFDerivAt_val τ)
    have hscalar : I.scalarDeriv (fun s : I.Point => k s.val) τ = deriv k t := by
      exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hc.mfderiv
    have he := hγ φ τ hφ' i
    have hdk := hk.hasDerivAt.deriv
    change deriv k t = _ at hdk
    rw [I.scalarDeriv_congr heq, hscalar, hdk] at he
    rw [V.initial_coordinateStateMap φ ht hI hφ]
    convert! he using 1
    all_goals simp [F.inChart_basis φ (γ.stateHistory τ) hφ' i, Lagrangian.partialX]
    rfl
  let A : Q.ModelSpace →L[ℝ] ℝ := fderiv ℝ (V.coordinateMomentumMap L φ) (0, t) (0, 1)
  let B : Q.ModelSpace →L[ℝ] ℝ := (fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0, t))).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
      (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.ModelSpace)) + F.inChart φ (γ.stateHistory τ)
  have he : A = B := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    simpa [A, B] using hb i
  exact congrArg (fun f => f u) he

/-- The derivative of the momentum pairing contains both action variation and virtual work. -/
theorem forced_firstVariation_eq_pairing_rate (L : Lagrangian D) (F : GeneralizedForceLaw D)
    (hγ : L.SatisfiesForcedEulerLagrange F γ) {t : ℝ} (ht : t ∈ Set.Ioo a b)
    (hI : Set.Icc a b ⊆ I.openSet) :
    fderiv ℝ (V.integrand L) (0, t) (1, 0) + V.externalWork F (0, t) =
      fderiv ℝ (V.momentumPairing L) (0, t) (0, 1) := by
  let φ := ConfigurationChart.centeredAt (V.toFun (0, t))
  have hφ : V.toFun (0, t) ∈ φ.chart.source := mem_chart_source _ _
  have hp : (0, t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
    ⟨⟨neg_neg_of_pos V.epsilon_positive, V.epsilon_positive⟩, ⟨ht.1.le, ht.2.le⟩⟩
  have hs : (⟨V.stateMap (0, t), V.stateMap_admitted hp⟩ : D.Point) =
      γ.stateHistory ⟨t, hI ⟨ht.1.le, ht.2.le⟩⟩ := Subtype.ext (V.initial_stateMap ht hI)
  rw [V.integrand_parameter_inChart L φ hp hφ,
    V.momentumPairing_time_fderiv L φ hp hφ,
    V.initial_forced_momentum_rate L F φ hγ ht hI hφ,
    V.externalWork_inChart F φ (V.strip_subset hp) (V.stateMap_admitted hp) hφ, hs]
  let η := V.coordinateParameterMap φ (0, t)
  let η' := fderiv ℝ (V.coordinateParameterMap φ) (0, t) (0, 1)
  let A := fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0, t))
  have ha : A (0, (η, η')) = A (0, (η, 0)) + A (0, (0, η')) := by
    rw [← map_add]
    congr 1
    simp
  change A (0, (η, η')) + _ = (A (0, (η, 0)) + _) + A (0, (0, η'))
  rw [ha]
  ring

/-- Integrating the momentum-pairing derivative gives the forced variational identity. -/
theorem action_deriv_add_work_eq_zero (L : Lagrangian D) (F : GeneralizedForceLaw D)
    (hγ : L.SatisfiesForcedEulerLagrange F γ) (hab : a < b)
    (hI : Set.Icc a b ⊆ I.openSet) :
    deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 +
      (∫ t in a..b, V.externalWork F (0, t)) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-V.epsilon) V.epsilon :=
    ⟨neg_neg_of_pos V.epsilon_positive, V.epsilon_positive⟩
  have hc : ContinuousOn (fun t => V.momentumPairing L (0, t)) (Set.Icc a b) := by
    intro t ht
    exact ((V.momentumPairing_contDiffAt L ⟨h0, ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have ha : ContinuousOn (fun t => fderiv ℝ (V.integrand L) (0, t) (1, 0)) (Set.Icc a b) := by
    intro t ht
    have h : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (V.integrand L) p (1, 0)) (0, t) :=
      (((V.integrand_contDiffAt L (p := (0, t)) ⟨h0, ht⟩).fderiv_right
      (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
    exact (h.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hf : ContinuousOn (fun t => V.externalWork F (0, t)) (Set.Icc a b) := by
    intro t ht
    exact ((V.externalWork_contDiffAt F ⟨h0, ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun s => V.momentumPairing L (0, s))
        (fderiv ℝ (V.integrand L) (0, t) (1, 0) + V.externalWork F (0, t)) t := by
    have hp : (0, t) ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b :=
      ⟨h0, ⟨ht.1.le, ht.2.le⟩⟩
    have hi : HasFDerivAt (fun s : ℝ => (0, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
      convert! (hasFDerivAt_const (0 : ℝ) t).prodMk (hasFDerivAt_id t) using 1
    have h := ((V.momentumPairing_contDiffAt L hp).differentiableAt
      (by norm_num)).hasFDerivAt.comp t hi
    convert! h.hasDerivAt using 1
    exact V.forced_firstVariation_eq_pairing_rate L F hγ ht hI
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc hd
    ((ha.add hf).intervalIntegrable_of_Icc hab.le)
  rw [intervalIntegral.integral_add (ha.intervalIntegrable_of_Icc hab.le)
    (hf.intervalIntegrable_of_Icc hab.le),
    V.momentumPairing_endpoint L hab.le h0 (Or.inr rfl),
    V.momentumPairing_endpoint L hab.le h0 (Or.inl rfl), sub_self] at hi
  rw [V.action_deriv L hab.le]
  exact hi

end AOCM.Lagrangian.Variation

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (L : Lagrangian D) (F : GeneralizedForceLaw D)

/-- Forced Euler–Lagrange histories satisfy the original forced action principle. -/
theorem lagrangeDAlembert_of_forcedEulerLagrange {I : TimeInterval}
    (γ : AdmissibleHistory D I) (hγ : L.SatisfiesForcedEulerLagrange F γ) :
    L.SatisfiesLagrangeDAlembert F γ := by
  intro a b hab hI V
  exact V.action_deriv_add_work_eq_zero L F hγ hab hI

end AOCM.Lagrangian
