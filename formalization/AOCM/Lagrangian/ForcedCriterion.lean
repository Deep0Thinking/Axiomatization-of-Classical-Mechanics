/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.ForcedVariation

/-!
# Equivalence of the Lagrange–d'Alembert principle and forced equations

Admitted coordinate perturbations extract each force component. The existing
fundamental lemma is applied to the position partial plus external force.
Together with the momentum-pairing argument this proves both directions for
all admitted fixed-endpoint variations, without a regular-Hessian assumption.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.GeneralizedForceLaw
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (F : GeneralizedForceLaw D)

/-- Evaluation on a smooth coordinate frame gives a C¹ scalar force component. -/
theorem component_contMDiffAt (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1
      (fun y => F.toFun y (φ.coordinateVector i (D.configuration y))) z := by
  have he := (((φ.coordinateVector_smooth i (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp z
      (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z)
  have h : ContMDiffAt Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) 1
      (fun y => (⟨D.configuration y, F.toFun y (φ.coordinateVector i (D.configuration y))⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) z :=
    (F.regular z).clm_bundle_apply he
  convert! (Bundle.contMDiffAt_totalSpace.mp h).2 using 1

end AOCM.GeneralizedForceLaw

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}
  (L : Lagrangian D) (F : GeneralizedForceLaw D)

/-- Coordinate test variations extract the forced scalar first-variation identity. -/
theorem integral_forced_component_variation {γ : AdmissibleHistory D I}
    (hγ : L.SatisfiesLagrangeDAlembert F γ) (φ : ConfigurationChart Q) (i : Fin Q.dim)
    {a b : ℝ} (hab : a < b) (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : ∀ t ∈ Set.Icc a b, I.extend γ.history t ∈ φ.chart.source)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (ha : η a = 0) (hb : η b = 0) :
    (∫ t in a..b,
      (L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory t)) +
        F.toFun (I.extend γ.stateHistory t)
          (φ.coordinateVector i (D.configuration (I.extend γ.stateHistory t)))) * η t +
      L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory t)) * deriv η t) = 0 := by
  let e : Q.ModelSpace := EuclideanSpace.single i 1
  obtain ⟨V, hV⟩ := Variation.exists_prescribed_coordinate_variation φ γ hab.le hI hφ
    (η := fun t => η t • e) (hη.smul contDiff_const) (by simp [ha]) (by simp [hb])
  have h0 : (0 : ℝ) ∈ Set.Ioo (-V.epsilon) V.epsilon :=
    ⟨neg_neg_of_pos V.epsilon_positive, V.epsilon_positive⟩
  have hA : ContinuousOn (fun t => fderiv ℝ (V.integrand L) (0, t) (1, 0)) (Set.Icc a b) := by
    intro t ht
    have h : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ (V.integrand L) p (1, 0)) (0, t) :=
      (((V.integrand_contDiffAt L ⟨h0, ht⟩).fderiv_right (m := 0)
        (by norm_num)).clm_apply contDiffAt_const).continuousAt
    exact (h.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hF : ContinuousOn (fun t => V.externalWork F (0, t)) (Set.Icc a b) := by
    intro t ht
    exact ((V.externalWork_contDiffAt F ⟨h0, ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hzero := hγ a b hab hI V
  rw [V.action_deriv L hab.le, ← intervalIntegral.integral_add
    (hA.intervalIntegrable_of_Icc hab.le) (hF.intervalIntegrable_of_Icc hab.le)] at hzero
  convert! hzero using 1
  apply intervalIntegral.integral_congr_Ioo_of_le hab.le
  intro t ht
  have htc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hp : (0, t) ∈ V.neighborhood := V.strip_subset ⟨h0, htc⟩
  have hvφ : V.toFun (0, t) ∈ φ.chart.source := by
    rw [V.initial t htc]
    exact hφ t htc
  obtain ⟨hstate, hparam, hparamt⟩ := hV t htc
  have hs : (⟨V.stateMap (0, t), V.stateMap_admitted ⟨h0, htc⟩⟩ : D.Point) =
      γ.stateHistory ⟨t, hI htc⟩ := Subtype.ext (V.initial_stateMap ht hI)
  have hd : deriv (fun s => η s • e) t = deriv η t • e :=
    ((hη.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.smul_const e).deriv
  dsimp only
  rw [V.integrand_parameter_inChart L φ ⟨h0, htc⟩ hvφ,
    V.externalWork_inChart F φ hp (V.stateMap_admitted ⟨h0, htc⟩) hvφ, hs]
  dsimp only [Variation.coordinateParameterMap]
  rw [hstate, hparam, hparamt, hd,
    show I.extend γ.stateHistory t = γ.stateHistory ⟨t, hI htc⟩ from
      I.extend_apply γ.stateHistory ⟨t, hI htc⟩]
  rw [map_smul, F.inChart_basis φ (γ.stateHistory ⟨t, hI htc⟩)
    (by
      have h := hφ t htc
      rw [show I.extend γ.history t = γ.history ⟨t, hI htc⟩ from
        I.extend_apply γ.history ⟨t, hI htc⟩] at h
      exact h) i]
  have hv : ((0 : ℝ), (η t • e, deriv η t • e)) =
      η t • ((0 : ℝ), (e, (0:Q.ModelSpace))) +
        deriv η t • ((0 : ℝ), ((0:Q.ModelSpace), e)) := by simp
  rw [hv, map_add, map_smul, map_smul]
  change (L.partialX φ i _ + _) * η t + L.partialV φ i _ * deriv η t =
    η t * L.partialX φ i _ + deriv η t * L.partialV φ i _ + η t * _
  ring

/-- The forced action principle implies the forced Euler–Lagrange equations in every chart. -/
theorem forcedEulerLagrange_of_lagrangeDAlembert (γ : AdmissibleHistory D I)
    (hγ : L.SatisfiesLagrangeDAlembert F γ) : L.SatisfiesForcedEulerLagrange F γ := by
  intro φ t hφ i
  let S := (I.openSet : Set ℝ) ∩ (I.extend γ.history) ⁻¹' φ.chart.source
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) Q.model 2 (I.extend γ.history) I.openSet := by
    intro s hs
    exact ((I.contMDiffAt_extend_iff γ.history ⟨s, hs⟩).mpr
      (γ.history.contMDiff ⟨s, hs⟩)).contMDiffWithinAt
  have hS : IsOpen S := hc.continuousOn.isOpen_inter_preimage I.openSet.isOpen φ.chart.open_source
  have htS : (t : ℝ) ∈ S := ⟨t.property, by
    change I.extend γ.history t ∈ φ.chart.source
    simpa only [I.extend_apply] using hφ⟩
  have hP : ∀ s ∈ S, ContDiffAt ℝ 1
      (fun u => L.partialV φ i (φ.stateChart D (I.extend γ.stateHistory u))) s :=
    fun s hs => L.partialV_history_contDiffAt φ γ i hs.1 hs.2
  have hF : ContinuousOn (fun u => F.toFun (I.extend γ.stateHistory u)
      (φ.coordinateVector i (D.configuration (I.extend γ.stateHistory u)))) S := by
    intro s hs
    have hz := (I.contMDiffAt_extend_iff γ.stateHistory ⟨s, hs.1⟩).mpr
      (γ.stateHistory_contMDiff ⟨s, hs.1⟩)
    have hq : D.configuration (I.extend γ.stateHistory s) ∈ φ.chart.source := by
      rw [show I.extend γ.stateHistory s = γ.stateHistory ⟨s, hs.1⟩ from
        I.extend_apply γ.stateHistory ⟨s, hs.1⟩]
      have hφs : I.extend γ.history s ∈ φ.chart.source := hs.2
      rw [show I.extend γ.history s = γ.history ⟨s, hs.1⟩ from
        I.extend_apply γ.history ⟨s, hs.1⟩] at hφs
      exact hφs
    exact ((F.component_contMDiffAt φ _ hq i).comp s hz).continuousAt.continuousWithinAt
  have hX : ContinuousOn
      (fun u => L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory u))) S :=
    fun s hs => (L.partialX_history_contDiffAt φ γ i hs.1 hs.2).continuousAt.continuousWithinAt
  have hB : ContinuousOn (fun u =>
      L.partialX φ i (φ.stateChart D (I.extend γ.stateHistory u)) +
        F.toFun (I.extend γ.stateHistory u)
          (φ.coordinateVector i (D.configuration (I.extend γ.stateHistory u)))) S :=
    hX.add hF
  have heq := deriv_eq_of_integral_variations hS hP hB (fun a b hab hK η hη ha hb =>
    L.integral_forced_component_variation F hγ φ i hab (fun _ hs => (hK hs).1)
      (fun _ hs => (hK hs).2) hη ha hb) htS
  rw [L.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ]
  erw [I.extend_apply γ.stateHistory t] at heq
  exact heq

/-- The forced action principle and the forced differential equations are equivalent. -/
theorem lagrangeDAlembert_iff_forcedEulerLagrange (γ : AdmissibleHistory D I) :
    L.SatisfiesLagrangeDAlembert F γ ↔ L.SatisfiesForcedEulerLagrange F γ :=
  ⟨L.forcedEulerLagrange_of_lagrangeDAlembert F γ,
    L.lagrangeDAlembert_of_forcedEulerLagrange F γ⟩

end AOCM.Lagrangian
