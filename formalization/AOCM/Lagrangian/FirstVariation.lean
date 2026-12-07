/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Coordinates
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# First variation of the original action

The C² variation definition gives a jointly C¹ state map and action integrand.
Compactness of the time segment justifies differentiation under the integral.
Local chart formulas and vanishing endpoint variation vectors are derived from
the original data. The full Euler–Lagrange criterion remains a separate proof.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open MeasureTheory
namespace AOCM

/-- C¹ regularity on a parameter strip justifies differentiating the integral on the compact time segment. -/
theorem hasDerivAt_intervalIntegral_of_contDiffAt_strip
    {F : ℝ × ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hF : ∀ p ∈ Set.Ioo (-ε) ε ×ˢ Set.Icc a b, ContDiffAt ℝ 1 F p) :
    HasDerivAt (fun e => ∫ t in a..b, F (e,t))
      (∫ t in a..b, fderiv ℝ F (0,t) (1,0)) 0 := by
  let G : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1,0)
  have hG (p : ℝ × ℝ) (hp : p ∈ Set.Ioo (-ε) ε ×ˢ Set.Icc a b) : ContinuousAt G p :=
    (((hF p hp).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have hK : Set.Icc (-ε/2) (ε/2) ×ˢ Set.Icc a b ⊆ Set.Ioo (-ε) ε ×ˢ Set.Icc a b := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    exact ⟨⟨by linarith [he.1], by linarith [he.2]⟩,ht⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := G) (fun p hp => (hG p (hK hp)).continuousWithinAt)
  have hcont (e : ℝ) (he : e ∈ Set.Ioo (-ε) ε) :
      ContinuousOn (fun t => F (e,t)) (Set.Icc a b) := by
    intro t ht
    exact ((hF (e,t) ⟨he,ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hcontG : ContinuousOn (fun t => G (0,t)) (Set.Icc a b) := by
    intro t ht
    exact ((hG (0,t) ⟨⟨by linarith, hε⟩,ht⟩).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hdiff (e t : ℝ) (he : e ∈ Set.Ioo (-ε) ε) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun x => F (x,t)) (G (e,t)) e := by
    have hi : HasFDerivAt (fun x : ℝ => (x,t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) e := by
      convert! (hasFDerivAt_id e).prodMk (hasFDerivAt_const t e) using 1
    have hc := ((hF (e,t) ⟨he,ht⟩).differentiableAt (by norm_num)).hasFDerivAt.comp e hi
    convert! hc.hasDerivAt using 1
  have hint := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun e t => F (e,t)) (F' := fun e t => G (e,t))
    (bound := fun _ => C)
    (s := Set.Ioo (-ε/2) (ε/2)) (x₀ := 0)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioo_mem_nhds (show -ε < 0 by linarith) hε] with e he
      exact (hcont e he).aestronglyMeasurable (by measurability) |>.mono_set (by
        rw [Set.uIoc_of_le hab]
        exact Set.Ioc_subset_Icc_self))
    ((hcont 0 ⟨by linarith,hε⟩).intervalIntegrable_of_Icc hab)
    (hcontG.aestronglyMeasurable (by measurability) |>.mono_set (by
      rw [Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Icc_self))
    (Filter.Eventually.of_forall (fun t ht e he => hC (e,t)
      ⟨⟨he.1.le,he.2.le⟩, by rw [Set.uIoc_of_le hab] at ht; exact ⟨ht.1.le,ht.2⟩⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht e he => hdiff e t
      ⟨by linarith [he.1],by linarith [he.2]⟩
      (by rw [Set.uIoc_of_le hab] at ht; exact ⟨ht.1.le,ht.2⟩)))
  exact hint.2

section DirectionalLift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : ConfigurationManifold} {f : E → Q.Carrier} {s : Set E}

/-- Applying the tangent map of a C² map to a fixed parameter direction gives a C¹ tangent section. -/
theorem directionalLift_contMDiffOn (hf : ContMDiffOn 𝓘(ℝ,E) Q.model 2 f s)
    (hs : IsOpen s) (v : E) :
    ContMDiffOn 𝓘(ℝ,E) Q.model.tangent 1
      (fun x => (⟨f x, mfderiv 𝓘(ℝ,E) Q.model f x v⟩ : Q.KinematicState)) s := by
  have hsec : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E).tangent 1
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,E) E)) := by
    have hflat : ContMDiff 𝓘(ℝ,E × E) 𝓘(ℝ,E).tangent 1
        (fun p : E × E => (⟨p.1,p.2⟩ : TangentBundle 𝓘(ℝ,E) E)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,E)) (n := 1)) using 1
      exact modelWithCornersSelf_prod
    exact hflat.comp (contMDiff_id.prodMk_space contMDiff_const)
  have ht := hf.contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hs.uniqueMDiffOn
  have hc := ht.comp hsec.contMDiffOn (fun x hx => hx)
  apply hc.congr
  intro x hx
  change (⟨f x, mfderiv 𝓘(ℝ,E) Q.model f x v⟩ : Q.KinematicState) =
    ⟨f x, mfderivWithin 𝓘(ℝ,E) Q.model f s x v⟩
  rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hx)]
end DirectionalLift

namespace Lagrangian.Variation
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Lagrangian.Variation γ a b)

/-- The time-direction derivative of the actual variation. -/
def velocityVector (p : ℝ × ℝ) : Q.Velocity (V.toFun p) :=
  mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p (0,1)

/-- The variation-parameter derivative at fixed physical time. -/
def parameterVector (p : ℝ × ℝ) : Q.Velocity (V.toFun p) :=
  mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p (1,0)

/-- The actual time, configuration and velocity state of the variation. -/
def stateMap (p : ℝ × ℝ) : Q.EvolutionSpace := Q.state p.2 (V.toFun p) (V.velocityVector p)

/-- The derivative of a fixed-parameter curve is the time-direction derivative of the two-parameter variation. -/
theorem slice_velocity {p : ℝ × ℝ} (hp : p ∈ V.neighborhood) :
    mfderiv 𝓘(ℝ,ℝ) Q.model (fun t => V.toFun (p.1,t)) p.2 (1 : ℝ) = V.velocityVector p := by
  have hV := (V.regular p hp).contMDiffAt (V.open_neighborhood.mem_nhds hp)
  have hi : HasFDerivAt (fun t : ℝ => (p.1,t))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 := by
    convert! (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1
  have hVi : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun (p.1,p.2) :=
    hV.mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp_apply p.2 hVi hi.differentiableAt.mdifferentiableAt (1 : ℝ)
  change _ = mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ × ℝ) (fun t => (p.1,t)) p.2 (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,hi.fderiv] at hc
  exact hc

/-- The C² variation has a jointly C¹ position–velocity state map on its original neighborhood. -/
theorem stateMap_contMDiffOn : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Q.evolutionModel 1 V.stateMap V.neighborhood :=
  contDiff_snd.contMDiff.contMDiffOn.prodMk (directionalLift_contMDiffOn V.regular V.open_neighborhood (0,1))

/-- The original variation admissibility condition applies to the jointly defined state map. -/
theorem stateMap_admitted {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b) : V.stateMap p ∈ D.openSet := by
  have h := V.admitted p.1 hp.1 p.2 hp.2
  rw [V.slice_velocity (V.strip_subset hp)] at h
  exact h

/-- The original Lagrangian evaluated on the actual variation states. -/
def integrand (L : Lagrangian D) : ℝ × ℝ → ℝ := L.extend ∘ V.stateMap

/-- The action integrand is jointly C¹ at every point of the permitted parameter strip. -/
theorem integrand_contDiffAt (L : Lagrangian D) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b) :
    ContDiffAt ℝ 1 (V.integrand L) p := by
  have hs := V.strip_subset hp
  exact (((L.extend_contMDiffAt ⟨V.stateMap p,V.stateMap_admitted hp⟩).of_le (by simp)).comp p
    ((V.stateMap_contMDiffOn p hs).contMDiffAt (V.open_neighborhood.mem_nhds hs))).contDiffAt

/-- The integral of the joint integrand is the original action of each allowed variation curve. -/
theorem action_eq_integral (L : Lagrangian D) (hab : a ≤ b)
    {e : ℝ} (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) :
    L.action a b (fun t => V.toFun (e,t)) = ∫ t in a..b, V.integrand L (e,t) := by
  unfold Lagrangian.action
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact congrArg (fun v => L.extend (Q.state t (V.toFun (e,t)) v))
    (V.slice_velocity (p := (e,t)) (V.strip_subset ⟨he,ht⟩))

/-- The actual first variation exists and is the integral of the parameter derivative of the integrand. -/
theorem action_hasDerivAt (L : Lagrangian D) (hab : a ≤ b) :
    HasDerivAt (fun e => L.action a b (fun t => V.toFun (e,t)))
      (∫ t in a..b, fderiv ℝ (V.integrand L) (0,t) (1,0)) 0 := by
  have h := hasDerivAt_intervalIntegral_of_contDiffAt_strip hab V.epsilon_positive
    (fun p hp => V.integrand_contDiffAt L hp)
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos V.epsilon_positive) V.epsilon_positive] with e he
  exact V.action_eq_integral L hab he

/-- The derivative of the original action is given by its checked first-variation formula. -/
theorem action_deriv (L : Lagrangian D) (hab : a ≤ b) :
    deriv (fun e => L.action a b (fun t => V.toFun (e,t))) 0 =
      ∫ t in a..b, fderiv ℝ (V.integrand L) (0,t) (1,0) :=
  (V.action_hasDerivAt L hab).deriv


/-- The coordinate expression of the variation in a configuration chart. -/
def coordinateMap (φ : ConfigurationChart Q) : ℝ × ℝ → Q.ModelSpace := φ.chart ∘ V.toFun

/-- Time, coordinate position and coordinate velocity of the variation. -/
def coordinateStateMap (φ : ConfigurationChart Q) (p : ℝ × ℝ) : Coordinates.State Q.ModelSpace :=
  (p.2, (V.coordinateMap φ p, fderiv ℝ (V.coordinateMap φ) p (0,1)))

/-- The coordinate variation is C² wherever the original neighborhood meets the chart source. -/
theorem coordinateMap_contDiffAt (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) :
    ContDiffAt ℝ 2 (V.coordinateMap φ) p := by
  exact (((φ.smooth _ hφ).contMDiffAt (φ.chart.open_source.mem_nhds hφ)).of_le (by
    exact WithTop.coe_le_coe.mpr le_top) |>.comp p
      ((V.regular p hp).contMDiffAt (V.open_neighborhood.mem_nhds hp))).contDiffAt

/-- The actual derivative of the coordinate variation is the chart derivative of its intrinsic tangent vector. -/
theorem coordinateMap_fderiv (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) (u : ℝ × ℝ) :
    fderiv ℝ (V.coordinateMap φ) p u =
      mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (V.toFun p)
        (mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p u) := by
  have h := mfderiv_comp_apply p
    (((φ.smooth _ hφ).contMDiffAt (φ.chart.open_source.mem_nhds hφ)).mdifferentiableAt (by simp))
    (((V.regular p hp).contMDiffAt (V.open_neighborhood.mem_nhds hp)).mdifferentiableAt (by norm_num)) u
  rw [mfderiv_eq_fderiv] at h
  exact h

/-- The coordinate position–velocity variation is jointly C¹. -/
theorem coordinateStateMap_contDiffAt (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) :
    ContDiffAt ℝ 1 (V.coordinateStateMap φ) p := by
  have hξ := V.coordinateMap_contDiffAt φ hp hφ
  exact contDiffAt_snd.prodMk ((hξ.of_le (by norm_num)).prodMk
    ((hξ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))

/-- The coordinate state map is the induced chart image of the actual variation state. -/
theorem coordinateStateMap_eq (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) :
    V.coordinateStateMap φ p = φ.ambientStateChart (V.stateMap p) := by
  change (p.2, (φ.chart (V.toFun p), fderiv ℝ (V.coordinateMap φ) p (0,1))) =
    (p.2, (φ.chart (V.toFun p), mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (V.toFun p)
      (mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p (0,1))))
  exact Prod.ext rfl (Prod.ext rfl (V.coordinateMap_fderiv φ hp hφ (0,1)))

/-- Symmetry of mixed derivatives identifies velocity variation with the time derivative of position variation. -/
theorem coordinateStateMap_parameter_fderiv (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hφ : V.toFun p ∈ φ.chart.source) :
    fderiv ℝ (V.coordinateStateMap φ) p (1,0) =
      (0, (fderiv ℝ (V.coordinateMap φ) p (1,0),
        fderiv ℝ (fun y => fderiv ℝ (V.coordinateMap φ) y (1,0)) p (0,1))) := by
  have hξ := V.coordinateMap_contDiffAt φ hp hφ
  have hD := ((hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hvel := ((ContinuousLinearMap.apply ℝ Q.ModelSpace (0,1)).hasFDerivAt.comp p hD)
  have hparam := ((ContinuousLinearMap.apply ℝ Q.ModelSpace (1,0)).hasFDerivAt.comp p hD).fderiv
  have hc := ((hasFDerivAt_snd (p := p)).prodMk
    ((hξ.differentiableAt (by norm_num)).hasFDerivAt.prodMk hvel)).fderiv
  change fderiv ℝ (V.coordinateStateMap φ) p = _ at hc
  change fderiv ℝ (fun y => fderiv ℝ (V.coordinateMap φ) y (1,0)) p = _ at hparam
  rw [hc,hparam]
  exact Prod.ext rfl (Prod.ext rfl
    ((hξ.isSymmSndFDerivAt (by norm_num)).eq (1,0) (0,1)))

/-- The chain rule gives the first-variation integrand in each valid configuration chart. -/
theorem integrand_parameter_inChart (L : Lagrangian D) (φ : ConfigurationChart Q)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b)
    (hφ : V.toFun p ∈ φ.chart.source) :
    fderiv ℝ (V.integrand L) p (1,0) =
      fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ p)
        (0, (fderiv ℝ (V.coordinateMap φ) p (1,0),
          fderiv ℝ (fun y => fderiv ℝ (V.coordinateMap φ) y (1,0)) p (0,1))) := by
  have hs := V.strip_subset hp
  let z : D.Point := ⟨V.stateMap p,V.stateMap_admitted hp⟩
  have hz : D.configuration z ∈ φ.chart.source := hφ
  have heq : V.integrand L =ᶠ[𝓝 p] L.inChart φ ∘ V.coordinateStateMap φ := by
    have hstate := ((V.stateMap_contMDiffOn p hs).contMDiffAt
      (V.open_neighborhood.mem_nhds hs)).continuousAt
    have hq := ((V.regular p hs).contMDiffAt (V.open_neighborhood.mem_nhds hs)).continuousAt
    filter_upwards [V.open_neighborhood.mem_nhds hs,
      hstate (D.openSet.isOpen.mem_nhds (V.stateMap_admitted hp)),
      hq (φ.chart.open_source.mem_nhds hφ)] with y hy hDy hφy
    rw [Function.comp_apply, V.coordinateStateMap_eq φ hy hφy]
    exact (L.extend_at ⟨V.stateMap y,hDy⟩).trans
      (L.inChart_at φ ⟨V.stateMap y,hDy⟩ hφy).symm
  have hy : V.coordinateStateMap φ p ∈ (φ.stateChart D).target := by
    rw [V.coordinateStateMap_eq φ hs hφ]
    exact (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)
  have hc := ((L.inChart_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt.comp p
    ((V.coordinateStateMap_contDiffAt φ hs hφ).differentiableAt (by norm_num)).hasFDerivAt
  rw [heq.fderiv_eq,hc.fderiv]
  change _ = _
  exact congrArg (fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ p))
    (V.coordinateStateMap_parameter_fderiv φ hs hφ)

/-- The derivative of a fixed-time parameter curve is the actual variation vector. -/
theorem slice_parameter {p : ℝ × ℝ} (hp : p ∈ V.neighborhood) :
    mfderiv 𝓘(ℝ,ℝ) Q.model (fun e => V.toFun (e,p.2)) p.1 (1 : ℝ) = V.parameterVector p := by
  have hV := (V.regular p hp).contMDiffAt (V.open_neighborhood.mem_nhds hp)
  have hi : HasFDerivAt (fun e : ℝ => (e,p.2))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) p.1 := by
    convert! (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1) using 1
  have hVi : MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun (p.1,p.2) :=
    hV.mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp_apply p.1 hVi hi.differentiableAt.mdifferentiableAt (1 : ℝ)
  change _ = mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model V.toFun p
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ × ℝ) (fun e => (e,p.2)) p.1 (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,hi.fderiv] at hc
  exact hc

/-- Fixed endpoints make the intrinsic variation vector vanish there for every allowed parameter. -/
theorem parameterVector_endpoint (hab : a ≤ b) {e t : ℝ}
    (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) (ht : t = a ∨ t = b) :
    V.parameterVector (e,t) = 0 := by
  have ht' : t ∈ Set.Icc a b := by rcases ht with rfl | rfl <;> exact ⟨by simp_all,by simp_all⟩
  have hfun : (fun x => V.toFun (x,t)) =ᶠ[𝓝 e] (fun _ => I.extend γ.history t) := by
    filter_upwards [isOpen_Ioo.mem_nhds he] with x hx
    rcases ht with rfl | rfl
    · exact (V.endpoints x hx).1
    · exact (V.endpoints x hx).2
  have hd := congrArg (fun A : ℝ →L[ℝ] Q.ModelSpace => A 1)
    (hfun.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := Q.model))
  rw [mfderiv_const] at hd
  exact (V.slice_parameter (p := (e,t)) (V.strip_subset ⟨he,ht'⟩)).symm.trans hd

/-- The coordinate position variation vanishes at each fixed endpoint. -/
theorem coordinate_parameter_endpoint (φ : ConfigurationChart Q) (hab : a ≤ b) {e t : ℝ}
    (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) (ht : t = a ∨ t = b)
    (hφ : V.toFun (e,t) ∈ φ.chart.source) :
    fderiv ℝ (V.coordinateMap φ) (e,t) (1,0) = 0 := by
  have ht' : t ∈ Set.Icc a b := by rcases ht with rfl | rfl <;> exact ⟨by simp_all,by simp_all⟩
  rw [V.coordinateMap_fderiv φ (V.strip_subset ⟨he,ht'⟩) hφ]
  change mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (V.toFun (e,t)) (V.parameterVector (e,t)) = 0
  rw [V.parameterVector_endpoint hab he ht, map_zero]

/-- On a segment contained in a chart, the original first variation has its coordinate differential formula. -/
theorem action_deriv_inChart (L : Lagrangian D) (φ : ConfigurationChart Q) (hab : a ≤ b)
    (hφ : ∀ t ∈ Set.Icc a b, V.toFun (0,t) ∈ φ.chart.source) :
    deriv (fun e => L.action a b (fun t => V.toFun (e,t))) 0 =
      ∫ t in a..b, fderiv ℝ (L.inChart φ) (V.coordinateStateMap φ (0,t))
        (0, (fderiv ℝ (V.coordinateMap φ) (0,t) (1,0),
          fderiv ℝ (fun y => fderiv ℝ (V.coordinateMap φ) y (1,0)) (0,t) (0,1))) := by
  rw [V.action_deriv L hab]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact V.integrand_parameter_inChart L φ
    ⟨⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩,ht⟩ (hφ t ht)

end Lagrangian.Variation
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The original stationarity predicate is equivalent to vanishing of every proved integral first variation. -/
theorem isStationary_iff_integral_firstVariation {I : TimeInterval} (γ : AdmissibleHistory D I) :
    L.IsStationary γ ↔
      ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I.openSet →
        ∀ V : Variation γ a b, ∫ t in a..b, fderiv ℝ (V.integrand L) (0,t) (1,0) = 0 := by
  unfold IsStationary
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  apply forall_congr'
  intro _
  apply forall_congr'
  intro V
  rw [V.action_deriv L hab.le]
end Lagrangian
end AOCM
