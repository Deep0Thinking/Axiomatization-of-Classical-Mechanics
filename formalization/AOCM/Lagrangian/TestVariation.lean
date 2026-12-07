/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.FirstVariation

/-!
# Admitted local test variations

Compactness and the open evolution domain supply a uniform parameter range for
C² coordinate perturbations with fixed endpoints. The original variation
definition is unchanged. The prescribed position variation and its derivative
are realized by actual admitted histories, giving the integral identity needed
for the stationary-action-to-Euler–Lagrange implication.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM

/-- An open neighborhood of a compact zero-parameter segment contains a uniform positive parameter strip. -/
theorem exists_parameter_strip_of_isOpen {U : Set (ℝ × ℝ)} {a b : ℝ}
    (hU : IsOpen U) (hK : {0} ×ˢ Set.Icc a b ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ Set.Ioo (-ε) ε ×ˢ Set.Icc a b ⊆ U := by
  obtain ⟨u,v,hu,_,h0,hv,huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU hK
  have hu0 : u ∈ 𝓝 (0 : ℝ) := hu.mem_nhds (h0 (by simp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hu0
  refine ⟨ε,hε,?_⟩
  rintro ⟨e,t⟩ ⟨he,ht⟩
  apply huv
  refine ⟨hball ?_,hv ht⟩
  simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using he

namespace Lagrangian.Variation
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}

/-- A C² family with admitted initial states and fixed endpoints restricts to a variation in the original sense. -/
theorem exists_of_family {f : ℝ × ℝ → Q.Carrier} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hK : {0} ×ˢ Set.Icc a b ⊆ U)
    (hf : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Q.model 2 f U)
    (hinit : ∀ t ∈ Set.Icc a b, f (0,t) = I.extend γ.history t)
    (hend : ∀ e : ℝ, f (e,a) = I.extend γ.history a ∧ f (e,b) = I.extend γ.history b)
    (hD : ∀ t ∈ Set.Icc a b,
      Q.state t (f (0,t)) (mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model f (0,t) (0,1)) ∈ D.openSet) :
    ∃ V : Variation γ a b, V.toFun = f := by
  let F : ℝ × ℝ → Q.EvolutionSpace := fun p =>
    Q.state p.2 (f p) (mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model f p (0,1))
  have hF : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Q.evolutionModel 1 F U :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk (directionalLift_contMDiffOn hf hU (0,1))
  let W := U ∩ F ⁻¹' (D.openSet : Set Q.EvolutionSpace)
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hU D.openSet.isOpen
  have hKW : {0} ×ˢ Set.Icc a b ⊆ W := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    have he0 : e = 0 := he
    subst e
    exact ⟨hK ⟨by simp,ht⟩,hD t ht⟩
  obtain ⟨ε,hε,hstrip⟩ := exists_parameter_strip_of_isOpen hW hKW
  refine ⟨{
    epsilon := ε
    epsilon_positive := hε
    toFun := f
    neighborhood := U
    open_neighborhood := hU
    strip_subset := fun p hp => (hstrip hp).1
    regular := hf
    initial := hinit
    endpoints := fun e _ => hend e
    admitted := ?_
  }, rfl⟩
  intro e he t ht
  have hp := hstrip (show (e,t) ∈ Set.Ioo (-ε) ε ×ˢ Set.Icc a b from ⟨he,ht⟩)
  have hfat := (hf (e,t) hp.1).contMDiffAt (hU.mem_nhds hp.1)
  have hi : HasFDerivAt (fun s : ℝ => (e,s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
    convert! (hasFDerivAt_const e t).prodMk (hasFDerivAt_id t) using 1
  have hd := mfderiv_comp_apply t (hfat.mdifferentiableAt (by norm_num))
    hi.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv,hi.fderiv] at hd
  change mfderiv 𝓘(ℝ,ℝ) Q.model (fun s => f (e,s)) t (1 : ℝ) =
    mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model f (e,t) (0,1) at hd
  rw [hd]
  exact hp.2

/-- A coordinate perturbation pulled back through the configuration chart; only its valid local neighborhood is used. -/
def coordinatePerturbation (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    (η : ℝ → Q.ModelSpace) (p : ℝ × ℝ) : Q.Carrier :=
  φ.chart.symm (φ.chart (I.extend γ.history p.2) + p.1 • η p.2)

/-- Every C² coordinate perturbation vanishing at the endpoints gives an admitted variation on a chart segment. -/
theorem exists_coordinatePerturbation (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    (hab : a ≤ b) (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : ∀ t ∈ Set.Icc a b, I.extend γ.history t ∈ φ.chart.source)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) (ha : η a = 0) (hb : η b = 0) :
    ∃ V : Variation γ a b, V.toFun = coordinatePerturbation φ γ η := by
  let c := I.extend γ.history
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) Q.model 2 c I.openSet := by
    intro t ht
    exact ((I.contMDiffAt_extend_iff γ.history ⟨t,ht⟩).mpr
      (γ.history.contMDiff ⟨t,ht⟩)).contMDiffWithinAt
  let T := (I.openSet : Set ℝ) ∩ c ⁻¹' φ.chart.source
  have hT : IsOpen T := hc.continuousOn.isOpen_inter_preimage I.openSet.isOpen φ.chart.open_source
  have hKT : Set.Icc a b ⊆ T := fun t ht => ⟨hI ht,hφ t ht⟩
  have hx : ContDiffOn ℝ 2 (φ.chart ∘ c) T := by
    apply ContMDiffOn.contDiffOn
    exact (φ.smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp
      (hc.mono Set.inter_subset_left) (fun t ht => ht.2)
  let ξ : ℝ × ℝ → Q.ModelSpace := fun p => φ.chart (c p.2) + p.1 • η p.2
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' T
  have hS : IsOpen S := hT.preimage continuous_snd
  have hξ : ContDiffOn ℝ 2 ξ S :=
    (hx.comp contDiff_snd.contDiffOn (fun _ ht => ht)).add
      (contDiff_fst.smul (hη.comp contDiff_snd)).contDiffOn
  let U := S ∩ ξ ⁻¹' φ.chart.target
  have hU : IsOpen U := hξ.continuousOn.isOpen_inter_preimage hS φ.chart.open_target
  have hK : {0} ×ˢ Set.Icc a b ⊆ U := by
    rintro ⟨e,t⟩ ⟨he,ht⟩
    have he0 : e = 0 := he
    subst e
    refine ⟨hKT ht, ?_⟩
    simpa [ξ] using φ.chart.map_source (hφ t ht)
  have hf : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Q.model 2 (coordinatePerturbation φ γ η) U := by
    exact (φ.smooth_symm.of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp
      (hξ.mono Set.inter_subset_left).contMDiffOn (fun p hp => hp.2)
  have heq (t : ℝ) (ht : t ∈ T) : coordinatePerturbation φ γ η (0,t) = c t := by
    simpa [coordinatePerturbation] using φ.chart.left_inv ht.2
  apply exists_of_family hU hK hf
  · exact fun t ht => heq t (hKT ht)
  · intro e
    constructor
    · simpa [coordinatePerturbation, ha] using φ.chart.left_inv (hφ a ⟨le_rfl,hab⟩)
    · simpa [coordinatePerturbation, hb] using φ.chart.left_inv (hφ b ⟨hab,le_rfl⟩)
  · intro t ht
    have h0 : (0,t) ∈ U := hK ⟨by simp,ht⟩
    have hfat := (hf (0,t) h0).contMDiffAt (hU.mem_nhds h0)
    have hi : HasFDerivAt (fun s : ℝ => (0,s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
      convert! (hasFDerivAt_const (0:ℝ) t).prodMk (hasFDerivAt_id t) using 1
    have hd := mfderiv_comp_apply t (hfat.mdifferentiableAt (by norm_num))
      hi.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv,hi.fderiv] at hd
    change mfderiv 𝓘(ℝ,ℝ) Q.model (fun s => coordinatePerturbation φ γ η (0,s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model (coordinatePerturbation φ γ η) (0,t) (0,1) at hd
    have hevent : (fun s => coordinatePerturbation φ γ η (0,s)) =ᶠ[𝓝 t] c :=
      Filter.Eventually.mono (hT.mem_nhds (hKT ht)) (fun s hs => heq s hs)
    have hder := congrArg (fun A => A (1 : ℝ))
      (hevent.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := Q.model))
    have hvel := congrArg (fun A => A (1 : ℝ)) (I.mfderiv_extend γ.history
      ⟨t,hI ht⟩ ((γ.history.contMDiff ⟨t,hI ht⟩).of_le (by norm_num)))
    have hv : mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model (coordinatePerturbation φ γ η)
        (0,t) (0,1) = γ.history.velocity ⟨t,hI ht⟩ := hd.symm.trans (hder.trans hvel)
    have hq : coordinatePerturbation φ γ η (0,t) = γ.history ⟨t,hI ht⟩ :=
      (heq t (hKT ht)).trans (I.extend_apply γ.history ⟨t,hI ht⟩)
    have hs : Q.state t (coordinatePerturbation φ γ η (0,t))
        (mfderiv 𝓘(ℝ,ℝ × ℝ) Q.model (coordinatePerturbation φ γ η) (0,t) (0,1)) =
        γ.history.stateHistory ⟨t,hI ht⟩ := by
      refine Prod.ext rfl ?_
      apply Bundle.TotalSpace.ext hq
      exact heq_of_eq hv
    exact hs.symm ▸ γ.admissible ⟨t,hI ht⟩

/-- Near the initial curve, the coordinate expression of the pulled-back family is the prescribed affine perturbation. -/
theorem coordinatePerturbation_eventually_inChart
    (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    (φ.chart ∘ coordinatePerturbation φ γ η) =ᶠ[𝓝 (0,t)]
      (fun p : ℝ × ℝ => φ.chart (I.extend γ.history p.2) + p.1 • η p.2) := by
  have hc := (I.contMDiffAt_extend_iff γ.history ⟨t,ht⟩).mpr (γ.history.contMDiff ⟨t,ht⟩)
  have hx : ContDiffAt ℝ 2 (φ.chart ∘ I.extend γ.history) t :=
    (((φ.smooth _ hφ).contMDiffAt (φ.chart.open_source.mem_nhds hφ)).of_le (by
      exact WithTop.coe_le_coe.mpr le_top) |>.comp t hc).contDiffAt
  have hξ := (hx.comp ((0:ℝ),t) contDiffAt_snd).add
    (contDiffAt_fst.smul (hη.contDiffAt.comp ((0:ℝ),t) contDiffAt_snd))
  have htarget : φ.chart (I.extend γ.history t) + (0 : ℝ) • η t ∈ φ.chart.target := by
    simpa using φ.chart.map_source hφ
  filter_upwards [hξ.continuousAt (φ.chart.open_target.mem_nhds htarget)] with p hp
  exact φ.chart.right_inv hp

/-- The coordinate parameter derivative agrees locally with the prescribed variation vector. -/
theorem coordinatePerturbation_parameter_eventually
    (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    (fun p => fderiv ℝ (φ.chart ∘ coordinatePerturbation φ γ η) p (1,0)) =ᶠ[𝓝 (0,t)]
      (fun p : ℝ × ℝ => η p.2) := by
  have hc := (I.contMDiffAt_extend_iff γ.history ⟨t,ht⟩).mpr (γ.history.contMDiff ⟨t,ht⟩)
  have hx : ContDiffAt ℝ 2 (φ.chart ∘ I.extend γ.history) t :=
    (((φ.smooth _ hφ).contMDiffAt (φ.chart.open_source.mem_nhds hφ)).of_le (by
      exact WithTop.coe_le_coe.mpr le_top) |>.comp t hc).contDiffAt
  have hder := (coordinatePerturbation_eventually_inChart φ γ hη ht hφ).fderiv (𝕜 := ℝ)
  have hxnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t),
      ContDiffAt ℝ 2 (φ.chart ∘ I.extend γ.history) p.2 :=
    (continuous_snd.tendsto ((0:ℝ),t)).eventually (hx.eventually (by norm_num))
  filter_upwards [hder,hxnear] with p hp hxp
  rw [hp]
  have hd := ((hxp.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (hasFDerivAt_snd (p := p))).add
      ((hasFDerivAt_fst (p := p)).smul
        (((hη.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).comp p
          (hasFDerivAt_snd (p := p))))
  convert! congrArg (fun A => A (1,0)) hd.fderiv using 1
  simp

/-- At zero parameter, the coordinate variation vector is exactly the prescribed vector. -/
theorem coordinatePerturbation_parameter
    (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    fderiv ℝ (φ.chart ∘ coordinatePerturbation φ γ η) (0,t) (1,0) = η t :=
  (coordinatePerturbation_parameter_eventually φ γ hη ht hφ).eq_of_nhds

/-- The time derivative of the coordinate variation vector is the derivative of the prescribed perturbation. -/
theorem coordinatePerturbation_parameter_time_fderiv
    (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) {t : ℝ} (ht : t ∈ I.openSet)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    fderiv ℝ (fun p => fderiv ℝ (φ.chart ∘ coordinatePerturbation φ γ η) p (1,0))
      (0,t) (0,1) = deriv η t := by
  rw [(coordinatePerturbation_parameter_eventually φ γ hη ht hφ).fderiv_eq]
  have hd := (hη.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp ((0:ℝ),t)
    (hasFDerivAt_snd (p := ((0:ℝ),t)))
  convert! congrArg (fun A => A (0,1)) hd.fderiv using 1

/-- The constructed variation has the original initial state, including velocity, at every valid segment point. -/
theorem initial_stateMap_of_coordinatePerturbation
    (V : Variation γ a b) (φ : ConfigurationChart Q) {η : ℝ → Q.ModelSpace}
    (hV : V.toFun = coordinatePerturbation φ γ η) {t : ℝ}
    (ht : t ∈ I.openSet) (hp : (0,t) ∈ V.neighborhood)
    (hφ : I.extend γ.history t ∈ φ.chart.source) :
    V.stateMap (0,t) = γ.history.stateHistory ⟨t,ht⟩ := by
  have hc := (I.contMDiffAt_extend_iff γ.history ⟨t,ht⟩).mpr (γ.history.contMDiff ⟨t,ht⟩)
  have heq : (fun s => V.toFun (0,s)) =ᶠ[𝓝 t] I.extend γ.history := by
    filter_upwards [hc.continuousAt (φ.chart.open_source.mem_nhds hφ)] with s hs
    simpa [hV,coordinatePerturbation] using φ.chart.left_inv hs
  have hd := congrArg (fun A => A (1 : ℝ))
    (heq.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := Q.model))
  have hv := congrArg (fun A => A (1 : ℝ)) (I.mfderiv_extend γ.history ⟨t,ht⟩
    ((γ.history.contMDiff ⟨t,ht⟩).of_le (by norm_num)))
  refine Prod.ext rfl ?_
  apply Bundle.TotalSpace.ext (heq.eq_of_nhds.trans (I.extend_apply γ.history ⟨t,ht⟩))
  exact heq_of_eq ((V.slice_velocity hp).symm.trans (hd.trans hv))

/-- An admitted variation realizes the prescribed coordinate variation and its time derivative on the entire closed segment. -/
theorem exists_prescribed_coordinate_variation
    (φ : ConfigurationChart Q) (γ : AdmissibleHistory D I)
    (hab : a ≤ b) (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : ∀ t ∈ Set.Icc a b, I.extend γ.history t ∈ φ.chart.source)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) (ha : η a = 0) (hb : η b = 0) :
    ∃ V : Variation γ a b, ∀ t (ht : t ∈ Set.Icc a b),
      V.coordinateStateMap φ (0,t) = φ.stateChart D (γ.stateHistory ⟨t,hI ht⟩) ∧
      fderiv ℝ (V.coordinateMap φ) (0,t) (1,0) = η t ∧
      fderiv ℝ (fun p => fderiv ℝ (V.coordinateMap φ) p (1,0)) (0,t) (0,1) = deriv η t := by
  obtain ⟨V,hV⟩ := exists_coordinatePerturbation φ γ hab hI hφ hη ha hb
  refine ⟨V,fun t ht => ?_⟩
  have he : (0 : ℝ) ∈ Set.Ioo (-V.epsilon) V.epsilon :=
    ⟨neg_neg_of_pos V.epsilon_positive,V.epsilon_positive⟩
  have hp : (0,t) ∈ V.neighborhood := V.strip_subset ⟨he,ht⟩
  have hφV : V.toFun (0,t) ∈ φ.chart.source := by
    rw [V.initial t ht]
    exact hφ t ht
  refine ⟨?_,?_,?_⟩
  · rw [V.coordinateStateMap_eq φ hp hφV, V.initial_stateMap_of_coordinatePerturbation φ hV
      (hI ht) hp (hφ t ht)]
    rfl
  · change fderiv ℝ (φ.chart ∘ V.toFun) (0,t) (1,0) = η t
    rw [hV]
    exact coordinatePerturbation_parameter φ γ hη (hI ht) (hφ t ht)
  · change fderiv ℝ (fun p => fderiv ℝ (φ.chart ∘ V.toFun) p (1,0)) (0,t) (0,1) = deriv η t
    rw [hV]
    exact coordinatePerturbation_parameter_time_fderiv φ γ hη (hI ht) (hφ t ht)

end Lagrangian.Variation
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}

/-- Stationarity forces the coordinate first-variation integral to vanish for every C² endpoint-zero test perturbation. -/
theorem integral_coordinate_variation_eq_zero (L : Lagrangian D)
    (hγ : L.IsStationary γ) (φ : ConfigurationChart Q)
    (hab : a < b) (hI : Set.Icc a b ⊆ I.openSet)
    (hφ : ∀ t ∈ Set.Icc a b, I.extend γ.history t ∈ φ.chart.source)
    {η : ℝ → Q.ModelSpace} (hη : ContDiff ℝ 2 η) (ha : η a = 0) (hb : η b = 0) :
    (∫ t in a..b, fderiv ℝ (L.inChart φ) (φ.stateChart D (I.extend γ.stateHistory t))
      (0,(η t,deriv η t))) = 0 := by
  obtain ⟨V,hV⟩ := Variation.exists_prescribed_coordinate_variation φ γ hab.le hI hφ hη ha hb
  have hvφ : ∀ t ∈ Set.Icc a b, V.toFun (0,t) ∈ φ.chart.source := by
    intro t ht
    rw [V.initial t ht]
    exact hφ t ht
  have hzero := hγ a b hab hI V
  rw [V.action_deriv_inChart L φ hab.le hvφ] at hzero
  convert! hzero using 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab.le] at ht
  obtain ⟨hs,hp,hpt⟩ := hV t ht
  dsimp only
  rw [hs,hp,hpt]
  rw [show I.extend γ.stateHistory t = γ.stateHistory ⟨t,hI ht⟩ from
    I.extend_apply γ.stateHistory ⟨t,hI ht⟩]
end Lagrangian
end AOCM
