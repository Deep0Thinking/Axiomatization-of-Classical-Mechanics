/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2023 Winston Yin. All rights reserved.
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Winston Yin, Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.UniformLocalEvolution

@[expose] public section

/-
The Picard data and chart-transfer proofs adapt mathlib's ODE and integral-curve
arguments (Copyright 2021 Yury Kudryashov and 2023 Winston Yin), licensed under Apache 2.0. The proofs
below replace their C¹ sufficient input with the local Lipschitz bound itself.
-/

/-!
# A local Lipschitz sufficient condition

The bound is on the autonomous field in extended time–state charts. It is a
sufficient criterion, stronger than continuity in time with locally uniform
state-only Lipschitz bounds. The deterministic evolution model requires neither bound.
-/

noncomputable section
open scoped Manifold ContDiff Topology NNReal
open Function Set Metric Manifold
namespace AOCM

variable {E : Type*} [NormedAddCommGroup E]

/-- Local Lipschitz bounds provide the quantitative Picard data on a small ball. -/
theorem exists_picard_data_of_localLipschitz [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} (hf : ∃ K, ∃ s ∈ 𝓝 x₀, LipschitzOnWith K f s) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a r L K : ℝ≥0) (_ : 0 < r), ∀ (t₀ : ℝ), IsPicardLindelof (fun _ ↦ f)
      (tmin := t₀ - ε) (tmax := t₀ + ε) ⟨t₀, (by simp [le_of_lt hε])⟩ x₀ a r L K := by
  -- Obtain ball of radius `a` within the domain in which f is `K`-lipschitz
  obtain ⟨K, s, hs, hl⟩ := hf
  obtain ⟨a, ha : 0 < a, has⟩ := Metric.mem_nhds_iff.mp hs
  set L := K * a + ‖f x₀‖ + 1 with hL
  have hL0 : 0 < L := by positivity
  have hb (x : E) (hx : x ∈ closedBall x₀ (a / 2)) : ‖f x‖ ≤ L := by
    rw [hL]
    calc
      ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ K * ‖x - x₀‖ + ‖f x₀‖ := by
        gcongr
        apply hl.norm_sub_le _ (mem_of_mem_nhds hs)
        apply subset_trans _ has hx
        exact closedBall_subset_ball <| half_lt_self ha -- this is where we need `a / 2`
      _ ≤ K * a + ‖f x₀‖ := by
        gcongr
        rw [← mem_closedBall_iff_norm]
        exact closedBall_subset_closedBall (half_le_self (le_of_lt ha)) hx
      _ ≤ L := le_add_of_nonneg_right zero_le_one
  let ε := a / L / 2 / 2
  have hε0 : 0 < ε := by positivity
  refine ⟨ε, hε0,
    .mk (a / 2) (half_pos ha).le, (.mk (a / 2) (half_pos ha).le) / 2,
    .mk L hL0.le, K, half_pos <| half_pos ha, fun t₀ ↦ ?_⟩
  apply IsPicardLindelof.of_time_independent hb <|
    hl.mono <| subset_trans (closedBall_subset_ball (half_lt_self ha)) has
  simp [ε, field]
  norm_num


variable [NormedSpace ℝ E] [CompleteSpace E]

/-- A local Lipschitz coordinate field has uniform nearby solutions remaining
in a prescribed open neighborhood. -/
theorem exists_uniform_coordinate_curves_of_localLipschitz {f : E → E} {x₀ : E}
    (hf : ∃ K, ∃ s ∈ 𝓝 x₀, LipschitzOnWith K f s) {U : Set E} (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ ball x₀ r,
      ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt α (f (α t)) t ∧ α t ∈ U := by
  obtain ⟨ε₀, hε₀, a, r₀, L, K, hr₀, hpl⟩ := exists_picard_data_of_localLipschitz hf
  obtain ⟨α, hα, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hc₀ : ContinuousAt α (x₀, 0) :=
    (hc _ ⟨mem_closedBall_self (by positivity), by simp [le_of_lt hε₀]⟩).continuousAt
      (prod_mem_nhds (closedBall_mem_nhds x₀ (by exact_mod_cast hr₀))
        (Icc_mem_nhds (by linarith) (by linarith)))
  have hα₀ : α (x₀, 0) = x₀ := (hα x₀ (mem_closedBall_self (by positivity))).1
  have hnear : α ⁻¹' U ∈ nhds (x₀, (0 : ℝ)) :=
    hc₀.preimage_mem_nhds (hU.mem_nhds (hα₀.symm ▸ hx))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min (r₀ : ℝ) (ρ / 2), lt_min (by exact_mod_cast hr₀) (half_pos hρ),
    min ε₀ (ρ / 2), lt_min hε₀ (half_pos hρ), ?_⟩
  intro x hxball
  have hxr : x ∈ closedBall x₀ r₀ :=
    mem_closedBall.mpr (le_trans (mem_ball.mp hxball).le (min_le_left _ _))
  refine ⟨fun t => α (x, t), (hα x hxr).1, ?_⟩
  intro t ht
  have ht₀ : t ∈ Ioo (0 - ε₀) (0 + ε₀) := by
    have hm := min_le_left ε₀ (ρ / 2)
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨((hα x hxr).2 t (Ioo_subset_Icc_self ht₀)).hasDerivAt
    (Icc_mem_nhds ht₀.1 ht₀.2), ?_⟩
  apply hρU
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · exact lt_of_lt_of_le (mem_ball.mp hxball)
      ((min_le_right _ _).trans (half_le_self hρ.le))
  · rw [Real.dist_eq, sub_zero, abs_lt]
    have hm := min_le_right ε₀ (ρ / 2)
    constructor <;> linarith [ht.1, ht.2]


variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [IsManifold J 1 M] [BoundarylessManifold J M]

set_option backward.isDefEq.respectTransparency false in
/-- A local chart Lipschitz bound supplies uniform local manifold solutions. -/
theorem exists_uniform_manifold_curves_of_localLipschitz {V : (x : M) → TangentSpace J x} (x₀ : M)
    (hV : ∃ K, ∃ U ∈ 𝓝 (extChartAt J x₀ x₀), LipschitzOnWith K
      (fun x => tangentCoordChange J ((extChartAt J x₀).symm x) x₀
        ((extChartAt J x₀).symm x) (V ((extChartAt J x₀).symm x))) U) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ),
      ∀ x ∈ U, ∃ η : ℝ → M, η 0 = x ∧ IsMIntegralCurveOn η V (Ioo (-ε) ε) := by
  have hx₀ : J.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  obtain ⟨r, hr, ε, hε, hflow⟩ := exists_uniform_coordinate_curves_of_localLipschitz hV
    isOpen_interior ((J.isInteriorPoint_iff).mp hx₀)
  let U := (extChartAt J x₀).source ∩
    (extChartAt J x₀) ⁻¹' ball (extChartAt J x₀ x₀) r
  refine ⟨U, (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩, ε, hε, ?_⟩
  intro x hx
  obtain ⟨α, hα₀, hα⟩ := hflow (extChartAt J x₀ x) hx.2
  refine ⟨(extChartAt J x₀).symm ∘ α, ?_, ?_⟩
  · change (extChartAt J x₀).symm (α 0) = x
    rw [hα₀, (extChartAt J x₀).left_inv hx.1]
  · intro t ht
    let xₜ : M := (extChartAt J x₀).symm (α t)
    have hd : HasDerivAt α
        (fderivWithin ℝ (extChartAt J x₀ ∘ (extChartAt J xₜ).symm)
          (range J) (extChartAt J xₜ xₜ) (V xₜ)) t := (hα t ht).1
    rw [← tangentCoordChange_def] at hd
    have htarget := (hα t ht).2
    have htarget' := interior_subset htarget
    have hsrc : xₜ ∈ (extChartAt J x₀).source :=
      (extChartAt J x₀).map_target htarget'
    have hself := mem_extChartAt_source (I := J) xₜ
    apply HasMFDerivAt.hasMFDerivWithinAt
    refine ⟨(continuousAt_extChartAt_symm'' htarget').comp hd.continuousAt, ?_⟩
    apply HasDerivWithinAt.hasFDerivWithinAt
    simp only [mfld_simps, hasDerivWithinAt_univ]
    change HasDerivAt ((extChartAt J xₜ ∘ (extChartAt J x₀).symm) ∘ α) (V xₜ) t
    rw [← tangentCoordChange_self (I := J) (x := xₜ) (z := xₜ) (v := V xₜ) hself,
      ← tangentCoordChange_comp (x := x₀) ⟨⟨hself, hsrc⟩, hself⟩]
    apply HasFDerivAt.comp_hasDerivAt _ _ hd
    apply HasFDerivWithinAt.hasFDerivAt (s := range J) _ <|
      mem_nhds_iff.mpr ⟨interior (extChartAt J x₀).target,
        subset_trans interior_subset (extChartAt_target_subset_range ..),
        isOpen_interior, htarget⟩
    rw [← (extChartAt J x₀).right_inv htarget']
    exact hasFDerivWithinAt_tangentCoordChange ⟨hsrc, hself⟩


section Uniqueness
variable {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
  {γ γ' : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}

omit [CompleteSpace E] in
/-- A Lipschitz bound in the initial chart gives uniqueness of integral-curve germs. -/
theorem isMIntegralCurveAt_eventuallyEq_of_localLipschitz
    (hv : ∃ K, ∃ s ∈ 𝓝 (extChartAt I (γ t₀) (γ t₀)), LipschitzOnWith K
      (fun x => tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀)
        ((extChartAt I (γ t₀)).symm x) (v ((extChartAt I (γ t₀)).symm x))) s)
    (hγ : IsMIntegralCurveAt γ v t₀) (hγ' : IsMIntegralCurveAt γ' v t₀) (h : γ t₀ = γ' t₀) :
    γ =ᶠ[𝓝 t₀] γ' := by
  -- first define `v'` as the vector field expressed in the local chart around `γ t₀`
  -- this is basically what the function looks like when `hv` is unfolded
  set v' : E → E := fun x ↦
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀) ((extChartAt I (γ t₀)).symm x)
      (v ((extChartAt I (γ t₀)).symm x)) with hv'
  -- extract a set `s` on which `v'` is Lipschitz
  obtain ⟨K, s, hs, hlip⟩ : ∃ K, ∃ s ∈ 𝓝 _, LipschitzOnWith K v' s := hv
  have hlip (t : ℝ) : LipschitzOnWith K ((fun _ ↦ v') t) ((fun _ ↦ s) t) := hlip
  -- internal lemmas to reduce code duplication
  have hsrc {g} (hg : IsMIntegralCurveAt g v t₀) :
    ∀ᶠ t in 𝓝 t₀, g ⁻¹' (extChartAt I (g t₀)).source ∈ 𝓝 t := eventually_mem_nhds_iff.mpr <|
      continuousAt_def.mp hg.continuousAt _ <| extChartAt_source_mem_nhds (g t₀)
  have hmem {g : ℝ → M} {t} (ht : g ⁻¹' (extChartAt I (g t₀)).source ∈ 𝓝 t) :
    g t ∈ (extChartAt I (g t₀)).source := mem_preimage.mp <| mem_of_mem_nhds ht
  have hdrv {g} (hg : IsMIntegralCurveAt g v t₀) (h' : γ t₀ = g t₀) : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt ((extChartAt I (g t₀)) ∘ g) ((fun _ ↦ v') t (((extChartAt I (g t₀)) ∘ g) t)) t ∧
      ((extChartAt I (g t₀)) ∘ g) t ∈ (fun _ ↦ s) t := by
    apply Filter.Eventually.and
    · apply (hsrc hg |>.and hg.eventually_hasDerivAt).mono
      rintro t ⟨ht1, ht2⟩
      rw [hv', h']
      apply ht2.congr_deriv
      congr <;>
      rw [Function.comp_apply, PartialEquiv.left_inv _ (hmem ht1)]
    · apply ((continuousAt_extChartAt (g t₀)).comp hg.continuousAt).preimage_mem_nhds
      rw [Function.comp_apply, ← h']
      exact hs
  have heq {g} (hg : IsMIntegralCurveAt g v t₀) :
    g =ᶠ[𝓝 t₀] (extChartAt I (g t₀)).symm ∘ ↑(extChartAt I (g t₀)) ∘ g := by
    apply (hsrc hg).mono
    intro t ht
    rw [Function.comp_apply, Function.comp_apply, PartialEquiv.left_inv _ (hmem ht)]
  -- main proof
  suffices (extChartAt I (γ t₀)) ∘ γ =ᶠ[𝓝 t₀] (extChartAt I (γ' t₀)) ∘ γ' from
    (heq hγ).trans <| (this.fun_comp (extChartAt I (γ t₀)).symm).trans (h ▸ (heq hγ').symm)
  exact ODE_solution_unique_of_eventually (.of_forall hlip)
    (hdrv hγ rfl) (hdrv hγ' h) (by rw [Function.comp_apply, Function.comp_apply, h])

end Uniqueness

namespace EvolutionField
variable {S : StateManifold} {D : StateDomain S}

/-- A local Lipschitz bound for the vector field in each centered extended-state
chart. This is a sufficient regularity condition, not a determinism axiom. -/
class IsLocallyLipschitz (Γ : EvolutionField D) : Prop where
  local_bound : ∀ z₀ : D.Point, ∃ K, ∃ U ∈ 𝓝 (extChartAt S.extendedModel z₀ z₀),
    LipschitzOnWith K
      (fun x => tangentCoordChange S.extendedModel
        ((extChartAt S.extendedModel z₀).symm x) z₀
        ((extChartAt S.extendedModel z₀).symm x)
        (Γ.toFun ((extChartAt S.extendedModel z₀).symm x))) U

/-- Local chart Lipschitz bounds imply ambient field continuity. -/
instance isContinuous_of_isLocallyLipschitz (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.IsContinuous where
  continuous := continuous_iff_continuousAt.mpr fun z => by
    apply (FiberBundle.continuousAt_totalSpace _ _).mpr
    refine ⟨continuousAt_id, ?_⟩
    change ContinuousAt
      (fun y => tangentCoordChange S.extendedModel y z y (Γ.toFun y)) z
    obtain ⟨K, U, hU, hLip⟩ := IsLocallyLipschitz.local_bound (Γ := Γ) z
    have hc := hLip.continuousOn.continuousAt hU
    have hh := hc.comp (continuousAt_extChartAt z)
    apply hh.congr
    filter_upwards [extChartAt_source_mem_nhds (I := S.extendedModel) z] with y hy
    simp only [Function.comp_apply, (extChartAt S.extendedModel z).left_inv hy]
    congr 1
    exact congrArg (fun w : D.Point => (Γ.toFun w : ℝ × S.ModelSpace))
      ((extChartAt S.extendedModel z).left_inv hy)

/-- C¹ regularity implies the local chart Lipschitz criterion. -/
instance isLocallyLipschitz_of_isC1 (Γ : EvolutionField D) [Γ.IsC1] :
    Γ.IsLocallyLipschitz where
  local_bound z := by
    have hz : S.extendedModel.IsInteriorPoint z := BoundarylessManifold.isInteriorPoint
    have hf := (contMDiffAt_iff.mp (Γ.regular z)).2.contDiffAt
      (range_mem_nhds_isInteriorPoint hz)
    exact hf.snd.exists_lipschitzOnWith

/-- Local chart Lipschitz bounds yield uniform nearby-state existence. -/
instance hasUniformLocalExistence_of_isLocallyLipschitz (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.HasUniformLocalExistence where
  exists_neighborhood z := by
    obtain ⟨U, hU, hz, ε, hε, hcurves⟩ := exists_uniform_manifold_curves_of_localLipschitz z
      (IsLocallyLipschitz.local_bound (Γ := Γ) z)
    refine ⟨U, hU, hz, ε, hε, ?_⟩
    intro x hx
    obtain ⟨η, hη₀, hη⟩ := hcurves x hx
    exact ⟨η, hη₀, hη, fun t ht => integralCurve_contMDiffAt_one Γ.continuous
      (hη.isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht))⟩

/-- Local chart Lipschitz bounds give uniqueness without differentiability. -/
instance hasLocalUniqueness_of_isLocallyLipschitz (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.HasLocalUniqueness where
  eq_near hη hξ h _ _ := isMIntegralCurveAt_eventuallyEq_of_localLipschitz
    (IsLocallyLipschitz.local_bound (Γ := Γ) _) hη hξ h

/-- The local chart Lipschitz criterion is sufficient for local classical existence and uniqueness. -/
theorem locallyWellPosed_of_isLocallyLipschitz (Γ : EvolutionField D)
    [Γ.IsLocallyLipschitz] : Γ.LocallyWellPosed :=
  { toHasLocalExistence := inferInstance, toHasLocalUniqueness := inferInstance }

end EvolutionField
end AOCM
