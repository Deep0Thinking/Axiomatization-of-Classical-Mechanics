/-
Copyright (c) 2023 Winston Yin. All rights reserved.
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Winston Yin, Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.MaximalMotion
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-
The chart-conversion argument below adapts mathlib's manifold integral-curve
existence proof, Copyright (c) 2023 Winston Yin, released under Apache 2.0.
Source: Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean (pinned revision).
-/

/-!
# Uniform local existence near an initial state

The analytic input for compact continuation: nearby states share a positive
existence time, and their coordinate solutions stay in the chosen chart.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric

namespace AOCM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A C¹ coordinate field has a uniform local flow staying in any prescribed
open neighborhood of its initial point. -/
theorem exists_uniform_coordinate_curves {f : E → E} {x₀ : E}
    (hf : ContDiffAt ℝ 1 f x₀) {U : Set E} (hU : IsOpen U) (hx : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ ball x₀ r,
      ∃ α : ℝ → E, α 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt α (f (α t)) t ∧ α t ∈ U := by
  obtain ⟨ε₀, hε₀, a, r₀, L, K, hr₀, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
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
/-- Nearby initial states in a manifold share a positive existence time. -/
theorem exists_uniform_manifold_curves {V : (x : M) → TangentSpace J x} (x₀ : M)
    (hV : ContMDiffAt J J.tangent 1
      (fun x => (⟨x, V x⟩ : TangentBundle J M)) x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ),
      ∀ x ∈ U, ∃ η : ℝ → M, η 0 = x ∧ IsMIntegralCurveOn η V (Ioo (-ε) ε) := by
  have hx₀ : J.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  have hf := (contMDiffAt_iff.mp hV).2.contDiffAt (range_mem_nhds_isInteriorPoint hx₀)
  obtain ⟨r, hr, ε, hε, hflow⟩ := exists_uniform_coordinate_curves hf.snd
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

omit [CompleteSpace E] [IsManifold J 1 M] [BoundarylessManifold J M] in
/-- Compactness turns neighborhood-wise uniform existence into one positive time
valid on a compact set, independently of the regularity used to obtain it. -/
theorem exists_uniform_curves_on_compact_of_local {V : (x : M) → TangentSpace J x}
    (hV : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ε > (0 : ℝ),
      ∀ x ∈ U, ∃ η : ℝ → M, η 0 = x ∧ IsMIntegralCurveOn η V (Ioo (-ε) ε))
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, ∃ η : ℝ → M,
      η 0 = x ∧ IsMIntegralCurveOn η V (Ioo (-ε) ε) := by
  classical
  choose U hU hxU ε hε hcurves using hV
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hmin : ∀ s : Finset M, ∃ r > (0 : ℝ), ∀ x ∈ s, r ≤ ε x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨r, hr, hrs⟩ := ih
      refine ⟨min r (ε x), lt_min hr (hε x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrs y hy)
  obtain ⟨r, hr, hrs⟩ := hmin s
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
  obtain ⟨η, hη₀, hη⟩ := hcurves y x hxy
  exact ⟨η, hη₀, hη.mono (Ioo_subset_Ioo (neg_le_neg (hrs y hys)) (hrs y hys))⟩

/-- A C¹ manifold field has a common positive existence time on each compact set. -/
theorem exists_uniform_curves_on_compact {V : (x : M) → TangentSpace J x}
    (hV : ContMDiff J J.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle J M)))
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, ∃ η : ℝ → M,
      η 0 = x ∧ IsMIntegralCurveOn η V (Ioo (-ε) ε) :=
  exists_uniform_curves_on_compact_of_local
    (fun x => exists_uniform_manifold_curves x (hV x)) hK

namespace EvolutionField

/-- Nearby initial states share a positive existence time. This hypothesis records
the local existence needed for compact continuation without imposing C¹ regularity. -/
class HasUniformLocalExistence {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) : Prop where
  exists_neighborhood : ∀ z₀ : D.Point, ∃ U : Set D.Point,
    IsOpen U ∧ z₀ ∈ U ∧ ∃ ε > (0 : ℝ), ∀ z ∈ U, ∃ η : ℝ → D.Point,
      η 0 = z ∧ IsMIntegralCurveOn η Γ.toFun (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t

/-- Uniform local existence in particular supplies a local curve through each point. -/
instance hasLocalExistence_of_uniform {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) [Γ.HasUniformLocalExistence] : Γ.HasLocalExistence where
  exists_curve s₀ z₀ := by
    obtain ⟨U, _, hz₀, ε, hε, hcurves⟩ :=
      HasUniformLocalExistence.exists_neighborhood (Γ := Γ) z₀
    obtain ⟨η, hη₀, hη, hrη⟩ := hcurves z₀ hz₀
    refine ⟨η ∘ (· - s₀), by simpa using hη₀, ?_, ?_⟩
    · have hzero : IsMIntegralCurveAt η Γ.toFun 0 :=
        hη.isMIntegralCurveAt (Ioo_mem_nhds (by linarith) hε)
      simpa using (isMIntegralCurveAt_comp_sub (dt := s₀)).mpr hzero
    · have hzero := hrη 0 (by constructor <;> linarith)
      have hzero' : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η (s₀ - s₀) := by
        simpa using hzero
      exact hzero'.comp s₀ (f := fun s : ℝ => s - s₀)
        (contDiffAt_id.sub contDiffAt_const).contMDiffAt

/-- C¹ regularity supplies uniform local existence through the coordinate theorem. -/
instance hasUniformLocalExistence_of_isC1 {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) [Γ.IsC1] : Γ.HasUniformLocalExistence where
  exists_neighborhood z₀ := by
    obtain ⟨U, hU, hz₀, ε, hε, hcurves⟩ :=
      exists_uniform_manifold_curves z₀ (Γ.regular z₀)
    refine ⟨U, hU, hz₀, ε, hε, ?_⟩
    intro z hz
    obtain ⟨η, hη₀, hη⟩ := hcurves z hz
    exact ⟨η, hη₀, hη, fun t ht => integralCurve_contMDiffAt_one Γ.continuous
      (hη.isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht))⟩

/-- Uniform local existence gives classical curves on a common interval for a compact set. -/
theorem exists_uniform_curves_on_compact {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) [Γ.HasUniformLocalExistence]
    {K : Set D.Point} (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ z ∈ K, ∃ η : ℝ → D.Point,
      η 0 = z ∧ IsMIntegralCurveOn η Γ.toFun (Ioo (-ε) ε) ∧
        ∀ t ∈ Ioo (-ε) ε, ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η t := by
  classical
  choose U hU hxU ε hε hcurves using
    (HasUniformLocalExistence.exists_neighborhood (Γ := Γ))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  have hmin : ∀ s : Finset D.Point, ∃ r > (0 : ℝ), ∀ x ∈ s, r ≤ ε x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨r, hr, hrs⟩ := ih
      refine ⟨min r (ε x), lt_min hr (hε x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrs y hy)
  obtain ⟨r, hr, hrs⟩ := hmin s
  refine ⟨r, hr, ?_⟩
  intro z hz
  obtain ⟨y, hy⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hys, hzy⟩ := mem_iUnion.mp hy
  obtain ⟨η, hη₀, hη, hrη⟩ := hcurves y z hzy
  have hsub := Ioo_subset_Ioo (neg_le_neg (hrs y hys)) (hrs y hys)
  exact ⟨η, hη₀, hη.mono hsub, fun t ht => hrη t (hsub ht)⟩

end EvolutionField

end AOCM
