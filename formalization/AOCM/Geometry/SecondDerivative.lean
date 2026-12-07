/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Second derivatives and local minimum tests

The critical-point chain rule and finite-dimensional strict minimum test
use actual Fréchet derivatives. Positivity persists locally by compactness of
the unit sphere; restriction to lines gives the necessary semidefinite test.
-/

@[expose] public section

noncomputable section
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- The second-order chain rule at a critical point of the outer scalar. -/
theorem second_fderiv_comp_of_critical
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {f : F → ℝ} {x : E}
    (hh : ContDiffAt ℝ 2 h x) (hf : ContDiffAt ℝ 2 f (h x))
    (hc : fderiv ℝ f (h x) = 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (f ∘ h)) x u v =
      fderiv ℝ (fderiv ℝ f) (h x) (fderiv ℝ h x u) (fderiv ℝ h x v) := by
  have he : (fun y => fderiv ℝ (f ∘ h) y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f (h y) (fderiv ℝ h y v)) := by
    have hh' := hh.eventually (by norm_num)
    have hf' := hf.eventually (by norm_num)
    filter_upwards [hh', hh.continuousAt.tendsto.eventually hf'] with y hy hfy
    exact congrArg (fun A => A v)
      (fderiv_comp y (hfy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num)))
  have hdleft := (((hf.comp x hh).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hdh := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdright := (hdf.comp x (hh.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (hdh.clm_apply (hasFDerivAt_const v x))
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hr := hdright.fderiv
  simp only [Function.comp_apply] at hr
  rw [hdleft.fderiv, hr] at hd
  have hv := congrArg (fun A => A u) hd
  simpa only [hc, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, add_zero, zero_add] using hv

/-- Strict positivity of a continuously varying quadratic form persists locally
in finite dimension. Compactness is used only on the unit sphere. -/
theorem eventually_positive_bilinear
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] {B : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X}
    (hB : ContinuousAt B x) (hp : ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∀ᶠ y in 𝓝 x, ∀ v : E, v ≠ 0 → 0 < B y v v := by
  have hs : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  have hu : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < B y v v := by
    apply hs.eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by
      intro hz
      simp [hz] at hv
    have hC : ContinuousAt (fun z : X × E => B z.1 z.2 z.2) (x, v) :=
      ((hB.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact hC.eventually (Ioi_mem_nhds (hp v hv0))
  filter_upwards [hu] with y hy v hv
  have hn : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have h := hy _ hn
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  have hi : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  exact (mul_pos_iff_of_pos_left hi).mp ((mul_pos_iff_of_pos_left hi).mp h)

/-- The finite-dimensional second-derivative sufficient test, using the actual
Fréchet Hessian and local C² regularity. -/
theorem strict_local_min_of_positive_second
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hc : fderiv ℝ f x = 0)
    (hp : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x v v) :
    ∀ᶠ y in 𝓝 x, y ≠ x → f x < f y := by
  have hB := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hpos := eventually_positive_bilinear hB hp
  have hreg := hf.eventually (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hreg.and hpos)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy hne
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let c : ℝ → E := fun t => x + t • v
  have hcder (t : ℝ) : HasDerivAt c v t := by
    simpa only [c, Pi.add_def, id_eq, zero_add, one_smul] using
      (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
  have hc0 : c 0 = x := by simp only [c, zero_smul, add_zero]
  have hc1 : c 1 = y := by simp only [c, one_smul, v, add_sub_cancel]
  have hcmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : c t ∈ Metric.ball x ε := by
    change dist (x + t • v) x < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hn : ‖v‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm, v] using hy
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hn
  let F : ℝ → ℝ := f ∘ c
  let G : ℝ → ℝ := fun t => fderiv ℝ f (c t) v
  have hFd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (G t) t :=
    ((hball (hcmem t ht)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hcder t)
  have hGd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt G (fderiv ℝ (fderiv ℝ f) (c t) v v) t := by
    have h := (((hball (hcmem t ht)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hcder t)
    simpa only [Function.comp_apply, map_zero, add_zero] using h.clm_apply (hasDerivAt_const t v)
  have hGmono : StrictMonoOn G (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hGd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hGd t ht').deriv]
    exact (hball (hcmem t ht')).2 v hv
  have hG0 : G 0 = 0 := by simp only [G, hc0, hc, zero_apply]
  have hFmono : StrictMonoOn F (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hFd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa only [interior_Icc] using ht
    rw [(hFd t ⟨ht'.1.le, ht'.2.le⟩).deriv]
    rw [← hG0]
    exact hGmono (by simp) ⟨ht'.1.le, ht'.2.le⟩ ht'.1
  have h := hFmono (by simp) (by simp) (by norm_num : (0 : ℝ) < 1)
  simpa only [F, Function.comp_apply, hc0, hc1] using h

/-- Negation changes the sign of the actual second derivative. -/
theorem second_fderiv_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => -f y)) x u v = -fderiv ℝ (fderiv ℝ f) x u v := by
  have he : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  change fderiv ℝ (fderiv ℝ (-f)) x u v = _
  rw [he, fderiv_neg]
  rfl

/-- The second derivative is nonnegative in every direction at a local minimum. -/
theorem second_nonnegative_of_local_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  by_contra hn
  have hn' : fderiv ℝ (fderiv ℝ f) x v v < 0 := lt_of_not_ge hn
  let c : ℝ → E := fun t => x + t • v
  have hc0 : c 0 = x := by simp only [c, zero_smul, add_zero]
  have hcs : ContDiff ℝ 2 c := by fun_prop
  have hcd : HasDerivAt c v 0 := by
    simpa only [c, Pi.add_def, id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hcd_apply (s : ℝ) : fderiv ℝ c 0 s = s • v := by
    rw [hcd.hasFDerivAt.fderiv]
    rfl
  let G : ℝ → ℝ := (fun y => -f y) ∘ c
  have hneg : ContDiffAt ℝ 2 (fun y => -f y) (c 0) := by
    rw [hc0]
    exact hf.neg
  have hnegc : fderiv ℝ (fun y => -f y) (c 0) = 0 := by
    rw [hc0]
    change fderiv ℝ (-f) x = 0
    rw [fderiv_neg, hm.fderiv_eq_zero, neg_zero]
  have hGc : fderiv ℝ G 0 = 0 := by
    rw [fderiv_comp 0 (hneg.differentiableAt (by norm_num)) hcd.differentiableAt,
      hnegc, ContinuousLinearMap.zero_comp]
  have hGp (s : ℝ) (hs : s ≠ 0) : 0 < fderiv ℝ (fderiv ℝ G) 0 s s := by
    rw [second_fderiv_comp_of_critical hcs.contDiffAt hneg hnegc,
      hcd_apply, hc0, second_fderiv_neg]
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero hs]
  have hstrict := strict_local_min_of_positive_second (hneg.comp 0 hcs.contDiffAt) hGc hGp
  have hm' : IsLocalMin f (c 0) := by simpa only [hc0] using hm
  have hmin : IsLocalMin (f ∘ c) 0 := hm'.comp_continuous hcs.continuous.continuousAt
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → False := by
    filter_upwards [hstrict, hmin] with s hs hm' hne
    have hlt := hs hne
    change -f (c 0) < -f (c s) at hlt
    change f (c 0) ≤ f (c s) at hm'
    linarith
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hnear
  exact he (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith) (by positivity)

end AOCM
