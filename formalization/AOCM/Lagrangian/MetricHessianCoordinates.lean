/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.CoordinateFrame
public import AOCM.Geometry.SecondDerivative
public import AOCM.Lagrangian.MetricHessian

/-!
# Hessians at critical configurations

At a critical point, metric compatibility identifies the actual Hessian
with the ordinary second derivative in any configuration chart. The smooth
pullback identity requires no compatibility of source and target metrics.
Coordinate transfer gives the strict sufficient and weak necessary minimum tests.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- At a critical point, the metric Hessian is the derivative of the actual
scalar differential paired with a differentiable tangent field. -/
theorem hessian_eq_pairing_derivative_of_critical
    (f : SmoothScalar Q) (q : Q.Carrier)
    (hc : mfderiv Q.model 𝓘(ℝ, ℝ) f q = 0)
    (Y : VectorField Q)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (u : Q.Velocity q) :
    g.hessian f q u (Y q) =
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ)
        (fun r => (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f r (Y r))) q u) := by
  let X : VectorField Q := fun r => g.sharp r (mfderiv Q.model 𝓘(ℝ, ℝ) f r)
  have hX := (g.scalarGradient_smooth f).mdifferentiable (by simp) q
  have h := g.leviCivita_compatible X Y q hX hY u
  have he : (fun r => g.form r (X r) (Y r)) =
      (fun r => (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f r (Y r))) := by
    funext r
    change g.flat r (g.sharp r (mfderiv Q.model 𝓘(ℝ, ℝ) f r)) (Y r) = _
    rw [g.flat_sharp]
    rfl
  rw [he] at h
  have hzero : X q = 0 := by simp only [X, hc, map_zero]
  simp only [hzero, map_zero, zero_apply, add_zero] at h
  exact h.symm

/-- At a critical point the actual metric Hessian is the ordinary second
derivative in any smooth configuration chart. -/
theorem hessian_in_chart_of_critical (f : SmoothScalar Q) (φ : ConfigurationChart Q)
    (q : Q.Carrier) (hq : q ∈ φ.chart.source)
    (hc : mfderiv Q.model 𝓘(ℝ, ℝ) f q = 0) (u v : Q.Velocity q) :
    g.hessian f q u v =
      fderiv ℝ (fderiv ℝ (f ∘ φ.chart.symm)) (φ.chart q)
        (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q u)
        (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v) := by
  let F : Q.ModelSpace → ℝ := f ∘ φ.chart.symm
  let w : Q.ModelSpace := mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v
  let Y := φ.constantCoordinateField w
  have hφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hF (r : Q.Carrier) (hr : r ∈ φ.chart.source) : ContDiffAt ℝ ∞ F (φ.chart r) := by
    exact ((f.contMDiff (φ.chart.symm (φ.chart r))).comp _
      ((φ.smooth_symm _ (φ.chart.map_source hr)).contMDiffAt
        (φ.chart.open_target.mem_nhds (φ.chart.map_source hr)))).contDiffAt
  have hYq : Y q = v := by
    apply hφ.mfderiv_injective hq
    exact φ.derivative_constantCoordinateField w q hq
  have hpair (r : Q.Carrier) (hr : r ∈ φ.chart.source) :
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f r (Y r)) = fderiv ℝ F (φ.chart r) w := by
    have he : F ∘ φ.chart =ᶠ[𝓝 r] f := by
      filter_upwards [φ.chart.open_source.mem_nhds hr] with s hs
      exact congrArg f (φ.chart.left_inv hs)
    have hd := he.mfderiv_eq (I := Q.model) (I' := 𝓘(ℝ, ℝ))
    rw [mfderiv_comp r ((hF r hr).differentiableAt (by simp)).mdifferentiableAt
      (hφ.mdifferentiableAt hr), mfderiv_eq_fderiv] at hd
    have hv := congrArg (fun A => A (Y r)) hd
    change fderiv ℝ F (φ.chart r)
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart r (Y r)) = _ at hv
    rw [φ.derivative_constantCoordinateField w r hr] at hv
    exact hv.symm
  have he : (fun r => (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f r (Y r))) =ᶠ[𝓝 q]
      (fun r => fderiv ℝ F (φ.chart r) w) := by
    filter_upwards [φ.chart.open_source.mem_nhds hq] with r hr
    exact hpair r hr
  have hH := g.hessian_eq_pairing_derivative_of_critical f q hc Y
    ((φ.constantCoordinateField_smooth w q hq).mdifferentiableAt (by simp)) u
  rw [hYq, he.mfderiv_eq] at hH
  let G : Q.ModelSpace → ℝ := fun x => fderiv ℝ F x w
  have hdF := (((hF q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdG : HasFDerivAt G ((fderiv ℝ (fderiv ℝ F) (φ.chart q)).flip w) (φ.chart q) := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hdF.clm_apply (hasFDerivAt_const w (φ.chart q))
  have hchain := mfderiv_comp_apply q hdG.differentiableAt.mdifferentiableAt
    (hφ.mdifferentiableAt hq) u
  rw [mfderiv_eq_fderiv, hdG.fderiv] at hchain
  exact hH.trans hchain

end AOCM.MassMetric

namespace AOCM.MassMetric
variable {Q M : ConfigurationManifold} (g : MassMetric Q) (gM : MassMetric M)

/-- At an ambient critical point the actual Hessian pulls back under any smooth
map; no compatibility of the two metrics is required. -/
theorem hessian_pullback_of_critical (h : Q.Carrier → M.Carrier)
    (hs : ContMDiff Q.model M.model ∞ h) (f : SmoothScalar M) (p : SmoothScalar Q)
    (hp : ∀ r, p r = f (h r)) (q : Q.Carrier)
    (hc : mfderiv M.model 𝓘(ℝ, ℝ) f (h q) = 0) (u v : Q.Velocity q) :
    g.hessian p q u v = gM.hessian f (h q)
      (mfderiv Q.model M.model h q u) (mfderiv Q.model M.model h q v) := by
  have hp' : (p : Q.Carrier → ℝ) = f ∘ h := funext hp
  have hcp : mfderiv Q.model 𝓘(ℝ, ℝ) p q = 0 := by
    rw [hp', mfderiv_comp q (f.contMDiff.mdifferentiable (by simp) (h q))
      (hs.mdifferentiable (by simp) q), hc, ContinuousLinearMap.zero_comp]
  let φ := ConfigurationChart.centeredAt q
  let ψ := ConfigurationChart.centeredAt (h q)
  have hq : q ∈ φ.chart.source := mem_chart_source _ _
  have hx : h q ∈ ψ.chart.source := mem_chart_source _ _
  let a := φ.chart q
  let H : Q.ModelSpace → M.Carrier := h ∘ φ.chart.symm
  let F : Q.ModelSpace → M.ModelSpace := ψ.chart ∘ H
  let U : M.ModelSpace → ℝ := f ∘ ψ.chart.symm
  let P : Q.ModelSpace → ℝ := p ∘ φ.chart.symm
  have hφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hφi := (φ.smooth_symm a (φ.chart.map_source hq)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hq))
  have hHa : H a = h q := congrArg h (φ.chart.left_inv hq)
  have hFa : F a = ψ.chart (h q) := congrArg ψ.chart hHa
  have hH : ContMDiffAt 𝓘(ℝ, Q.ModelSpace) M.model ∞ H a :=
    (hs (φ.chart.symm a)).comp a hφi
  have hψ : ContMDiffAt M.model 𝓘(ℝ, M.ModelSpace) ∞ ψ.chart (H a) := by
    rw [hHa]
    exact (ψ.smooth (h q) hx).contMDiffAt (ψ.chart.open_source.mem_nhds hx)
  have hF : ContDiffAt ℝ ∞ F a := (hψ.comp a hH).contDiffAt
  have hψi := (ψ.smooth_symm (ψ.chart (h q)) (ψ.chart.map_source hx)).contMDiffAt
    (ψ.chart.open_target.mem_nhds (ψ.chart.map_source hx))
  have hU : ContDiffAt ℝ ∞ U (F a) := by
    rw [hFa]
    exact ((f.contMDiff (ψ.chart.symm (ψ.chart (h q)))).comp _ hψi).contDiffAt
  have hUc : fderiv ℝ U (F a) = 0 := by
    rw [hFa]
    change fderiv ℝ (f ∘ ψ.chart.symm) (ψ.chart (h q)) = 0
    have hn : mfderiv 𝓘(ℝ, M.ModelSpace) 𝓘(ℝ, ℝ)
        (f ∘ ψ.chart.symm) (ψ.chart (h q)) = 0 := by
      rw [mfderiv_comp _
        (f.contMDiff.mdifferentiable (by simp) _) (hψi.mdifferentiableAt (by simp)),
        ψ.chart.left_inv hx, hc, ContinuousLinearMap.zero_comp]
    rw [mfderiv_eq_fderiv] at hn
    exact hn
  have he : U ∘ F =ᶠ[𝓝 a] P := by
    have hn : ∀ᶠ x in 𝓝 a, H x ∈ ψ.chart.source := by
      have hm : ψ.chart.source ∈ 𝓝 (H a) := by
        rw [hHa]
        exact ψ.chart.open_source.mem_nhds hx
      exact hH.continuousAt hm
    filter_upwards [hn] with x hx'
    change f (ψ.chart.symm (ψ.chart (H x))) = p (φ.chart.symm x)
    rw [ψ.chart.left_inv hx']
    exact (hp _).symm
  have hFd (w : Q.Velocity q) :
      fderiv ℝ F a (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q w) =
        mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ.chart (h q) (mfderiv Q.model M.model h q w) := by
    have hd := mfderiv_comp a (hψ.mdifferentiableAt (by simp)) (hH.mdifferentiableAt (by simp))
    have hi := mfderiv_comp a (hs.mdifferentiable (by simp) _) (hφi.mdifferentiableAt (by simp))
    rw [φ.chart.left_inv hq] at hi
    rw [mfderiv_eq_fderiv, hHa] at hd
    change fderiv ℝ F a = _ at hd
    rw [hd]
    change mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ.chart (h q)
      (mfderiv 𝓘(ℝ, Q.ModelSpace) M.model H a
        (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q w)) = _
    rw [hi]
    have hinv := congrArg (fun L => L w) (hφ.symm_comp_deriv hq)
    change mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm a
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q w) = w at hinv
    exact congrArg (fun z => mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ.chart (h q)
      (mfderiv Q.model M.model h q z)) hinv
  rw [g.hessian_in_chart_of_critical p φ q hq hcp,
    gM.hessian_in_chart_of_critical f ψ (h q) hx hc]
  have hsecond := second_fderiv_comp_of_critical
    (hF.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (hU.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hUc
    (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q u)
    (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v)
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq, hFd u, hFd v, hFa] at hsecond
  exact hsecond

end AOCM.MassMetric

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The metric Hessian gives the sufficient strict and necessary weak local
minimum tests at a critical configuration. -/
theorem hessian_minimum_test (f : SmoothScalar Q) (q : Q.Carrier)
    (hc : mfderiv Q.model 𝓘(ℝ, ℝ) f q = 0) :
    ((∀ v : Q.Velocity q, v ≠ 0 → 0 < g.hessian f q v v) →
      ∀ᶠ r in 𝓝 q, r ≠ q → f q < f r) ∧
    (IsLocalMin f q → ∀ v : Q.Velocity q, 0 ≤ g.hessian f q v v) := by
  let φ := ConfigurationChart.centeredAt q
  have hq : q ∈ φ.chart.source := mem_chart_source _ _
  let a := φ.chart q
  let F : Q.ModelSpace → ℝ := f ∘ φ.chart.symm
  have hφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hφi := (φ.smooth_symm a (φ.chart.map_source hq)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hq))
  have hF : ContDiffAt ℝ 2 F a :=
    (((f.contMDiff (φ.chart.symm a)).comp a hφi).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hFc : fderiv ℝ F a = 0 := by
    change fderiv ℝ (f ∘ φ.chart.symm) a = 0
    have hn : mfderiv 𝓘(ℝ, Q.ModelSpace) 𝓘(ℝ, ℝ) (f ∘ φ.chart.symm) a = 0 := by
      rw [mfderiv_comp a
        (f.contMDiff.mdifferentiable (by simp) _) (hφi.mdifferentiableAt (by simp)),
        φ.chart.left_inv hq, hc, ContinuousLinearMap.zero_comp]
    rw [mfderiv_eq_fderiv] at hn
    exact hn
  let e := hφ.mfderiv hq
  have hrep (w : Q.ModelSpace) : g.hessian f q (e.symm w) (e.symm w) =
      fderiv ℝ (fderiv ℝ F) a w w := by
    rw [g.hessian_in_chart_of_critical f φ q hq hc]
    change fderiv ℝ (fderiv ℝ F) a (e (e.symm w)) (e (e.symm w)) = _
    rw [e.apply_symm_apply]
  constructor
  · intro hp
    have hpos (w : Q.ModelSpace) (hw : w ≠ 0) : 0 < fderiv ℝ (fderiv ℝ F) a w w := by
      rw [← hrep]
      apply hp
      intro hz
      have he := congrArg e hz
      simp only [e.apply_symm_apply, map_zero] at he
      exact hw he
    have hm := strict_local_min_of_positive_second hF hFc hpos
    have ht := (hφ.mdifferentiableAt hq).continuousAt.tendsto.eventually hm
    filter_upwards [φ.chart.open_source.mem_nhds hq, ht] with r hr hmr hne
    have hneq : φ.chart r ≠ a := fun h => hne (φ.chart.injOn hr hq h)
    have h := hmr hneq
    simpa only [F, Function.comp_apply, a, φ.chart.left_inv hq, φ.chart.left_inv hr] using h
  · intro hm v
    have hm' : IsLocalMin f (φ.chart.symm a) := by
      rw [φ.chart.left_inv hq]
      exact hm
    have hFm : IsLocalMin F a := hm'.comp_continuous hφi.continuousAt
    rw [g.hessian_in_chart_of_critical f φ q hq hc]
    exact second_nonnegative_of_local_min hF hFm _

end AOCM.MassMetric
