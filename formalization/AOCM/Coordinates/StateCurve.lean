/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Dynamics

/-!
# Reconstruction of configuration histories from state curves

A C¹ admitted state curve need not be the tangent lift of its configuration
projection. If its coordinate position derivative equals its recorded velocity,
the projection gains C² regularity. With the original physical time retained,
its complete state lift is then exactly the given curve.
The argument is local in configuration charts and uses no force or formulation.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}

/-- A C¹ admitted state curve with coordinate position rate equal to its recorded velocity has a C² configuration projection. -/
theorem stateCurve_configuration_contMDiff_two
    (z : I.Point → D.Point) (hz : ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 z)
    (hv : ∀ (φ : ConfigurationChart Q) (t : I.Point), D.configuration (z t) ∈ φ.chart.source →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) (fun s => φ.chart (D.configuration (z s))) t (1 : ℝ) =
        (φ.stateChart D (z t)).2.2) :
    ContMDiff 𝓘(ℝ, ℝ) Q.model 2 (fun t => D.configuration (z t)) := by
  have hq : ContMDiff 𝓘(ℝ, ℝ) Q.model 1 (fun t => D.configuration (z t)) :=
    (D.configuration_smooth.of_le (by simp)).comp hz
  intro t
  let φ := ConfigurationChart.centeredAt (D.configuration (z t))
  have hφ : D.configuration (z t) ∈ φ.chart.source := mem_chart_source _ _
  let f : I.Point → Q.ModelSpace := fun s => φ.chart (D.configuration (z s))
  let V : ℝ → Q.ModelSpace := fun s => (φ.stateChart D (I.extend z s)).2.2
  have hf (s : I.Point) (hs : D.configuration (z s) ∈ φ.chart.source) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) 1 f s :=
    (((φ.smooth _ hs).contMDiffAt (φ.chart.open_source.mem_nhds hs)).of_le (by simp)).comp s (hq s)
  have hV : ContDiffAt ℝ 1 V t := by
    have hze := (I.contMDiffAt_extend_iff z t).mpr (hz t)
    have hchart := (φ.stateChart_contMDiffAt (z t) hφ).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hc := hchart.comp_of_eq hze (I.extend_apply z t)
    exact hc.contDiffAt.snd.snd
  have hnear : ∀ᶠ s : ℝ in 𝓝 (t:ℝ), s ∈ I.openSet ∧ D.configuration (I.extend z s) ∈ φ.chart.source := by
    have he := (I.contMDiffAt_extend_iff z t).mpr (hz t)
    have hq' := (D.configuration_smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiffAt.comp (t:ℝ) he
    have hφ' : D.configuration (I.extend z (t:ℝ)) ∈ φ.chart.source := by
      simpa only [I.extend_apply] using hφ
    exact Filter.Eventually.and (I.openSet.isOpen.mem_nhds t.property)
      (hq'.continuousAt (φ.chart.open_source.mem_nhds hφ'))
  have hder : ∀ᶠ s : ℝ in 𝓝 (t:ℝ), HasDerivAt (I.extend f) (V s) s := by
    filter_upwards [hnear] with s hs
    let u : I.Point := ⟨s,hs.1⟩
    have hus : D.configuration (z u) ∈ φ.chart.source := by
      simpa only [show s = (u:ℝ) from rfl,I.extend_apply] using hs.2
    have hfu := hf u hus
    have hreg := ((I.contMDiffAt_extend_iff f u).mpr hfu).contDiffAt
    have hd : deriv (I.extend f) s = V s := by
      change fderiv ℝ (I.extend f) (u:ℝ) (1:ℝ) = _
      have hnorm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) (I.extend f) (u : ℝ) =
          fderiv ℝ (I.extend f) (u : ℝ) := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← hnorm, I.mfderiv_extend f u hfu]
      exact (hv φ u hus).trans (by simp only [V,show s = (u:ℝ) from rfl,I.extend_apply])
    exact hd ▸ hreg.differentiableAt_one.hasDerivAt
  have hf2 : ContDiffAt ℝ 2 (I.extend f) t := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    refine ⟨fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (V s), ?_, contDiffAt_const.smulRight hV⟩
    obtain ⟨u,hu,hd⟩ := hder.exists_mem
    exact ⟨u,hu,fun s hs => (hd s hs).hasFDerivAt⟩
  have hi := ((φ.smooth_symm _ (φ.chart.map_source hφ)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hφ))).of_le (WithTop.coe_le_coe.mpr le_top : (2:ℕ∞ω) ≤ ∞)
  have hc := hi.comp t ((I.contMDiffAt_extend_iff f t).mp hf2.contMDiffAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hq.continuous.continuousAt (φ.chart.open_source.mem_nhds hφ)] with s hs
  exact (φ.chart.left_inv hs).symm

/-- The coordinate velocity conditions recover the intrinsic derivative of the configuration projection. -/
theorem stateCurve_configuration_velocity
    (z : I.Point → D.Point) (hz : ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 z)
    (hv : ∀ (φ : ConfigurationChart Q) (t : I.Point), D.configuration (z t) ∈ φ.chart.source →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) (fun s => φ.chart (D.configuration (z s))) t (1 : ℝ) =
        (φ.stateChart D (z t)).2.2) (t : I.Point) :
    mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => D.configuration (z s)) t (1 : ℝ) = D.velocity (z t) := by
  let φ := ConfigurationChart.centeredAt (D.configuration (z t))
  have hφ : D.configuration (z t) ∈ φ.chart.source := mem_chart_source _ _
  have hdφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp),φ.smooth_symm.mdifferentiableOn (by simp)⟩
  apply hdφ.mfderiv_injective hφ
  have hq := ((D.configuration_smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp hz).mdifferentiable (by simp) t
  have hc := mfderiv_comp_apply t (hdφ.mdifferentiableAt hφ) hq (1:ℝ)
  exact hc.symm.trans (hv φ t hφ)

/-- A time-normalized C¹ state curve satisfying the position–velocity relation is the exact state lift of a C² admitted history. -/
theorem exists_admissibleHistory_of_stateCurve
    (z : I.Point → D.Point) (hz : ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 z)
    (ht : ∀ t : I.Point, D.time (z t) = t.val)
    (hv : ∀ (φ : ConfigurationChart Q) (t : I.Point), D.configuration (z t) ∈ φ.chart.source →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) (fun s => φ.chart (D.configuration (z s))) t (1 : ℝ) =
        (φ.stateChart D (z t)).2.2) :
    ∃ γ : AdmissibleHistory D I, ∀ t, γ.stateHistory t = z t := by
  let q : ConfigurationHistory Q I :=
    ⟨fun t => D.configuration (z t),stateCurve_configuration_contMDiff_two z hz hv⟩
  have hvq (t : I.Point) : q.velocity t = D.velocity (z t) :=
    stateCurve_configuration_velocity z hz hv t
  have hs (t : I.Point) : q.stateHistory t = (z t).val := by
    change Q.state t.val (D.configuration (z t)) (q.velocity t) = _
    rw [hvq,← ht t]
    rfl
  let γ : AdmissibleHistory D I := ⟨q,fun t => by rw [hs]; exact (z t).property⟩
  exact ⟨γ,fun t => Subtype.ext (hs t)⟩

end AOCM
