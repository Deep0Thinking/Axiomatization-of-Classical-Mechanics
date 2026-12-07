/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.HistoryField
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Continuity of fields along histories

The topology is the actual tangent-bundle topology. Local trivializations
are used only to prove continuity of fiberwise operations.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace TimeInterval

variable {I : TimeInterval}

theorem scalarDeriv_eq_deriv (f : I.Point → ℝ) (t : I.Point)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f t) :
    scalarDeriv f t = deriv (I.extend f) t.val := by
  unfold scalarDeriv
  rw [← I.mfderiv_extend f t hf, mfderiv_eq_fderiv]
  rfl

/-- A C¹ scalar coefficient has a continuous derivative on the original interval. -/
theorem scalarDeriv_continuousAt (f : I.Point → ℝ) (t : I.Point)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f t) :
    ContinuousAt (scalarDeriv f) t := by
  have he := ((I.contMDiffAt_extend_iff f t).mpr hf).contDiffAt
  have hd := (he.derivWithin (m := 0) (by norm_num)).continuousAt
  apply (hd.comp continuous_subtype_val.continuousAt).congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf] with s hs
  exact scalarDeriv_eq_deriv f s hs

end TimeInterval

namespace HistoryField

variable {Q : ConfigurationManifold} {I : TimeInterval} {γ : ConfigurationHistory Q I}

theorem continuousAt_add (W Z : HistoryField γ) (t : I.Point)
    (hW : ContinuousAt (fun s => (⟨γ s, W s⟩ : Q.KinematicState)) t)
    (hZ : ContinuousAt (fun s => (⟨γ s, Z s⟩ : Q.KinematicState)) t) :
    ContinuousAt (fun s => (⟨γ s, (W + Z) s⟩ : Q.KinematicState)) t := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (e.tendsto_nhds_iff (e.mem_source.mpr ht)).mpr
  refine ⟨γ.contMDiff.continuous.continuousAt, ?_⟩
  have hw := ((e.tendsto_nhds_iff (e.mem_source.mpr ht)).mp hW).2
  have hz := ((e.tendsto_nhds_iff (e.mem_source.mpr ht)).mp hZ).2
  have heq : (fun s => (e (⟨γ s, (W + Z) s⟩ : Q.KinematicState)).2) =ᶠ[𝓝 t]
      (fun s => (e (⟨γ s, W s⟩ : Q.KinematicState)).2 +
        (e (⟨γ s, Z s⟩ : Q.KinematicState)).2) := by
    filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht)] with s hs
    exact (e.linear ℝ hs).map_add (W s) (Z s)
  have hc : ContinuousAt (fun s => (e (⟨γ s, W s⟩ : Q.KinematicState)).2 +
      (e (⟨γ s, Z s⟩ : Q.KinematicState)).2) t := hw.add hz
  exact hc.congr_of_eventuallyEq heq

theorem continuousAt_smul (f : I.Point → ℝ) (W : HistoryField γ) (t : I.Point)
    (hf : ContinuousAt f t)
    (hW : ContinuousAt (fun s => (⟨γ s, W s⟩ : Q.KinematicState)) t) :
    ContinuousAt (fun s => (⟨γ s, (f • W) s⟩ : Q.KinematicState)) t := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (e.tendsto_nhds_iff (e.mem_source.mpr ht)).mpr
  refine ⟨γ.contMDiff.continuous.continuousAt, ?_⟩
  have hw := ((e.tendsto_nhds_iff (e.mem_source.mpr ht)).mp hW).2
  have heq : (fun s => (e (⟨γ s, (f • W) s⟩ : Q.KinematicState)).2) =ᶠ[𝓝 t]
      (fun s => f s • (e (⟨γ s, W s⟩ : Q.KinematicState)).2) := by
    filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht)] with s hs
    exact (e.linear ℝ hs).map_smul (f s) (W s)
  have hc : ContinuousAt (fun s => f s • (e (⟨γ s, W s⟩ : Q.KinematicState)).2) t := hf.smul hw
  exact hc.congr_of_eventuallyEq heq

theorem continuousAt_sum {ι : Type*} (s : Finset ι) (W : ι → HistoryField γ) (t : I.Point)
    (hW : ∀ i ∈ s, ContinuousAt (fun u => (⟨γ u, W i u⟩ : Q.KinematicState)) t) :
    ContinuousAt (fun u => (⟨γ u, (∑ i ∈ s, W i) u⟩ : Q.KinematicState)) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply, Function.comp_def, Bundle.zeroSection] using
      (Bundle.contMDiff_zeroSection ℝ (IB := Q.model) (F := Q.ModelSpace)
        (n := 1) (TangentSpace Q.model)).continuous.continuousAt.comp
        γ.contMDiff.continuous.continuousAt
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using continuousAt_add (W i) (∑ j ∈ s, W j) t
      (hW i (Finset.mem_insert_self ..)) (ih (fun j hj => hW j (Finset.mem_insert_of_mem hj)))

end HistoryField

end AOCM
