/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.ScalarDerivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotonicity and vanishing loss on time intervals

A nonpositive scalar derivative gives monotonicity. Equal endpoint values of
an observable whose derivative is minus a continuous nonnegative loss force
that loss to vanish on the intervening segment. No state space is involved.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.TimeInterval

variable {I : TimeInterval}

/-- A nonpositive scalar derivative gives an antitone observable on the admitted interval. -/
theorem antitone_of_scalarDeriv_nonpos (E : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E)
    (hd : ∀ u, scalarDeriv E u ≤ 0) : Antitone E := by
  have hreg (u : I.Point) : DifferentiableAt ℝ (I.extend E) u.val :=
    ((I.contMDiffAt_extend_iff E u).mpr (hE u)).contDiffAt.differentiableAt (by norm_num)
  have hder (u : I.Point) : deriv (I.extend E) u.val = scalarDeriv E u := by
    unfold scalarDeriv
    rw [← I.mfderiv_extend E u (hE u), mfderiv_eq_fderiv]
    rfl
  have hanti : AntitoneOn (I.extend E) (I.openSet : Set ℝ) := by
    apply antitoneOn_of_deriv_nonpos I.ordConnected.convex
      (fun r hr => (hreg ⟨r, hr⟩).continuousAt.continuousWithinAt)
    · intro r hr
      exact (hreg ⟨r, interior_subset hr⟩).differentiableWithinAt
    · intro r hr
      exact (hder ⟨r, interior_subset hr⟩).trans_le (hd _)
  intro s t hst
  simpa only [I.extend_apply] using hanti s.property t.property hst

/-- Equal endpoint energies force continuous nonnegative dissipation to vanish on the
whole closed segment. No lower bound on the energy is required. -/
theorem dissipation_zero_on_Icc_of_energy_eq (E δ : I.Point → ℝ)
    (hE : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 E) (hδ : Continuous δ)
    (hbalance : ∀ u, scalarDeriv E u = -δ u) (hnonneg : ∀ u, 0 ≤ δ u)
    (s t : I.Point) (hst : s.val < t.val) (hreturn : E s = E t) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → δ u = 0 := by
  have hanti := antitone_of_scalarDeriv_nonpos E hE
    (fun u => (hbalance u).trans_le (neg_nonpos.mpr (hnonneg u)))
  have he (u : I.Point) (hsu : s.val ≤ u.val) (hut : u.val ≤ t.val) : E u = E s := by
    exact le_antisymm (hanti hsu) (hreturn ▸ hanti hut)
  have hi (u : I.Point) (hsu : s.val < u.val) (hut : u.val < t.val) : δ u = 0 := by
    have hevent : E =ᶠ[𝓝 u] (fun _ => E s) := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (Ioo_mem_nhds hsu hut)] with r hr
      exact he r hr.1.le hr.2.le
    have hd : scalarDeriv E u = 0 := by
      rw [scalarDeriv_congr hevent]
      simp [scalarDeriv, mfderiv_const]
    linarith [hbalance u]
  have hsub : Set.Icc s.val t.val ⊆ (I.openSet : Set ℝ) :=
    I.ordConnected.out s.property t.property
  have hc : ContinuousOn (I.extend δ) (I.openSet : Set ℝ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa only [Set.domRestrict_def, I.extend_apply] using hδ
  intro u hsu hut
  have hcont : ContinuousWithinAt (I.extend δ) (Set.Ioo s.val t.val) u.val :=
    ((hc u.val u.property).continuousAt (I.openSet.isOpen.mem_nhds u.property)).continuousWithinAt
  have hclose : u.val ∈ closure (Set.Ioo s.val t.val) := by
    rw [closure_Ioo hst.ne]
    exact ⟨hsu, hut⟩
  have hz := hcont.eq_const_of_mem_closure hclose (c := (0 : ℝ)) (fun r hr => by
    let v : I.Point := ⟨r, hsub ⟨hr.1.le, hr.2.le⟩⟩
    simpa only [show r = v.val from rfl, I.extend_apply] using hi v hr.1 hr.2)
  simpa only [I.extend_apply] using hz

end AOCM.TimeInterval
