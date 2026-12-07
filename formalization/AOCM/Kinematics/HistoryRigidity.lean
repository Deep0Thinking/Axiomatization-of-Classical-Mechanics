/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.History
public import AOCM.Kinematics.TimeInterval
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Histories with zero velocity on a time segment

Zero velocity forces a configuration history to be constant on the specified
segment, also when its configurations lie on a manifold rather than a vector space.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ConfigurationHistory

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- A manifold-valued history with zero velocity between two admitted times is constant
on that closed segment. No equation of motion or global time domain is assumed. -/
theorem constant_on_Icc_of_velocity_eq_zero (γ : ConfigurationHistory Q I)
    (s t : I.Point) (hst : s.val < t.val)
    (hv : ∀ u : I.Point, s.val < u.val → u.val < t.val → γ.velocity u = 0) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ u = γ s := by
  have hsub : Set.Icc s.val t.val ⊆ (I.openSet : Set ℝ) :=
    I.ordConnected.out s.property t.property
  have hreg (u : I.Point) : ContMDiffAt 𝓘(ℝ, ℝ) Q.model 1 (I.extend γ) u.val :=
    (I.contMDiffAt_extend_iff γ u).mpr (γ.contMDiff.of_le (by norm_num) u)
  let v : (q : Q.Carrier) → Q.Velocity q := fun _ => 0
  have hcurve : IsMIntegralCurveOn (I := Q.model) (I.extend γ) v
      (Set.Ioo s.val t.val) := by
    intro r hr
    let u : I.Point := ⟨r, hsub ⟨hr.1.le, hr.2.le⟩⟩
    have hd : mfderiv 𝓘(ℝ, ℝ) Q.model (I.extend γ) r = 0 := by
      rw [show r = u.val from rfl, I.mfderiv_extend γ u
        (γ.contMDiff.of_le (by norm_num) u)]
      apply ContinuousLinearMap.ext_ring
      exact hv u hr.1 hr.2
    have h := (hreg u).mdifferentiableAt (by norm_num) |>.hasMFDerivAt
    rw [hd] at h
    simpa [v, ContinuousLinearMap.smulRight_zero] using h.hasMFDerivWithinAt
  let c : ℝ := (s.val + t.val) / 2
  have hc : c ∈ Set.Ioo s.val t.val := by dsimp [c]; constructor <;> linarith
  have hz : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, v q⟩ : Q.KinematicState)) := Bundle.contMDiff_zeroSection ℝ _
  have he : Set.EqOn (I.extend γ) (fun _ => I.extend γ c) (Set.Ioo s.val t.val) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hc hz hcurve
      ((isMIntegralCurve_const (v := v) (x := I.extend γ c) rfl).isMIntegralCurveOn _) rfl
  have hclosed : Set.EqOn (I.extend γ) (fun _ => I.extend γ c)
      (Set.Icc s.val t.val) := by
    apply he.of_subset_closure
      (fun r hr => (hreg ⟨r, hsub hr⟩).continuousAt.continuousWithinAt)
      continuousOn_const Set.Ioo_subset_Icc_self
    rw [closure_Ioo hst.ne]
  intro u hsu hut
  have hu := hclosed ⟨hsu, hut⟩
  have hs := hclosed (Set.left_mem_Icc.mpr hst.le)
  simpa only [I.extend_apply] using hu.trans hs.symm

/-- A history with zero velocity at every admitted time is constant on its interval. -/
theorem constant_of_velocity_eq_zero (γ : ConfigurationHistory Q I)
    (hv : ∀ u, γ.velocity u = 0) : ∀ s t, γ s = γ t := by
  intro s t
  rcases lt_trichotomy s.val t.val with hst | hst | hts
  · exact (γ.constant_on_Icc_of_velocity_eq_zero s t hst
      (fun u _ _ => hv u) t hst.le le_rfl).symm
  · exact congrArg γ (Subtype.ext hst)
  · exact γ.constant_on_Icc_of_velocity_eq_zero t s hts
      (fun u _ _ => hv u) s hts.le le_rfl

end AOCM.ConfigurationHistory
