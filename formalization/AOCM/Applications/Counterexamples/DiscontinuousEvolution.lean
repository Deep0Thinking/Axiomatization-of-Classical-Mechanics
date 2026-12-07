/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.LowRegularity

/-!
# Deterministic evolution with a discontinuous field

The law `x' = 0`, `y' = if x = 0 then 0 else 1` has a smooth affine trajectory
through every initial state and unique classical motions. Its field and its
initial-state evolution map are discontinuous. Existence and uniqueness alone
therefore do not impose ambient continuity or continuous dependence.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace AOCM.DiscontinuousEvolution

abbrev State := LowRegularity.State
abbrev Extended := LowRegularity.Extended
abbrev stateSpace := LowRegularity.stateSpace
abbrev domain := LowRegularity.domain

/-- A transverse coefficient that jumps at the invariant line `x = 0`. -/
def rate (x : ℝ) : ℝ := if x = 0 then 0 else 1

/-- The discontinuous state velocity, constant along each of its trajectories. -/
def velocity (p : State) : State := (0, rate p.1)

/-- Adjoin the unit clock to the state velocity. -/
def coordinateField (z : Extended) : Extended := (1, velocity z.2)

/-- The exact global trajectory for arbitrary initial time and state. -/
def trajectory (s₀ : ℝ) (z₀ : Extended) (s : ℝ) : Extended :=
  (z₀.1 + (s - s₀), (z₀.2.1, z₀.2.2 + (s - s₀) * rate z₀.2.1))

@[simp] theorem trajectory_initial (s₀ : ℝ) (z₀ : Extended) :
    trajectory s₀ z₀ s₀ = z₀ := by simp [trajectory]

theorem trajectory_hasDerivAt (s₀ : ℝ) (z₀ : Extended) (s : ℝ) :
    HasDerivAt (trajectory s₀ z₀) (coordinateField (trajectory s₀ z₀ s)) s := by
  convert!
    (((hasDerivAt_id s).sub_const s₀).const_add z₀.1).prodMk
      ((hasDerivAt_const s z₀.2.1).prodMk
        ((((hasDerivAt_id s).sub_const s₀).mul_const
          (rate z₀.2.1)).const_add z₀.2.2)) using 1
  simp [trajectory, coordinateField, velocity]

/-- Each individual trajectory is smooth, despite transverse field discontinuity. -/
theorem trajectory_contDiff (s₀ : ℝ) (z₀ : Extended) :
    ContDiff ℝ ∞ (trajectory s₀ z₀) := by
  unfold trajectory
  fun_prop

/-- The jump coefficient is discontinuous at zero. -/
theorem rate_not_continuousAt_zero : ¬ ContinuousAt rate 0 := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp h (1 / 2) (by norm_num)
  have hd : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hh := hbound hd
  norm_num [rate, ne_of_gt (half_pos hδ)] at hh

/-- The coefficient consequently has no global continuity proof. -/
theorem rate_not_continuous : ¬ Continuous rate :=
  fun h => rate_not_continuousAt_zero h.continuousAt

/-- The Cartesian representative is discontinuous at every time and every
state on the invariant axis, not only at the origin. -/
theorem coordinateField_not_continuousAt_axis (t₀ y₀ : ℝ) :
    ¬ ContinuousAt coordinateField (t₀, ((0 : ℝ), y₀)) := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp h (1 / 2) (by norm_num)
  have hd : dist (t₀, (δ / 2, y₀)) (t₀, ((0 : ℝ), y₀)) < δ := by
    simp [Prod.dist_eq, abs_of_pos hδ, hδ]
  have hh := hbound hd
  norm_num [coordinateField, velocity, rate, ne_of_gt (half_pos hδ), Prod.dist_eq] at hh

private theorem derivative_time {η : ℝ → Extended} {v : Extended} {s : ℝ}
    (h : HasDerivAt η v s) : HasDerivAt (fun r => (η r).1) v.1 s := by
  simpa using h.hasFDerivAt.fst.hasDerivAt

private theorem derivative_x {η : ℝ → Extended} {v : Extended} {s : ℝ}
    (h : HasDerivAt η v s) : HasDerivAt (fun r => (η r).2.1) v.2.1 s := by
  simpa using h.hasFDerivAt.snd.fst.hasDerivAt

private theorem derivative_y {η : ℝ → Extended} {v : Extended} {s : ℝ}
    (h : HasDerivAt η v s) : HasDerivAt (fun r => (η r).2.2) v.2.2 s := by
  simpa using h.hasFDerivAt.snd.snd.hasDerivAt

/-- Every coordinate solution on an interval is the explicit trajectory. -/
theorem eqOn_trajectory {a b s₀ : ℝ} {η : ℝ → Extended}
    (hs₀ : s₀ ∈ Ioo a b)
    (hη : ∀ s ∈ Ioo a b, HasDerivAt η (coordinateField (η s)) s) :
    EqOn η (trajectory s₀ (η s₀)) (Ioo a b) := by
  have ht : EqOn (fun s => (η s).1)
      (fun s => (trajectory s₀ (η s₀) s).1) (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun s hs => (derivative_time (hη s hs)).differentiableAt.differentiableWithinAt)
      (fun s _ => (derivative_time (trajectory_hasDerivAt s₀ (η s₀) s)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_) hs₀ (by simp)
    exact (derivative_time (hη s hs)).deriv.trans (derivative_time (trajectory_hasDerivAt s₀ (η s₀) s)).deriv.symm
  have hx : EqOn (fun s => (η s).2.1) (fun _ => (η s₀).2.1) (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun s hs => (derivative_x (hη s hs)).differentiableAt.differentiableWithinAt)
      (fun s _ => (hasDerivAt_const s (η s₀).2.1).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_) hs₀ rfl
    exact (derivative_x (hη s hs)).deriv.trans (hasDerivAt_const s (η s₀).2.1).deriv.symm
  have hy : EqOn (fun s => (η s).2.2)
      (fun s => (trajectory s₀ (η s₀) s).2.2) (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun s hs => (derivative_y (hη s hs)).differentiableAt.differentiableWithinAt)
      (fun s _ => (derivative_y (trajectory_hasDerivAt s₀ (η s₀) s)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_) hs₀ (by simp)
    rw [(derivative_y (hη s hs)).deriv, (derivative_y (trajectory_hasDerivAt s₀ (η s₀) s)).deriv]
    change rate (η s).2.1 = rate (η s₀).2.1
    exact congrArg rate (hx hs)
  intro s hs
  exact Prod.ext (ht hs) (Prod.ext (hx hs) (hy hs))

set_option backward.isDefEq.respectTransparency false in
/-- A normalized raw field, with no continuity assumption. -/
def field : EvolutionField domain where
  toFun := fun z => coordinateField z.val
  time_component z := by
    have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, State))
      (x := z.val)).comp z (LowRegularity.domainVal_hasMFDerivAt z)
    have ht : HasMFDerivAt stateSpace.extendedModel 𝓘(ℝ, ℝ) domain.time z
        (ContinuousLinearMap.fst ℝ ℝ State) := by
      convert! h using 1
    rw [ht.mfderiv]
    rfl

/-- The explicit trajectory as a curve in the full admitted domain. -/
def admittedTrajectory (s₀ : ℝ) (z₀ : domain.Point) (s : ℝ) : domain.Point :=
  ⟨trajectory s₀ z₀.val s, Set.mem_univ _⟩

@[simp] theorem admittedTrajectory_initial (s₀ : ℝ) (z₀ : domain.Point) :
    admittedTrajectory s₀ z₀ s₀ = z₀ := by
  apply Subtype.ext
  exact trajectory_initial s₀ z₀.val

/-- The actual admitted trajectories are smooth in their time parameter. -/
theorem admittedTrajectory_contMDiff (s₀ : ℝ) (z₀ : domain.Point) :
    ContMDiff 𝓘(ℝ, ℝ) stateSpace.extendedModel ∞ (admittedTrajectory s₀ z₀) :=
  LowRegularity.admittedCurve_contMDiff (trajectory_contDiff s₀ z₀.val)

/-- The smooth admitted trajectory follows the discontinuous field. -/
theorem admittedTrajectory_derivative (s₀ : ℝ) (z₀ : domain.Point) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel (admittedTrajectory s₀ z₀) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field.toFun (admittedTrajectory s₀ z₀ s))) :=
  LowRegularity.admittedCurve_derivative (trajectory_hasDerivAt s₀ z₀.val s)

/-- Explicit global integral curves exist at every initial state. -/
theorem admittedTrajectory_isMIntegralCurve (s₀ : ℝ) (z₀ : domain.Point) :
    IsMIntegralCurve (admittedTrajectory s₀ z₀) field.toFun :=
  admittedTrajectory_derivative s₀ z₀

set_option backward.isDefEq.respectTransparency false in
private theorem integralCurve_coordinate_derivative {η : ℝ → domain.Point} {s : ℝ}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel η s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field.toFun (η s)))) :
    HasDerivAt (fun r => (η r).val) (coordinateField (η s).val) s := by
  have hcomp := (LowRegularity.domainVal_hasMFDerivAt (η s)).comp s h
  convert! hcomp.hasFDerivAt.hasDerivAt using 1
  change coordinateField (η s).val = (1 : ℝ) • coordinateField (η s).val
  simp

/-- A local integral curve agrees with the explicit global one near its initial time. -/
theorem local_integralCurve_eq_trajectory {η : ℝ → domain.Point} {s₀ : ℝ}
    (hη : IsMIntegralCurveAt η field.toFun s₀) :
    η =ᶠ[𝓝 s₀] admittedTrajectory s₀ (η s₀) := by
  have hd : ∀ᶠ s in 𝓝 s₀,
      HasDerivAt (fun r => (η r).val) (coordinateField (η s).val) s :=
    hη.mono fun _ hs => integralCurve_coordinate_derivative hs
  obtain ⟨a, b, hs₀, hab⟩ := hd.exists_Ioo_subset
  have he := eqOn_trajectory hs₀ (fun s hs => hab hs)
  filter_upwards [isOpen_Ioo.mem_nhds hs₀] with s hs
  apply Subtype.ext
  exact he hs

/-- Direct classical existence and uniqueness, without an ambient continuity certificate. -/
instance field_locallyWellPosed : field.LocallyWellPosed where
  exists_curve s₀ z₀ := ⟨admittedTrajectory s₀ z₀, admittedTrajectory_initial s₀ z₀,
    (admittedTrajectory_isMIntegralCurve s₀ z₀).isMIntegralCurveAt s₀,
    ((admittedTrajectory_contMDiff s₀ z₀).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) s₀⟩
  eq_near hη hξ h₀ _ _ := by
    have hη' := local_integralCurve_eq_trajectory hη
    have hξ' := local_integralCurve_eq_trajectory hξ
    rw [h₀] at hη'
    exact hη'.trans hξ'.symm

/-- A deterministic evolution model with genuinely discontinuous field. -/
def model : EvolutionModel := EvolutionModel.mk stateSpace domain field

/-- The certified model has the explicit trajectory for every physical time. -/
def globalMotion (z₀ : domain.Point) : model.Motion TimeInterval.all :=
  EvolutionModel.Motion.ofIntegralCurveOn (admittedTrajectory z₀.val.1 z₀)
    (fun s _ => (admittedTrajectory_derivative z₀.val.1 z₀ s).hasMFDerivWithinAt)
    (fun s _ => by change z₀.val.1 + (s - z₀.val.1) = s; ring)
    (fun s _ => ((admittedTrajectory_contMDiff z₀.val.1 z₀).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)) s)

@[simp] theorem globalMotion_initial (z₀ : domain.Point) :
    (globalMotion z₀).curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ :=
  admittedTrajectory_initial z₀.val.1 z₀

/-- The explicit global motion is the only one with the specified initial state. -/
theorem globalMotion_unique (z₀ : domain.Point) (η : model.Motion TimeInterval.all)
    (hη : η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀) : η = globalMotion z₀ := by
  apply η.eq_of_state_eq (globalMotion z₀) ⟨z₀.val.1, Set.mem_univ _⟩
  exact hη.trans (globalMotion_initial z₀).symm

set_option backward.isDefEq.respectTransparency false in
/-- No ambient continuity certificate can be supplied for this model's field. -/
theorem field_not_isContinuous : ¬ field.IsContinuous := by
  intro h
  have hc : Continuous (fun z : domain.Point => coordinateField z.val) :=
    contMDiff_zero_iff.mp ((LowRegularity.section_regular_iff _).mp
      (contMDiff_zero_iff.mpr h.continuous))
  have hi : Continuous (fun x : ℝ =>
      (⟨((0 : ℝ), (x, (0 : ℝ))), Set.mem_univ _⟩ : domain.Point)) := by fun_prop
  exact rate_not_continuous ((hc.comp hi).snd.snd)

/-- C¹ field regularity is impossible as well. -/
theorem field_not_isC1 : ¬ field.IsC1 := by
  intro h
  let := h
  exact field_not_isContinuous inferInstance

/-- Even at time one, the evolution need not depend continuously on its initial state. -/
theorem timeOne_not_continuous :
    ¬ Continuous (fun x : ℝ => trajectory 0 (0, (x, 0)) 1) := by
  intro h
  apply rate_not_continuous
  simpa [trajectory] using h.snd.snd

/-- Direct determinism is strictly weaker than requiring ambient field continuity. -/
theorem deterministic_not_continuous :
    ¬ model.field.IsContinuous ∧
      ∀ z₀ : domain.Point, ∃! η : model.Motion TimeInterval.all,
        η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ := by
  refine ⟨field_not_isContinuous, fun z₀ => ?_⟩
  exact ⟨globalMotion z₀, globalMotion_initial z₀,
    fun η hη => globalMotion_unique z₀ η hη⟩

end AOCM.DiscontinuousEvolution
