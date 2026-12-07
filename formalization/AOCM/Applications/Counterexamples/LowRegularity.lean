/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Norton.Scalar
public import AOCM.Evolution.LocalMotion
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Deterministic evolution below local Lipschitz regularity

The triangular system `x' = 0`, `y' = sqrt |x|` has a continuous field and
explicit unique global motions, although its field is not locally Lipschitz
at the origin. It separates solvability from sufficient regularity criteria.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology NNReal
open Set Filter

namespace AOCM.LowRegularity

abbrev State := ℝ × ℝ
abbrev Extended := ℝ × State

/-- The state velocity of the triangular system. -/
def velocity (p : State) : State := (0, Norton.acceleration p.1)

/-- The coordinate field includes the unit physical clock. -/
def coordinateField (z : Extended) : Extended := (1, velocity z.2)

theorem velocity_continuous : Continuous velocity :=
  continuous_const.prodMk (Norton.acceleration_continuous.comp continuous_fst)

theorem coordinateField_continuous : Continuous coordinateField :=
  continuous_const.prodMk (velocity_continuous.comp continuous_snd)

/-- The exact global trajectory through `z₀` at parameter `s₀`. -/
def trajectory (s₀ : ℝ) (z₀ : Extended) (s : ℝ) : Extended :=
  (z₀.1 + (s - s₀), (z₀.2.1, z₀.2.2 + (s - s₀) * Norton.acceleration z₀.2.1))

@[simp] theorem trajectory_initial (s₀ : ℝ) (z₀ : Extended) :
    trajectory s₀ z₀ s₀ = z₀ := by simp [trajectory]

theorem trajectory_hasDerivAt (s₀ : ℝ) (z₀ : Extended) (s : ℝ) :
    HasDerivAt (trajectory s₀ z₀) (coordinateField (trajectory s₀ z₀ s)) s := by
  convert!
    (((hasDerivAt_id s).sub_const s₀).const_add z₀.1).prodMk
      ((hasDerivAt_const s z₀.2.1).prodMk
        ((((hasDerivAt_id s).sub_const s₀).mul_const
          (Norton.acceleration z₀.2.1)).const_add z₀.2.2)) using 1
  simp [trajectory, coordinateField, velocity]

theorem trajectory_contDiff (s₀ : ℝ) (z₀ : Extended) :
    ContDiff ℝ ∞ (trajectory s₀ z₀) := by
  unfold trajectory
  fun_prop

/-- The velocity fails every Lipschitz bound on a neighborhood of zero. -/
theorem velocity_not_locally_lipschitz : ¬ ∃ (ε : ℝ) (K : ℝ≥0),
    0 < ε ∧ LipschitzOnWith K velocity (Metric.ball (0 : State) ε) := by
  rintro ⟨ε, K, hε, hK⟩
  apply Norton.not_locally_lipschitz
  refine ⟨ε, K, hε, ?_⟩
  intro x hx y hy
  have hx' : (x, (0 : ℝ)) ∈ Metric.ball (0 : State) ε := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, abs_lt] using hx
  have hy' : (y, (0 : ℝ)) ∈ Metric.ball (0 : State) ε := by
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, abs_lt] using hy
  simpa [velocity, Prod.edist_eq] using hK hx' hy'

/-- Every point of the invariant axis fails every local Lipschitz bound.
Translation along that axis preserves both the velocity and distances. -/
theorem velocity_not_locally_lipschitz_at_axis (y₀ : ℝ) :
    ¬ ∃ (ε : ℝ) (K : ℝ≥0),
      0 < ε ∧ LipschitzOnWith K velocity (Metric.ball ((0 : ℝ), y₀) ε) := by
  rintro ⟨ε, K, hε, hK⟩
  apply velocity_not_locally_lipschitz
  refine ⟨ε, K, hε, ?_⟩
  intro x hx y hy
  have hx' : x + ((0 : ℝ), y₀) ∈ Metric.ball ((0 : ℝ), y₀) ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : y + ((0 : ℝ), y₀) ∈ Metric.ball ((0 : ℝ), y₀) ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  simpa [velocity] using hK hx' hy'

/-- Continuous differentiability would imply the Lipschitz property just excluded. -/
theorem velocity_not_contDiff : ¬ ContDiff ℝ 1 velocity := by
  intro h
  obtain ⟨K, U, hU, hK⟩ := (h.contDiffAt (x := (0 : State))).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact velocity_not_locally_lipschitz ⟨ε, K, hε, hK.mono hball⟩

/-- The clock-normalized coordinate field is not C¹ either. -/
theorem coordinateField_not_contDiff : ¬ ContDiff ℝ 1 coordinateField := by
  intro h
  have hi : ContDiff ℝ 1 (fun p : State => ((0 : ℝ), p)) :=
    contDiff_const.prodMk contDiff_id
  exact velocity_not_contDiff ((h.comp hi).snd)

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
    change Norton.acceleration (η s).2.1 = Norton.acceleration (η s₀).2.1
    exact congrArg Norton.acceleration (hx hs)
  intro s hs
  exact Prod.ext (ht hs) (Prod.ext (hx hs) (hy hs))

/-- Two ordinary scalar state coordinates, without a configuration interpretation. -/
abbrev stateSpace : StateManifold where
  ModelSpace := State
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  ChartSpace := State
  chartTopology := inferInstance
  model := 𝓘(ℝ, State)
  boundaryless := inferInstance
  Carrier := State
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance

/-- The triangular system admits every time and state. -/
abbrev domain : StateDomain stateSpace := ⟨⊤, ⟨(0 : Extended), Set.mem_univ _⟩⟩

private theorem subtype_chart_inverse (hne : Nonempty (⊤ : TopologicalSpace.Opens Extended)) :
    (Subtype.val ∘ ((OpenPartialHomeomorph.refl Extended).subtypeRestr hne).symm) = id := by
  funext y
  apply OpenPartialHomeomorph.subtypeRestr_symm_apply
  simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]

set_option backward.isDefEq.respectTransparency false in
/-- In these full Euclidean coordinates, section regularity is ordinary map regularity. -/
theorem section_regular_iff {n : ℕ∞ω} (f : domain.Point → Extended) :
    ContMDiff stateSpace.extendedModel stateSpace.extendedModel.tangent n
        (fun z => (⟨z, f z⟩ : TangentBundle stateSpace.extendedModel domain.Point)) ↔
      ContMDiff stateSpace.extendedModel 𝓘(ℝ, Extended) n f := by
  apply forall_congr'
  intro z
  rw [Bundle.contMDiffAt_section]
  have he : (fun w : domain.Point =>
      ((trivializationAt Extended (TangentSpace stateSpace.extendedModel) z)
        ⟨w, f w⟩).2) = f := by
    funext w
    simp [TangentBundle.trivializationAt_apply, domain, stateSpace,
      TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
    change (fderiv ℝ
      (Subtype.val ∘ ((OpenPartialHomeomorph.refl Extended).subtypeRestr _).symm) w.val)
        (f w) = f w
    rw [subtype_chart_inverse]
    simp
  rw [he]

set_option backward.isDefEq.respectTransparency false in
/-- The full-domain inclusion has the identity coordinate derivative. -/
theorem domainVal_hasMFDerivAt (z : domain.Point) :
    HasMFDerivAt stateSpace.extendedModel 𝓘(ℝ, Extended)
      (Subtype.val : domain.Point → Extended) z (ContinuousLinearMap.id ℝ Extended) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp [writtenInExtChartAt, domain, stateSpace,
    StateManifold.extendedModel, StateManifold.ExtendedSpace,
    TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
  convert! (hasFDerivAt_id (𝕜 := ℝ) z.val) using 1
  funext y
  apply OpenPartialHomeomorph.subtypeRestr_symm_apply
  simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]
  exact Set.mem_univ _

set_option backward.isDefEq.respectTransparency false in
/-- A genuinely continuous normalized field whose spatial velocity is not C¹. -/
def field : EvolutionField domain where
  toFun := fun z => coordinateField z.val
  time_component z := by
    have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, State))
      (x := z.val)).comp z (domainVal_hasMFDerivAt z)
    have ht : HasMFDerivAt stateSpace.extendedModel 𝓘(ℝ, ℝ) domain.time z
        (ContinuousLinearMap.fst ℝ ℝ State) := by
      convert! h using 1
    rw [ht.mfderiv]
    rfl

/-- Continuity is proved as an optional field property. -/
instance field_isContinuous : field.IsContinuous where
  continuous := ((section_regular_iff _).mpr
    (contMDiff_zero_iff.mpr
      (coordinateField_continuous.comp continuous_subtype_val))).continuous

/-- The coordinate trajectory as an admitted time–state curve. -/
def admittedTrajectory (s₀ : ℝ) (z₀ : domain.Point) (s : ℝ) : domain.Point :=
  ⟨trajectory s₀ z₀.val s, Set.mem_univ _⟩

@[simp] theorem admittedTrajectory_initial (s₀ : ℝ) (z₀ : domain.Point) :
    admittedTrajectory s₀ z₀ s₀ = z₀ := by
  apply Subtype.ext
  exact trajectory_initial s₀ z₀.val

set_option backward.isDefEq.respectTransparency false in
/-- A smooth coordinate curve remains smooth as a curve in the full admitted domain. -/
theorem admittedCurve_contMDiff {n : ℕ∞ω} {γ : ℝ → Extended}
    (hγ : ContDiff ℝ n γ) :
    ContMDiff 𝓘(ℝ, ℝ) stateSpace.extendedModel n
      (fun r => (⟨γ r, Set.mem_univ _⟩ : domain.Point)) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) stateSpace.extendedModel n γ := by
    change ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, State)) n γ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hγ.contMDiff
  intro t
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (fun r => (⟨γ r, Set.mem_univ _⟩ : domain.Point)) Set.univ t).mp (h t)

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate derivative lifts to the actual full-domain manifold derivative. -/
theorem admittedCurve_derivative {γ : ℝ → Extended} {v : Extended} {s : ℝ}
    (hγ : HasDerivAt γ v s) :
    HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel
      (fun r => (⟨γ r, Set.mem_univ _⟩ : domain.Point)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  refine ⟨hγ.continuousAt.codRestrict _, ?_⟩
  simp [writtenInExtChartAt, domain, stateSpace,
    StateManifold.extendedModel, StateManifold.ExtendedSpace,
    TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
  convert! hγ.hasFDerivAt using 1

/-- The explicit admitted trajectory follows the normalized field. -/
theorem admittedTrajectory_derivative (s₀ : ℝ) (z₀ : domain.Point) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel (admittedTrajectory s₀ z₀) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field.toFun (admittedTrajectory s₀ z₀ s))) := by
  exact admittedCurve_derivative (trajectory_hasDerivAt s₀ z₀.val s)

/-- Every admitted state has an explicitly supplied global integral curve. -/
theorem admittedTrajectory_isMIntegralCurve (s₀ : ℝ) (z₀ : domain.Point) :
    IsMIntegralCurve (admittedTrajectory s₀ z₀) field.toFun :=
  admittedTrajectory_derivative s₀ z₀

set_option backward.isDefEq.respectTransparency false in
private theorem integralCurve_coordinate_derivative {η : ℝ → domain.Point} {s : ℝ}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel η s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field.toFun (η s)))) :
    HasDerivAt (fun r => (η r).val) (coordinateField (η s).val) s := by
  have hcomp := (domainVal_hasMFDerivAt (η s)).comp s h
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

/-- Local well-posedness is proved directly, without a C¹ or Lipschitz assumption. -/
instance field_locallyWellPosed : field.LocallyWellPosed where
  exists_curve s₀ z₀ := ⟨admittedTrajectory s₀ z₀, admittedTrajectory_initial s₀ z₀,
    (admittedTrajectory_isMIntegralCurve s₀ z₀).isMIntegralCurveAt s₀,
    integralCurve_contMDiffAt_one field.continuous
      ((admittedTrajectory_isMIntegralCurve s₀ z₀).isMIntegralCurveAt s₀)⟩
  eq_near hη hξ h₀ _ _ := by
    have hη' := local_integralCurve_eq_trajectory hη
    have hξ' := local_integralCurve_eq_trajectory hξ
    rw [h₀] at hη'
    exact hη'.trans hξ'.symm

/-- Direct local existence and uniqueness certify the deterministic model. -/
def model : EvolutionModel := EvolutionModel.mk stateSpace domain field

instance model_locallyWellPosed : model.field.LocallyWellPosed := field_locallyWellPosed

set_option backward.isDefEq.respectTransparency false in
/-- The deterministic continuous model is genuinely outside the former C¹ class. -/
theorem field_not_isC1 : ¬ field.IsC1 := by
  intro h
  have hc := (section_regular_iff (fun z => coordinateField z.val)).mp h.regular
  have he : ContMDiff stateSpace.extendedModel 𝓘(ℝ, Extended) 1 coordinateField := by
    intro z
    exact contMDiffAt_subtype_iff.mp (hc ⟨z, Set.mem_univ _⟩)
  change ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, State)) 𝓘(ℝ, Extended) 1 coordinateField at he
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at he
  exact coordinateField_not_contDiff he.contDiff

/-- Every initial state lies on this motion defined for all physical times. -/
def globalMotion (z₀ : domain.Point) : model.Motion TimeInterval.all :=
  EvolutionModel.Motion.ofIntegralCurveOn (admittedTrajectory z₀.val.1 z₀)
    (fun s _ => (admittedTrajectory_derivative z₀.val.1 z₀ s).hasMFDerivWithinAt)
    (fun s _ => by change z₀.val.1 + (s - z₀.val.1) = s; ring)
    (fun s _ => integralCurve_contMDiffAt_one field.continuous
      ((admittedTrajectory_isMIntegralCurve z₀.val.1 z₀).isMIntegralCurveAt s))

@[simp] theorem globalMotion_initial (z₀ : domain.Point) :
    (globalMotion z₀).curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ :=
  admittedTrajectory_initial z₀.val.1 z₀

/-- No second global motion can share its initial state. -/
theorem globalMotion_unique (z₀ : domain.Point) (η : model.Motion TimeInterval.all)
    (hη : η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀) : η = globalMotion z₀ := by
  apply η.eq_of_state_eq (globalMotion z₀) ⟨z₀.val.1, Set.mem_univ _⟩
  exact hη.trans (globalMotion_initial z₀).symm

/-- A concrete member of the weaker class has unique global motions and is not C¹. -/
theorem continuous_wellPosed_not_isC1 :
    field.LocallyWellPosed ∧ ¬ field.IsC1 ∧
      ∀ z₀ : domain.Point, ∃! η : model.Motion TimeInterval.all,
        η.curve ⟨z₀.val.1, Set.mem_univ _⟩ = z₀ := by
  refine ⟨inferInstance, field_not_isC1, fun z₀ => ?_⟩
  exact ⟨globalMotion z₀, globalMotion_initial z₀,
    fun η hη => globalMotion_unique z₀ η hη⟩

end AOCM.LowRegularity
