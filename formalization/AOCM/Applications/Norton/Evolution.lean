/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.LowRegularity

/-!
# Norton evolution fails the deterministic-model axiom

The state coordinates are position and velocity on the full scalar tangent
coordinate space. The clock-normalized equation is `(1, v, sqrt |q|)`.
The existing delayed solutions give actual global motions of the raw field.
Their separation arbitrarily near the initial time disproves local uniqueness,
so this field cannot be the law of a deterministic evolution model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace AOCM.Norton

/-- Scalar position–velocity coordinates with their usual smooth state geometry. -/
abbrev stateSpace := LowRegularity.stateSpace

/-- Every scalar time–position–velocity triple is admitted. -/
abbrev domain := LowRegularity.domain

/-- The normalized scalar Newton equation, including its kinematic component. -/
def coordinateField (z : LowRegularity.Extended) : LowRegularity.Extended :=
  (1, z.2.2, acceleration z.2.1)

theorem coordinateField_continuous : Continuous coordinateField :=
  continuous_const.prodMk
    (continuous_snd.snd.prodMk (acceleration_continuous.comp continuous_snd.fst))

set_option backward.isDefEq.respectTransparency false in
/-- Norton's equation is a normalized raw field. -/
def evolutionField : EvolutionField domain where
  toFun := fun z => coordinateField z.val
  time_component z := by
    have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, LowRegularity.State))
      (x := z.val)).comp z (LowRegularity.domainVal_hasMFDerivAt z)
    have ht : HasMFDerivAt stateSpace.extendedModel 𝓘(ℝ, ℝ) domain.time z
        (ContinuousLinearMap.fst ℝ ℝ LowRegularity.State) := by
      convert! h using 1
    rw [ht.mfderiv]
    rfl

/-- The raw Norton field is continuous, although its local uniqueness fails. -/
instance evolutionField_isContinuous : evolutionField.IsContinuous where
  continuous := ((LowRegularity.section_regular_iff _).mpr
    (contMDiff_zero_iff.mpr
      (coordinateField_continuous.comp continuous_subtype_val))).continuous

/-- Regard a coordinate trajectory as an admitted trajectory on the full domain. -/
def admittedPoint (η : ℝ → LowRegularity.Extended) (t : ℝ) : domain.Point :=
  ⟨η t, Set.mem_univ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem admit_hasMFDerivAt {η : ℝ → LowRegularity.Extended} {t : ℝ}
    (hη : HasDerivAt η (coordinateField (η t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) stateSpace.extendedModel (admittedPoint η) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (evolutionField.toFun (admittedPoint η t))) := by
  exact LowRegularity.admittedCurve_derivative hη

/-- The time lift of a delayed history and its actual first derivative. -/
def delayedState (T t : ℝ) : LowRegularity.Extended :=
  (t, delayed T t, deriv (delayed T) t)

theorem delayedState_hasDerivAt (T t : ℝ) :
    HasDerivAt (delayedState T) (coordinateField (delayedState T t)) t := by
  have hv : HasDerivAt (deriv (delayed T)) (acceleration (delayed T t)) t := by
    rw [← delayed_equation T t, deriv_deriv_delayed]
    exact hasDerivAt_deriv_delayed T t
  convert! (hasDerivAt_id t).prodMk ((hasDerivAt_delayed T t).prodMk hv) using 1
  simp [coordinateField, delayedState, deriv_delayed]

/-- Every waiting-time solution is an integral curve of the actual admitted field. -/
theorem delayedState_isMIntegralCurve (T : ℝ) :
    IsMIntegralCurve (admittedPoint (delayedState T)) evolutionField.toFun :=
  fun t => admit_hasMFDerivAt (delayedState_hasDerivAt T t)

/-- Every delayed scalar solution yields a global normalized evolution motion. -/
def delayedMotion (T : ℝ) : evolutionField.Motion TimeInterval.all :=
  EvolutionField.Motion.ofIntegralCurveOn (admittedPoint (delayedState T))
    (fun t _ => by exact (admit_hasMFDerivAt (delayedState_hasDerivAt T t)).hasMFDerivWithinAt)
    (fun _ _ => rfl)
    (fun t _ => integralCurve_contMDiffAt_one evolutionField.continuous
      ((delayedState_isMIntegralCurve T).isMIntegralCurveAt t))

/-- The stationary trajectory, with its physical clock still advancing. -/
def restState (t : ℝ) : LowRegularity.Extended := (t, 0, 0)

theorem restState_hasDerivAt (t : ℝ) :
    HasDerivAt restState (coordinateField (restState t)) t := by
  convert! (hasDerivAt_id t).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))) using 1
  simp [coordinateField, restState, acceleration]

/-- Rest is also an actual global motion of the same raw field. -/
def restMotion : evolutionField.Motion TimeInterval.all :=
  EvolutionField.Motion.ofIntegralCurveOn (admittedPoint restState)
    (fun t _ => by exact (admit_hasMFDerivAt (restState_hasDerivAt t)).hasMFDerivWithinAt)
    (fun _ _ => rfl)
    (fun t _ => integralCurve_contMDiffAt_one evolutionField.continuous
      ((show IsMIntegralCurve (admittedPoint restState) evolutionField.toFun from
        by exact fun s => admit_hasMFDerivAt (restState_hasDerivAt s)).isMIntegralCurveAt t))

/-- All nonnegative waiting times have the same zero position and velocity at time zero. -/
theorem delayedState_initial (T : ℝ) (hT : 0 ≤ T) :
    admittedPoint (delayedState T) 0 = admittedPoint restState 0 := by
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext (delayed_initial T hT).1 (delayed_initial T hT).2)

/-- The bundled motions have the same actual initial state as the stationary motion. -/
theorem delayedMotion_initial (T : ℝ) (hT : 0 ≤ T) :
    (delayedMotion T).curve ⟨0, Set.mem_univ _⟩ =
      restMotion.curve ⟨0, Set.mem_univ _⟩ := delayedState_initial T hT

/-- Distinct waiting times remain distinct after bundling their evolution motions. -/
theorem delayedMotion_ne {S T : ℝ} (hST : S < T) : delayedMotion S ≠ delayedMotion T := by
  intro h
  apply distinct_delays hST
  funext t
  exact congrArg (fun η : evolutionField.Motion TimeInterval.all =>
    (η.curve ⟨t, Set.mem_univ _⟩).val.2.1) h

/-- Two distinct global classical motions of the raw field share their initial state. -/
theorem evolutionField_nonunique :
    ∃ η ξ : evolutionField.Motion TimeInterval.all,
      η ≠ ξ ∧ η.curve ⟨0, Set.mem_univ _⟩ = ξ.curve ⟨0, Set.mem_univ _⟩ := by
  exact ⟨delayedMotion 0, delayedMotion 1, delayedMotion_ne (by norm_num),
    (delayedMotion_initial 0 le_rfl).trans (delayedMotion_initial 1 (by norm_num)).symm⟩

/-- The two delayed trajectories disagree in every open neighborhood of the initial time. -/
theorem delayedState_not_eventuallyEq :
    ¬ admittedPoint (delayedState 0) =ᶠ[𝓝 0] admittedPoint (delayedState 1) := by
  intro h
  obtain ⟨I, hI, hopen, hzero⟩ := mem_nhds_iff.mp h
  obtain ⟨t, ht, hne⟩ := exists_delayed_ne_of_isOpen I hopen hzero
  exact hne (congrArg (fun z : domain.Point => z.val.2.1) (hI ht))

/-- Norton's continuous raw field fails the classical local-uniqueness axiom. -/
theorem evolutionField_not_hasLocalUniqueness : ¬ evolutionField.HasLocalUniqueness := by
  intro h
  let := h
  apply delayedState_not_eventuallyEq
  exact evolutionField.local_integralCurve_unique
    ((delayedState_isMIntegralCurve 0).isMIntegralCurveAt 0)
    ((delayedState_isMIntegralCurve 1).isMIntegralCurveAt 0)
    ((delayedState_initial 0 le_rfl).trans ((delayedState_initial 1 (by norm_num)).symm))
    (integralCurve_contMDiffAt_one evolutionField.continuous
      ((delayedState_isMIntegralCurve 0).isMIntegralCurveAt 0))
    (integralCurve_contMDiffAt_one evolutionField.continuous
      ((delayedState_isMIntegralCurve 1).isMIntegralCurveAt 0))

/-- No deterministic model on this state space can have the Norton domain and field. -/
theorem no_model_with_evolutionField :
    ¬ ∃ E : EvolutionModelOn stateSpace,
      E.domain = domain ∧ HEq E.field evolutionField := by
  rintro ⟨⟨D, Γ, hE, hU⟩, rfl, hΓ⟩
  cases hΓ
  exact evolutionField_not_hasLocalUniqueness hU

/-- In particular, this continuous field does not satisfy the C¹ sufficient criterion. -/
theorem evolutionField_not_isC1 : ¬ evolutionField.IsC1 := by
  intro h
  let := h
  exact evolutionField_not_hasLocalUniqueness inferInstance

end AOCM.Norton
