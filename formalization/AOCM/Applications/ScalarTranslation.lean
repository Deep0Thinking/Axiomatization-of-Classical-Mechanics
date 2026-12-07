/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.Continuation
public import AOCM.Evolution.Dissipation
public import AOCM.Evolution.FirstIntegral
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Scalar translation on an ordinary state manifold

The complete trajectories x(t) = a + t need no configuration or velocity
interpretation. The conserved observable x − t coexists with changing state;
the observable −x has strict unit loss without a lower energy bound.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

open AOCM

namespace AOCM.ScalarTranslation

/-- A scalar state with its ordinary smooth structure. -/
def scalarState : StateManifold where
  ModelSpace := ℝ
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  ChartSpace := ℝ
  chartTopology := inferInstance
  model := 𝓘(ℝ, ℝ)
  boundaryless := inferInstance
  Carrier := ℝ
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance

/-- Every time and scalar value is admitted. -/
def scalarDomain : StateDomain scalarState := ⟨⊤, ⟨((0 : ℝ), (0 : ℝ)), Set.mem_univ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem scalarTranslation_regular :
    ContMDiff scalarState.extendedModel scalarState.extendedModel.tangent 1
      (fun z : scalarDomain.Point =>
        (⟨z, ((1 : ℝ), (1 : ℝ))⟩ :
          TangentBundle scalarState.extendedModel scalarDomain.Point)) := by
  intro z
  rw [Bundle.contMDiffAt_section]
  have h : ContMDiffAt scalarState.extendedModel 𝓘(ℝ, ℝ × ℝ) 1
      (fun _ : scalarDomain.Point => ((1 : ℝ), (1 : ℝ))) z := contMDiffAt_const
  convert! h using 1
  funext w
  simp [TangentBundle.trivializationAt_apply, scalarDomain, scalarState,
    TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
  have hi (hne : Nonempty (⊤ : TopologicalSpace.Opens (ℝ × ℝ))) :
      (Subtype.val ∘ ((OpenPartialHomeomorph.refl (ℝ × ℝ)).subtypeRestr hne).symm) =
        id := by
    funext y
    apply OpenPartialHomeomorph.subtypeRestr_symm_apply
    simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]
  change (fderiv ℝ
    (Subtype.val ∘ ((OpenPartialHomeomorph.refl (ℝ × ℝ)).subtypeRestr _).symm) w.val)
      (1, 1) = (1, 1)
  rw [hi]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem scalarTime_derivative (z : scalarDomain.Point) :
    HasMFDerivAt scalarState.extendedModel 𝓘(ℝ, ℝ) scalarDomain.time z
      (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  refine ⟨(scalarDomain.time_smooth.continuous).continuousAt, ?_⟩
  simp [writtenInExtChartAt, StateDomain.time, scalarDomain, scalarState,
    StateManifold.extendedModel, StateManifold.ExtendedSpace,
    TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
  convert! (show HasFDerivAt (@Prod.fst ℝ ℝ)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) z.val from hasFDerivAt_fst) using 1
  funext y
  apply congrArg Prod.fst
  apply OpenPartialHomeomorph.subtypeRestr_symm_apply
  simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]
  exact Set.mem_univ _

/-- A genuine first-order translation law, with no position–velocity interpretation. -/
def scalarTranslation : EvolutionField scalarDomain where
  toFun := fun _ => ((1 : ℝ), (1 : ℝ))
  time_component z := by rw [(scalarTime_derivative z).mfderiv]; rfl

/-- The translation example remains in the regular sufficient subclass. -/
instance scalarTranslation_isC1 : scalarTranslation.IsC1 := ⟨scalarTranslation_regular⟩

/-- The scalar system stores its clock and one ordinary scalar state. -/
abbrev scalarModel : EvolutionModel :=
  EvolutionModel.mk scalarState scalarDomain scalarTranslation

/-- The scalar translation trajectory, retaining the recorded physical time. -/
def scalarCurve (a : ℝ) (t : ℝ) : scalarDomain.Point := ⟨(t, a + t), Set.mem_univ _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem scalarCurve_derivative (a t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) scalarState.extendedModel (scalarCurve a) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (1 : ℝ))) := by
  refine ⟨(continuous_id.prodMk (continuous_const.add continuous_id)).subtype_mk _
    |>.continuousAt, ?_⟩
  simp [writtenInExtChartAt, scalarCurve, scalarDomain, scalarState,
    StateManifold.extendedModel, StateManifold.ExtendedSpace,
    TopologicalSpace.Opens.chartAt_eq, prodChartedSpace_chartAt, mfld_simps]
  change HasFDerivAt (fun r : ℝ => (r, a + r))
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (1 : ℝ))) t
  have hd : (1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), (1 : ℝ)) =
      (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ) := by
    apply ContinuousLinearMap.ext
    intro r
    change (r • ((1 : ℝ), (1 : ℝ))) = (r, r)
    simp
  rw [hd]
  exact (hasFDerivAt_id (𝕜 := ℝ) t).prodMk ((hasFDerivAt_id (𝕜 := ℝ) t).const_add a)

/-- The explicitly constructed motion exists at all real times. -/
def scalarMotion (a : ℝ) : scalarModel.Motion TimeInterval.all :=
  EvolutionModel.Motion.ofIntegralCurveOn (scalarCurve a)
    (fun t _ => by exact (scalarCurve_derivative a t).hasMFDerivWithinAt) (fun _ _ => rfl)
    (fun t _ => integralCurve_contMDiffAt_one scalarTranslation.continuous
      (show IsMIntegralCurveAt (scalarCurve a) scalarTranslation.toFun t from
        by exact Filter.Eventually.of_forall (scalarCurve_derivative a)))

/-- Read the scalar state as a real number, keeping its abstract carrier out of arithmetic. -/
def scalarValue (z : scalarDomain.Point) : ℝ := z.val.2

/-- The integration constant x − t supplies a global motion through any admitted state. -/
theorem scalarMotion_through (z : scalarDomain.Point) :
    (scalarMotion (scalarValue z - z.val.1)).HasInitialState z := by
  refine ⟨⟨z.val.1, Set.mem_univ _⟩, ?_⟩
  apply Subtype.ext
  change (z.val.1, scalarValue z - z.val.1 + z.val.1) =
    (z.val.1, scalarValue z)
  apply Prod.ext
  · rfl
  · dsimp
    ring

/-- Completeness follows from the explicit solutions, without any mechanical model. -/
theorem scalarModel_isComplete : scalarModel.IsComplete := by
  apply scalarModel.isComplete_iff_global_motions.mpr
  intro z
  exact ⟨scalarMotion (scalarValue z - z.val.1), scalarMotion_through z⟩

/-- A time-dependent observable may be conserved even when the state itself changes. -/
def scalarInvariant (z : scalarDomain.Point) : ℝ := scalarValue z - z.val.1

private theorem scalarInvariant_regular :
    ContMDiff scalarState.extendedModel 𝓘(ℝ, ℝ) 1 scalarInvariant := by
  have hx : ContMDiff scalarState.extendedModel 𝓘(ℝ, ℝ) ∞ scalarValue :=
    scalarDomain.state_smooth
  exact (hx.sub scalarDomain.time_smooth).of_le (by norm_num)

/-- The all-motion characterization proves an actual invariant of the scalar system. -/
theorem scalarInvariant_isFirstIntegral : scalarModel.IsFirstIntegral scalarInvariant := by
  apply (scalarModel.firstIntegral_iff_constant_on_motions
    scalarInvariant scalarInvariant_regular).mpr
  intro I η s t
  let z := η.curve s
  let a := scalarValue z - z.val.1
  have hη : η.HasInitialState z := ⟨s, rfl⟩
  have hglobal : (scalarMotion a).HasInitialState z := scalarMotion_through z
  have hvalue (r : I.Point) : scalarInvariant (η.curve r) = a := by
    have hr := η.state_eq_on_overlap (scalarMotion a) hη hglobal
      r.val r.property (Set.mem_univ _)
    rw [hr]
    change a + r.val - r.val = a
    ring
  exact (hvalue s).trans (hvalue t).symm

-- Its explicit global solutions are maximal on the whole real line.
theorem scalarMotion_isMaximal (a : ℝ) : (scalarMotion a).IsMaximal := by
  intro J η h
  exact le_antisymm le_top h.choose

-- The canonical maximal interval is all of ℝ for every scalar initial state.
theorem scalarModel_maximalInterval (z : scalarDomain.Point) :
    (EvolutionModel.MaximalMotion.interval scalarModel z).openSet = ⊤ :=
  scalarModel_isComplete z

theorem scalarMotion_stateHistory (a : ℝ) (t : TimeInterval.all.Point) :
    (scalarMotion a).stateHistory t = a + t.val := rfl

theorem scalarMotion_initialValue (a : ℝ) :
    (scalarMotion a).curve ⟨0, Set.mem_univ _⟩ = ⟨(0, a), Set.mem_univ _⟩ := by
  apply Subtype.ext
  change (0, a + 0) = (0, a)
  simp

/-- This first-order state evolves; it is not merely a stationary example. -/
theorem scalarMotion_nonstationary (a : ℝ) :
    (scalarMotion a).stateHistory ⟨0, Set.mem_univ _⟩ ≠
      (scalarMotion a).stateHistory ⟨1, Set.mem_univ _⟩ := by
  change a + 0 ≠ a + 1
  simp

/-- The generic uniqueness theorem identifies the explicitly solved scalar motion. -/
theorem scalarMotion_unique (a : ℝ) (η : scalarModel.Motion TimeInterval.all)
    (h : η.curve ⟨0, Set.mem_univ _⟩ = scalarCurve a 0) : η = scalarMotion a :=
  η.eq_of_state_eq (scalarMotion a) ⟨0, Set.mem_univ _⟩ h

/-- The state projection stays separate from the recorded clock. -/
theorem scalarDomain_state (t x : ℝ) : scalarDomain.state ⟨(t, x), Set.mem_univ _⟩ = x := rfl

/-- A strictly decreasing state observable on the actual scalar-state system.
It has no lower bound; boundedness is not a hypothesis of the dissipation result. -/
def scalarDissipatingEnergy (z : scalarDomain.Point) : ℝ := -scalarValue z

private theorem scalarDissipatingEnergy_regular :
    ContMDiff scalarState.extendedModel 𝓘(ℝ, ℝ) 1 scalarDissipatingEnergy := by
  have hx : ContMDiff scalarState.extendedModel 𝓘(ℝ, ℝ) ∞ scalarValue :=
    scalarDomain.state_smooth
  exact hx.neg.of_le (by norm_num)

set_option backward.isDefEq.respectTransparency false in
private theorem scalarDissipatingEnergy_rate (z : scalarDomain.Point) :
    scalarModel.observableRate scalarDissipatingEnergy z = -(1 : ℝ) := by
  have hx : MDifferentiableAt scalarState.extendedModel 𝓘(ℝ, ℝ) scalarValue z :=
    scalarDomain.state_smooth.mdifferentiable (by norm_num) z
  have ht := scalarDomain.time_smooth.mdifferentiable (by norm_num) z
  have hi := scalarInvariant_isFirstIntegral.2 z
  change (mfderiv scalarState.extendedModel 𝓘(ℝ, ℝ)
    (scalarValue - scalarDomain.time) z (scalarTranslation.toFun z) : ℝ) = 0 at hi
  rw [mfderiv_sub hx ht] at hi
  have hrate : (mfderiv scalarState.extendedModel 𝓘(ℝ, ℝ) scalarValue z
      (scalarTranslation.toFun z) : ℝ) = (1 : ℝ) := by
    have heq := sub_eq_zero.mp hi
    exact heq.trans (scalarTranslation.time_component z)
  change (mfderiv scalarState.extendedModel 𝓘(ℝ, ℝ) (-scalarValue) z
    (scalarTranslation.toFun z) : ℝ) = -(1 : ℝ)
  rw [mfderiv_neg]
  change -(mfderiv scalarState.extendedModel 𝓘(ℝ, ℝ) scalarValue z
    (scalarTranslation.toFun z) : ℝ) = -(1 : ℝ)
  rw [hrate]

/-- Strict positive loss forbids energy return for every scalar-state motion,
without a tangent-state representation or a lower energy bound. -/
theorem scalarDissipatingEnergy_ne_of_lt {I : TimeInterval} (η : scalarModel.Motion I) (s t : I.Point)
    (hst : s.val < t.val) :
    scalarDissipatingEnergy (η.curve s) ≠ scalarDissipatingEnergy (η.curve t) := by
  intro heq
  have hz := scalarModel.dissipation_zero_on_Icc_of_energy_eq
    scalarDissipatingEnergy (fun _ => (1 : ℝ)) scalarDissipatingEnergy_regular
    continuous_const scalarDissipatingEnergy_rate (fun _ => zero_le_one)
    η s t hst heq s le_rfl hst.le
  norm_num at hz

/-- Conserved energy and zero loss do not force a general state to remain fixed. -/
theorem scalarInvariant_constant_while_state_changes (a : ℝ) (s t : TimeInterval.all.Point) (hst : s.val < t.val) :
    scalarInvariant ((scalarMotion a).curve s) =
      scalarInvariant ((scalarMotion a).curve t) ∧
      (scalarMotion a).stateHistory s ≠ (scalarMotion a).stateHistory t := by
  constructor
  · exact (scalarModel.firstIntegral_iff_constant_on_motions
      scalarInvariant scalarInvariant_regular).mp scalarInvariant_isFirstIntegral
      TimeInterval.all (scalarMotion a) s t
  · change a + s.val ≠ a + t.val
    exact ne_of_lt (by linarith)

-- The direct existence certificate and the paper's normalized-motion condition are equivalent.

end AOCM.ScalarTranslation
