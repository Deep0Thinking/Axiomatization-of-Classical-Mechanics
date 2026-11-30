module

public import AOCM.Evolution.Continuation
public import AOCM.Evolution.Dissipation
public import AOCM.Evolution.FirstIntegral
public import AOCM.Evolution.Identification
public import AOCM.Evolution.MotionSpecification
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Common evolution interface checks

A one-dimensional scalar state tests evolution without a configuration manifold
or a second-order interpretation. Its explicit translations prove completeness
and conservation of the observable x − t. Further contracts check maximality,
identification of the law, and compact continuation on arbitrary state manifolds.
The scalar observable −x tests strict dissipation without a tangent-state
interpretation; conservation of x − t also shows that zero loss need not mean rest.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open AOCM

namespace AOCMTest.Evolution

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
example (a : ℝ) : (scalarMotion a).IsMaximal := by
  intro J η h
  exact le_antisymm le_top h.choose

-- The canonical maximal interval is all of ℝ for every scalar initial state.
example (z : scalarDomain.Point) :
    (EvolutionModel.MaximalMotion.interval scalarModel z).openSet = ⊤ :=
  scalarModel_isComplete z

example (a : ℝ) (t : TimeInterval.all.Point) :
    (scalarMotion a).stateHistory t = a + t.val := rfl

example (a : ℝ) :
    (scalarMotion a).curve ⟨0, Set.mem_univ _⟩ = ⟨(0, a), Set.mem_univ _⟩ := by
  apply Subtype.ext
  change (0, a + 0) = (0, a)
  simp

/-- This first-order state evolves; it is not merely a stationary example. -/
example (a : ℝ) :
    (scalarMotion a).stateHistory ⟨0, Set.mem_univ _⟩ ≠
      (scalarMotion a).stateHistory ⟨1, Set.mem_univ _⟩ := by
  change a + 0 ≠ a + 1
  simp

/-- The generic uniqueness theorem identifies the explicitly solved scalar motion. -/
example (a : ℝ) (η : scalarModel.Motion TimeInterval.all)
    (h : η.curve ⟨0, Set.mem_univ _⟩ = scalarCurve a 0) : η = scalarMotion a :=
  η.eq_of_state_eq (scalarMotion a) ⟨0, Set.mem_univ _⟩ h

/-- The state projection stays separate from the recorded clock. -/
example (t x : ℝ) : scalarDomain.state ⟨(t, x), Set.mem_univ _⟩ = x := rfl

/-- An initial state is attained at its own recorded time. -/
example (E : EvolutionModel) (z : E.domain.Point) :
    ∃ (I : TimeInterval) (η : E.Motion I) (t : I.Point),
      t.val = E.domain.time z ∧ η.curve t = z := by
  obtain ⟨I, η, t, ht⟩ := E.exists_motion_through z
  refine ⟨I, η, t, ?_, ht⟩
  exact (η.time_eq t).symm.trans (congrArg E.domain.time ht)

/-- A normalized solution is exactly a time lift of its state history. -/
example (E : EvolutionModel) (I : TimeInterval) (η : E.Motion I) (t : I.Point) :
    (η.timeStateHistory t).val = (t.val, η.stateHistory t) := η.curve_eq_time_state t

/-- Equal initial data determine the whole solution on a fixed interval. -/
example (E : EvolutionModel) (I : TimeInterval) (η ξ : E.Motion I)
    (t₀ : I.Point) (h : η.curve t₀ = ξ.curve t₀) : η = ξ :=
  η.eq_of_state_eq ξ t₀ h

/-- The scalar-state interface imposes no velocity or mass datum. -/
example (X : EvolutionField scalarDomain) [X.HasLocalExistence] (z : scalarDomain.Point) :
    ∃ (I : TimeInterval) (η : X.Motion I)
      (t : I.Point), η.curve t = z :=
  X.exists_motion_through z

-- The entire normalized motion family identifies the scalar law, not an individual orbit.
example (X : EvolutionField scalarDomain)
    (h : ∀ (I : TimeInterval)
      (η : ContMDiffMap 𝓘(ℝ, ℝ) scalarState.extendedModel I.Point scalarDomain.Point 1),
      scalarModel.IsMotion η ↔ X.IsMotion η) :
    scalarTranslation = X :=
  (EvolutionField.eq_iff_same_motions scalarTranslation X).mpr h

-- Uniqueness includes the maximal interval, not merely equality on an overlap.
example (E : EvolutionModel) (z : E.domain.Point) :
    ∃! p : (I : TimeInterval) × E.Motion I, p.2.HasInitialState z ∧ p.2.IsMaximal :=
  E.existsUnique_maximal_motion z

-- At a finite upper endpoint, a maximal trajectory cannot remain in any compact admitted set.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point,
      c < t.val → η.curve t ∈ K :=
  η.not_remain_compact_near_sup hη hI hK

-- The same continuation obstruction applies at a finite lower endpoint.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point,
      t.val < c → η.curve t ∈ K :=
  η.not_remain_compact_near_inf hη hI hK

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
example {I : TimeInterval} (η : scalarModel.Motion I) (s t : I.Point)
    (hst : s.val < t.val) :
    scalarDissipatingEnergy (η.curve s) ≠ scalarDissipatingEnergy (η.curve t) := by
  intro heq
  have hz := scalarModel.dissipation_zero_on_Icc_of_energy_eq
    scalarDissipatingEnergy (fun _ => (1 : ℝ)) scalarDissipatingEnergy_regular
    continuous_const scalarDissipatingEnergy_rate (fun _ => zero_le_one)
    η s t hst heq s le_rfl hst.le
  norm_num at hz

/-- Conserved energy and zero loss do not force a general state to remain fixed. -/
example (a : ℝ) (s t : TimeInterval.all.Point) (hst : s.val < t.val) :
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
-- No continuity, Lipschitz, or C¹ instance is available for the arbitrary field here.
example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D) :
    Γ.HasLocalExistence ↔ ∀ z : D.Point,
      ∃ (I : TimeInterval) (η : Γ.Motion I) (t : I.Point),
        t.val = D.time z ∧ η.curve t = z := by
  rw [Γ.hasLocalExistence_iff]
  constructor
  · intro h z
    obtain ⟨I, η, t, ht⟩ := h z
    exact ⟨I, η, t, (η.time_eq t).symm.trans (congrArg D.time ht), ht⟩
  · intro h z
    obtain ⟨I, η, t, _, ht⟩ := h z
    exact ⟨I, η, t, ht⟩

-- The converse uniqueness bridge must work for arbitrary C¹ solution germs,
-- rather than assuming their clock is already the ODE parameter.
example {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    (h : ∀ (I J : TimeInterval) (η : Γ.Motion I) (ξ : Γ.Motion J)
      (t : I.Point) (s : J.Point), η.curve t = ξ.curve s →
      I.extend η.curve =ᶠ[nhds t.val] J.extend ξ.curve)
    {s₀ : ℝ} {η ξ : ℝ → D.Point}
    (hη : IsMIntegralCurveAt η Γ.toFun s₀) (hξ : IsMIntegralCurveAt ξ Γ.toFun s₀)
    (he : η s₀ = ξ s₀)
    (hrη : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η s₀)
    (hrξ : ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 ξ s₀) :
    η =ᶠ[nhds s₀] ξ := by
  let : Γ.HasLocalUniqueness := Γ.hasLocalUniqueness_iff.mpr h
  exact Γ.local_integralCurve_unique hη hξ he hrη hrξ

-- The endpoint cutoff must lie in the actual motion interval, not merely below an upper bound.
example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, c.val < t.val → η.curve t ∉ K :=
  η.escapes_compact_near_sup hη hI hK

example (E : EvolutionModel) [E.field.HasUniformLocalExistence]
    (I : TimeInterval) (η : E.Motion I) (hη : η.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) (K : Set E.domain.Point) (hK : IsCompact K) :
    ∃ c : I.Point, ∀ t : I.Point, t.val < c.val → η.curve t ∉ K :=
  η.escapes_compact_near_inf hη hI hK

-- A model realization targets the certified model's own motion type and exact supplied lift.
example (E : EvolutionModel) (P : MotionSpecification E.stateSpace E.domain)
    (r : E.Realizes P) (I : TimeInterval) :
    ∃ e : P.Motion I ≃ E.Motion I, ∀ γ, (e γ).curve = P.lift γ.val :=
  ⟨EvolutionModel.Realizes.motionEquiv r I,
    fun γ => EvolutionModel.Realizes.motionEquiv_curve r γ⟩

end AOCMTest.Evolution
