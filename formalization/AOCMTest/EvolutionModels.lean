module

public import AOCM.Constraints.EvolutionModel
public import AOCM.Dynamics.EvolutionResults
public import AOCM.Examples.CaldirolaKanaiLagrangian
public import AOCM.Examples.QuadraticDragPendulum
public import AOCM.Examples.VariationalRegular
public import AOCM.Lagrangian.Model

/-!
# Independent contracts for models and common evolution

Arbitrary common state motions reconstruct configuration histories satisfying
the original physical or variational equations. Concrete damped examples check
that the adapters retain their motion and energy laws. Regularity of a
Lagrangian is sufficient; hyperregularity and smooth applied forces are not
added to the existing hypotheses.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.EvolutionModels

open AOCM

-- The preferred model name supports ordinary construction and dependent projections.
example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (g : MassMetric Q)
    (connection : ReferenceConnection Q) (F : GeneralizedForceLaw D) :
    (NewtonianModel.mk Q D g connection F).force = F := rfl

-- Every state motion has exactly one history satisfying the supplied Newton equation.
example (P : NewtonianModel) (I : TimeInterval) (η : P.toEvolutionModel.Motion I) :
    ∃! γ : {γ : AdmissibleHistory P.domain I //
      ∀ t, P.massMetric.flat (γ.history t) (P.connection.acceleration γ.history t) =
        P.force.toFun (γ.stateHistory t)},
      ∀ t, η.curve t = γ.val.stateHistory t := by
  let e := P.motionEquiv I
  refine ⟨e.symm η, ?_, ?_⟩
  · intro t
    exact (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.curve t)
      (e.apply_symm_apply η).symm).trans
        (DFunLike.congr_fun (P.motionEquiv_curve (e.symm η)) t)
  · intro γ hγ
    apply e.injective
    apply EvolutionModel.Motion.ext
    intro t
    exact (DFunLike.congr_fun (P.motionEquiv_curve γ) t).trans ((hγ t).symm.trans
      (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.curve t)
        (e.apply_symm_apply η).symm))

-- Stationarity is the native criterion even before an invertible Hessian is supplied.
example (P : LagrangianModel) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.IsMotion γ ↔ P.lagrangian.IsStationary γ := Iff.rfl

-- Regularity determines the field from pointwise equations before any motion is selected.
-- This contract requires no assumption equating its motion family with stationary histories.
-- The dependent tangent-bundle topology needs the same instance budget as the dynamics module.
set_option synthInstance.maxHeartbeats 400000 in
example {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)
    (hL : L.IsRegular) :
    ∃! Γ : SecondOrderField D,
      ContMDiff (M := D.Point) (M' := TangentBundle Q.evolutionModel D.Point)
        Q.evolutionModel Q.evolutionModel.tangent ∞
        (fun z : D.Point => (⟨z, Γ.toFun z⟩ : TangentBundle Q.evolutionModel D.Point)) ∧
      ∀ (φ : ConfigurationChart Q) (z : D.Point),
        D.configuration z ∈ φ.chart.source → ∀ i : Fin Q.dim,
          fderiv ℝ (L.partialV φ i) (φ.stateChart D z)
            (φ.stateDerivative z (Γ.toFun z)) = L.partialX φ i (φ.stateChart D z) :=
  L.existsUnique_coordinate_dynamics hL

-- Regularity alone gives unique stationary reconstruction of an arbitrary state motion.
example (P : LagrangianModel) (hP : P.IsRegular) (I : TimeInterval)
    (η : (P.toEvolutionModel hP).Motion I) :
    ∃! γ : {γ : AdmissibleHistory P.domain I // P.lagrangian.IsStationary γ},
      ∀ t, η.curve t = γ.val.stateHistory t := by
  let e := P.motionEquiv hP I
  refine ⟨e.symm η, ?_, ?_⟩
  · intro t
    exact (congrArg (fun ξ : (P.toEvolutionModel hP).Motion I => ξ.curve t)
      (e.apply_symm_apply η).symm).trans
        (DFunLike.congr_fun (P.motionEquiv_curve hP (e.symm η)) t)
  · intro γ hγ
    apply e.injective
    apply EvolutionModel.Motion.ext
    intro t
    exact (DFunLike.congr_fun (P.motionEquiv_curve hP γ) t).trans ((hγ t).symm.trans
      (congrArg (fun ξ : (P.toEvolutionModel hP).Motion I => ξ.curve t)
        (e.apply_symm_apply η).symm))

-- The constrained equivalence preserves the original ideal-reaction criterion at C¹ regularity.
example (C : HolonomicNewtonianModel 1) (I : TimeInterval)
    (η : C.toEvolutionModel.Motion I) :
    ∃! γ : {γ : AdmissibleHistory C.domain I // C.IsIdealMotion γ},
      ∀ t, η.curve t = γ.val.stateHistory t := by
  let e := C.motionEquiv I
  refine ⟨e.symm η, ?_, ?_⟩
  · intro t
    exact (congrArg (fun ξ : C.toEvolutionModel.Motion I => ξ.curve t)
      (e.apply_symm_apply η).symm).trans
        (DFunLike.congr_fun (C.motionEquiv_curve (e.symm η)) t)
  · intro γ hγ
    apply e.injective
    apply EvolutionModel.Motion.ext
    intro t
    exact (DFunLike.congr_fun (C.motionEquiv_curve γ) t).trans ((hγ t).symm.trans
      (congrArg (fun ξ : C.toEvolutionModel.Motion I => ξ.curve t)
        (e.apply_symm_apply η).symm))

-- The input is an arbitrary state trajectory, not an assumed configuration lift.
example (P : NewtonianModel) {I : TimeInterval} (η : P.toEvolutionModel.Motion I) :
    ∃ γ : AdmissibleHistory P.domain I,
      (∀ t, η.curve t = γ.stateHistory t) ∧
      ∀ t, P.massMetric.flat (γ.history t) (P.connection.acceleration γ.history t) =
        P.force.toFun (γ.stateHistory t) := by
  let e := P.toEvolutionModel.configurationMotionEquiv P.configuration rfl
    P.toEvolutionModel_isSecondOrder I
  let γ := P.toEvolutionModel.configurationMotionOfStateMotion P.configuration rfl
    P.toEvolutionModel_isSecondOrder η
  refine ⟨γ.admissibleHistory, ?_, (P.isMotion_iff_Newton _).mp γ.equation⟩
  intro t
  exact (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.curve t)
    (e.apply_symm_apply η)).symm

-- Common evolution and its second-order proof supply maximal Newtonian motion.
example (P : NewtonianModel) (z₀ : P.domain.Point) :
    ∃ (I : TimeInterval)
      (γ : P.toEvolutionModel.ConfigurationMotion P.configuration rfl
        P.toEvolutionModel_isSecondOrder I),
      γ.HasInitialState z₀ ∧ γ.IsMaximal ∧ ∀ t : I.Point,
        P.massMetric.flat (γ.admissibleHistory.history t)
          (P.connection.acceleration γ.admissibleHistory.history t) =
            P.force.toFun (γ.admissibleHistory.stateHistory t) := by
  let E := P.toEvolutionModel
  let γ := E.maximalConfigurationMotion P.configuration rfl P.toEvolutionModel_isSecondOrder z₀
  exact ⟨E.maximalConfigurationInterval P.configuration rfl P.toEvolutionModel_isSecondOrder z₀,
    γ, E.maximalConfigurationMotion_hasInitialState P.configuration rfl
      P.toEvolutionModel_isSecondOrder z₀,
    E.maximalConfigurationMotion_isMaximal P.configuration rfl
      P.toEvolutionModel_isSecondOrder z₀,
    (P.isMotion_iff_Newton _).mp γ.equation⟩

-- Only the supplied Lagrangian's velocity Hessian is required to be invertible.
example (P : LagrangianModel) (hP : P.IsRegular) {I : TimeInterval}
    (η : (P.toEvolutionModel hP).Motion I) :
    ∃ γ : AdmissibleHistory P.domain I,
      (∀ t, η.curve t = γ.stateHistory t) ∧ P.lagrangian.IsStationary γ := by
  let e := (P.toEvolutionModel hP).configurationMotionEquiv P.configuration rfl
    (P.toEvolutionModel_isSecondOrder hP) I
  let γ := (P.toEvolutionModel hP).configurationMotionOfStateMotion P.configuration rfl
    (P.toEvolutionModel_isSecondOrder hP) η
  refine ⟨γ.admissibleHistory, ?_,
    (P.lagrangian.dynamics_stationary hP _).mp γ.equation⟩
  intro t
  exact (congrArg (fun ξ : (P.toEvolutionModel hP).Motion I => ξ.curve t)
    (e.apply_symm_apply η)).symm

-- C¹ applied forces suffice, including the reverse reconstruction of ideal motions.
example (C : HolonomicNewtonianModel 1) {I : TimeInterval}
    (η : C.toEvolutionModel.Motion I) :
    ∃ γ : AdmissibleHistory C.domain I,
      (∀ t, η.curve t = γ.stateHistory t) ∧ C.IsIdealMotion γ := by
  let e := C.toEvolutionModel.configurationMotionEquiv C.configuration rfl
    C.toEvolutionModel_isSecondOrder I
  let γ := C.toEvolutionModel.configurationMotionOfStateMotion C.configuration rfl
    C.toEvolutionModel_isSecondOrder η
  refine ⟨γ.admissibleHistory, ?_,
    (C.ideal_iff_intrinsic _).2.mpr γ.equation⟩
  intro t
  exact (congrArg (fun ξ : C.toEvolutionModel.Motion I => ξ.curve t)
    (e.apply_symm_apply η)).symm

-- Lowering the stated regularity does not produce a different evolution model.
example (C : HolonomicNewtonianModel) :
    (C.ofLE (show (1 : ℕ∞) ≤ ⊤ from le_top)).toEvolutionModel = C.toEvolutionModel :=
  C.ofLE_toEvolutionModel_eq le_top

section Oscillator

open AOCM.VariationalExamples.CaldirolaKanai

/-- Supplied oscillator data, with no equation of motion stored in the model. -/
def oscillatorModel (m k β : ℝ) : LagrangianModel where
  configuration := Cartesian.configuration 1
  domain := Cartesian.domain 1
  lagrangian := lagrangian m k β

example (m k β : ℝ) (hm : 0 < m) : (oscillatorModel m k β).IsRegular :=
  regular m k β hm

-- The derived common evolution has the damped oscillator equation, in both directions.
set_option backward.isDefEq.respectTransparency false in
example (m k β : ℝ) (hm : 0 < m) {I : TimeInterval}
    (γ : AdmissibleHistory (Cartesian.domain 1) I) :
    ((oscillatorModel m k β).toEvolutionModel (regular m k β hm)).IsMotion
        γ.evolutionHistory ↔
      ∀ t, m * (show Cartesian.Space 1 from IntervalCoordinates.acceleration γ.history t) 0 +
        m * β * (show Cartesian.Space 1 from γ.history.velocity t) 0 +
        k * (show Cartesian.Space 1 from γ.history t) 0 = 0 :=
  ((oscillatorModel m k β).toEvolutionModel_motion_iff_stationary
    (regular m k β hm) γ).trans (stationary m k β γ)

end Oscillator

-- A genuinely C¹ constrained force retains its established physical energy loss.
example {I : TimeInterval} (γ : AdmissibleHistory Pendulum.domain I)
    (hγ : (QuadraticDragPendulum.mechanicalModel 10 2).toEvolutionModel.IsMotion
      γ.evolutionHistory) (t : I.Point) :
    I.scalarDeriv (QuadraticDragPendulum.energy 10 2 ∘ γ.stateHistory) t =
      -2 * |QuadraticDragPendulum.angularRate (γ.stateHistory t)| ^ 3 :=
  QuadraticDragPendulum.energy_balance_on_motion 10 2 γ
    (((QuadraticDragPendulum.mechanicalModel 10 2).ideal_iff_toEvolutionModel_motion γ).mpr hγ) t

-- The evolution adapter also works for the existing non-hyperregular Lagrangian.
example :
    ¬ VariationalExamples.expCosLagrangian.IsHyperregular ∧
      ∀ (I : TimeInterval) (γ : AdmissibleHistory (Cartesian.domain 2) I),
        (VariationalExamples.expCosLagrangian.toEvolutionModel
          VariationalExamples.expCosLagrangian_regular).IsMotion γ.evolutionHistory ↔
          VariationalExamples.expCosLagrangian.IsStationary γ :=
  ⟨VariationalExamples.expCosLagrangian_not_hyperregular,
    fun _ γ => VariationalExamples.expCosLagrangian.toEvolutionModel_motion_iff_stationary
      VariationalExamples.expCosLagrangian_regular γ⟩

end AOCMTest.EvolutionModels
