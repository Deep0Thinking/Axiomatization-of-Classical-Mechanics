/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Force.NewtonianModel

/-!
# Evolution derived from ideal holonomic constraints

The constraint embedding, ambient mass metric and applied force determine the
induced intrinsic Newtonian model and its evolution field. The second-order
property is inherited from the intrinsic Newton equation. The constructor retains
the original force regularity threshold `1 ≤ n`, including C¹ applied forces.
-/

@[expose] public section

noncomputable section

namespace AOCM.HolonomicNewtonianModel

variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)

/-- A holonomic Newtonian motion satisfies the ambient equation with an ideal reaction. -/
def IsMotion {I : TimeInterval} (γ : AdmissibleHistory C.domain I) : Prop :=
  HolonomicNewtonianPrinciple C.constraint C.ambientMetric C.applied γ

/-- The histories permitted by ambient Newton balance with an ideal reaction. -/
abbrev Motion (I : TimeInterval) :=
  {γ : AdmissibleHistory C.domain I // C.IsMotion γ}

/-- Ambient Newton balance with an ideal reaction is the constrained native law. -/
def motionSpecification :
    MotionSpecification C.configuration.tangentStateSpace C.domain.toStateDomain :=
  AdmissibleHistory.motionSpecification C.IsMotion

/-- Pull back the applied force and mass metric to obtain the intrinsic Newtonian model. -/
def toNewtonianModel : NewtonianModel := C.newtonianModel

/-- Compatibility access to the existing constrained configuration-motion interface. -/
abbrev toMechanicalModel : MechanicalModel := C.model

/-- The common evolution model derived through the induced Newtonian model. -/
def toEvolutionModel : EvolutionModel := C.newtonianModel.toEvolutionModel

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 : C.toEvolutionModel.field.IsC1 :=
  C.newtonianModel.toEvolutionModel_isC1

/-- Ideal holonomic evolution is second order on the chosen constraint configuration. -/
theorem toEvolutionModel_isSecondOrder :
    C.toEvolutionModel.IsSecondOrder C.configuration rfl :=
  C.newtonianModel.toEvolutionModel_isSecondOrder

@[simp] theorem toMechanicalModel_eq_model : C.toMechanicalModel = C.model := rfl

@[simp] theorem toEvolutionModel_eq :
    C.toEvolutionModel = C.model.toEvolutionModel := rfl

/-- Passing through the induced Newtonian model gives the same evolution model. -/
@[simp] theorem toEvolutionModel_eq_newtonianModel :
    C.toEvolutionModel = C.newtonianModel.toEvolutionModel := rfl

/-- The adapter does not change the induced intrinsic dynamics. -/
@[simp] theorem toEvolutionModel_field :
    C.toEvolutionModel.field = C.model.law.toEvolutionField := rfl

/-- The compatibility interface preserves the original ideal-motion correspondence. -/
theorem ideal_iff_toMechanicalModel_motion {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔ γ.IsMotion C.toMechanicalModel.law :=
  (C.ideal_iff_intrinsic γ).2

/-- Ideal constrained motions are exactly the lifted histories of the derived evolution. -/
theorem ideal_iff_toEvolutionModel_motion {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔ C.toEvolutionModel.IsMotion γ.evolutionHistory :=
  (C.ideal_iff_intrinsic γ).2.trans
    (AdmissibleHistory.isMotion_iff_evolution C.model.law γ)

/-- The intrinsic Newtonian model derives the same common evolution model. -/
@[simp] theorem toEvolutionModel_eq_toNewtonianModel :
    C.toEvolutionModel = C.toNewtonianModel.toEvolutionModel := rfl

/-- The derived evolution is equivalent to the ambient Newton equation with an ideal reaction. -/
theorem toEvolutionModel_motion_iff {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.toEvolutionModel.IsMotion γ.evolutionHistory ↔ C.IsMotion γ :=
  (C.ideal_iff_toEvolutionModel_motion γ).symm

/-- Ideal constrained histories and normalized state motions carry the same motion data. -/
def motionEquiv (I : TimeInterval) :
    C.Motion I ≃ C.toEvolutionModel.Motion I :=
  (show {γ : AdmissibleHistory C.domain I // C.IsMotion γ} ≃ AOCM.Motion C.model I from
    { toFun := fun γ => ⟨γ.val, (C.ideal_iff_intrinsic γ.val).2.mp γ.property⟩
      invFun := fun γ =>
        ⟨γ.admissibleHistory, (C.ideal_iff_intrinsic γ.admissibleHistory).2.mpr γ.equation⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Motion.evolutionEquiv C.model I)

/-- Every normalized state motion has exactly one ideal constrained history. -/
theorem motionEquiv_bijective (I : TimeInterval) : Function.Bijective (C.motionEquiv I) :=
  (C.motionEquiv I).bijective

/-- The correspondence uses the actual position–velocity lift of the constrained history. -/
theorem motionEquiv_stateHistory {I : TimeInterval}
    (γ : {γ : AdmissibleHistory C.domain I // C.IsMotion γ}) (t : I.Point) :
    (C.motionEquiv I γ).curve t = γ.val.stateHistory t := rfl

/-- The correspondence is the admitted time–position–velocity lift as a C¹ map. -/
theorem motionEquiv_curve {I : TimeInterval}
    (γ : {γ : AdmissibleHistory C.domain I // C.IsMotion γ}) :
    (C.motionEquiv I γ).curve = γ.val.evolutionHistory := rfl

/-- Forgetting surplus applied-force regularity leaves the derived evolution unchanged. -/
theorem ofLE_toEvolutionModel_eq {m : ℕ∞} [Fact (1 ≤ m)] (h : m ≤ n) :
    (C.ofLE h).toEvolutionModel = C.toEvolutionModel := rfl

end AOCM.HolonomicNewtonianModel
