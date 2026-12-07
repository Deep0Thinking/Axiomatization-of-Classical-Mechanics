/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.MotionSpecification
public import AOCM.Force.EvolutionModel

/-!
# Newtonian models and their motions

The supplied configuration, admitted domain, mass metric, reference connection
and force law determine the model. Newton's equation defines the native
motion predicate; its histories correspond bijectively to the derived evolution
model's normalized state motions.
-/

@[expose] public section

noncomputable section

namespace AOCM


/-- Newton's second law in covariant form, as a condition on an admissible history.
The mass metric, connection, and force are supplied independently of an evolution field. -/
def NewtonianPrinciple {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (g : MassMetric Q) (connection : ReferenceConnection Q) (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ t : I.Point,
    g.flat (γ.history t) (connection.acceleration γ.history t) = F.toFun (γ.stateHistory t)

namespace NewtonianModel

variable (P : NewtonianModel)

/-- A Newtonian motion satisfies the covariant Newton equation along its history. -/
def IsMotion {I : TimeInterval} (γ : AdmissibleHistory P.domain I) : Prop :=
  NewtonianPrinciple P.massMetric P.connection P.force γ

/-- The model's permitted histories, defined by its native Newtonian law.
This family is derived from the supplied data, not an independently chosen set. -/
abbrev Motion (I : TimeInterval) :=
  {γ : AdmissibleHistory P.domain I // P.IsMotion γ}

/-- The covariant Newton equation is the native law, before any realization field. -/
def motionSpecification :
    MotionSpecification P.configuration.tangentStateSpace P.domain.toStateDomain :=
  AdmissibleHistory.motionSpecification P.IsMotion

/-- A lifted history follows the derived evolution exactly when it satisfies Newton's equation. -/
theorem toEvolutionModel_motion_iff {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion γ.evolutionHistory ↔ P.IsMotion γ :=
  NewtonianModel.toEvolutionModel_motion_iff_Newton P γ

/-- Newtonian histories and normalized state motions carry the same motion data. -/
def motionEquiv (I : TimeInterval) :
    P.Motion I ≃ P.toEvolutionModel.Motion I :=
  (show {γ : AdmissibleHistory P.domain I // P.IsMotion γ} ≃ AOCM.Motion P.model I from
    { toFun := fun γ => ⟨γ.val, (P.isMotion_iff_Newton γ.val).mpr γ.property⟩
      invFun := fun γ =>
        ⟨γ.admissibleHistory, (P.isMotion_iff_Newton γ.admissibleHistory).mp γ.equation⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Motion.evolutionEquiv P.model I)

/-- Every normalized state motion has exactly one Newtonian history. -/
theorem motionEquiv_bijective (I : TimeInterval) : Function.Bijective (P.motionEquiv I) :=
  (P.motionEquiv I).bijective

/-- The correspondence sends a configuration history to its actual position–velocity lift. -/
theorem motionEquiv_stateHistory {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) (t : I.Point) :
    (P.motionEquiv I γ).curve t = γ.val.stateHistory t := rfl

/-- The correspondence is the admitted time–position–velocity lift as a C¹ map. -/
theorem motionEquiv_curve {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) :
    (P.motionEquiv I γ).curve = γ.val.evolutionHistory := rfl

end NewtonianModel

end AOCM
