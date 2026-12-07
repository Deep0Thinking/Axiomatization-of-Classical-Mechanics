/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.EvolutionModel
public import AOCM.Force.NewtonEquation

/-!
# Evolution derived from a Newtonian model

A Newtonian model supplies the configuration geometry, admitted domain, mass
metric, reference connection and force law. Newton's equation derives its
evolution field and proves the second-order property on the tangent state space.
-/

@[expose] public section

noncomputable section

namespace AOCM.NewtonianModel

variable (P : NewtonianModel)

/-- Compatibility access to the existing configuration-motion interface. -/
abbrev toMechanicalModel : MechanicalModel := P.model

/-- The evolution model derived directly from the supplied force data. -/
def toEvolutionModel : EvolutionModel :=
  (P.massMetric.lawOfForce P.connection P.force).toEvolutionModel

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 : P.toEvolutionModel.field.IsC1 :=
  (P.massMetric.lawOfForce P.connection P.force).evolutionField_isC1

/-- Newton's construction satisfies the second-order condition for its chosen configuration. -/
theorem toEvolutionModel_isSecondOrder :
    P.toEvolutionModel.IsSecondOrder P.configuration rfl :=
  (P.massMetric.lawOfForce P.connection P.force).isSecondOrder

@[simp] theorem toMechanicalModel_eq_model : P.toMechanicalModel = P.model := rfl

/-- The adapter uses the original law constructed from the metric, connection and force. -/
@[simp] theorem toMechanicalModel_law :
    P.toMechanicalModel.law = P.massMetric.lawOfForce P.connection P.force := rfl

@[simp] theorem toEvolutionModel_eq :
    P.toEvolutionModel = P.model.toEvolutionModel := rfl

/-- The evolution field is precisely the field constructed by Newton's equation. -/
@[simp] theorem toEvolutionModel_field :
    P.toEvolutionModel.field = P.model.law.toEvolutionField := rfl

/-- A lifted configuration history follows the common evolution exactly when it
satisfies the original covariant Newton equation. -/
theorem toEvolutionModel_motion_iff_Newton {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion γ.evolutionHistory ↔ ∀ t : I.Point,
      P.massMetric.flat (γ.history t) (P.connection.acceleration γ.history t) =
        P.force.toFun (γ.stateHistory t) :=
  (AdmissibleHistory.isMotion_iff_evolution P.model.law γ).symm.trans
    (P.isMotion_iff_Newton γ)

end AOCM.NewtonianModel
