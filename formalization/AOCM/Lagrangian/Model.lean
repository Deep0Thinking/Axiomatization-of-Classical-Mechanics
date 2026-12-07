/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.EvolutionModel
public import AOCM.Dynamics.MotionSpecification
public import AOCM.Lagrangian.Dynamics

/-!
# Lagrangian models and their derived evolution

`LagrangianModel` bundles supplied configuration geometry, an admitted
domain and a Lagrangian. Regularity is a separate hypothesis, not a stored
evolution law. Under that hypothesis the Euler–Lagrange construction derives
an evolution field and its second-order property. Its motions are
exactly the stationary histories of the supplied Lagrangian.
-/

@[expose] public section

noncomputable section

namespace AOCM

universe u

/-- Hamilton's fixed-endpoint principle: the action is stationary under the
admissible variations. This condition does not require a regular velocity Hessian. -/
def LagrangianPrinciple {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  L.IsStationary γ

/-- Configuration geometry, an admitted domain and a supplied Lagrangian. -/
structure LagrangianModel where
  configuration : ConfigurationManifold.{u}
  domain : EvolutionDomain configuration
  lagrangian : Lagrangian domain

namespace Lagrangian

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Compatibility access to configuration-motion results for a regular Lagrangian. -/
def toMechanicalModel (hL : L.IsRegular) : MechanicalModel :=
  MechanicalModel.mk Q D (L.dynamics hL)

/-- The common evolution model derived from a regular Lagrangian. -/
def toEvolutionModel (hL : L.IsRegular) : EvolutionModel :=
  (L.dynamics hL).toEvolutionModel

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 (hL : L.IsRegular) : (L.toEvolutionModel hL).field.IsC1 :=
  (L.dynamics hL).evolutionField_isC1

/-- Regular Euler–Lagrange evolution has the second-order property for the supplied configuration. -/
theorem toEvolutionModel_isSecondOrder (hL : L.IsRegular) :
    (L.toEvolutionModel hL).IsSecondOrder Q rfl :=
  (L.dynamics hL).isSecondOrder

@[simp] theorem toMechanicalModel_law (hL : L.IsRegular) :
    (L.toMechanicalModel hL).law = L.dynamics hL := rfl

@[simp] theorem toEvolutionModel_field (hL : L.IsRegular) :
    (L.toEvolutionModel hL).field = (L.dynamics hL).toEvolutionField := rfl

/-- The compatibility interface preserves the original stationary-history criterion. -/
theorem toMechanicalModel_motion_iff_stationary (hL : L.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    γ.IsMotion (L.toMechanicalModel hL).law ↔ L.IsStationary γ :=
  L.dynamics_stationary hL γ

/-- The common evolution of a regular Lagrangian has exactly its stationary histories. -/
theorem toEvolutionModel_motion_iff_stationary (hL : L.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (L.toEvolutionModel hL).IsMotion γ.evolutionHistory ↔ L.IsStationary γ :=
  (AdmissibleHistory.isMotion_iff_evolution (L.dynamics hL) γ).symm.trans
    (L.dynamics_stationary hL γ)

end Lagrangian

namespace LagrangianModel

variable (P : LagrangianModel)

/-- The supplied Lagrangian has an invertible velocity Hessian at every admitted state. -/
def IsRegular : Prop := P.lagrangian.IsRegular

/-- A Lagrangian motion is stationary under admissible fixed-endpoint variations.
This predicate does not require regularity of the Lagrangian. -/
def IsMotion {I : TimeInterval} (γ : AdmissibleHistory P.domain I) : Prop :=
  LagrangianPrinciple P.lagrangian γ

/-- The histories permitted by the model's stationary-action law.
This family is defined even when no deterministic evolution realizes the data. -/
abbrev Motion (I : TimeInterval) :=
  {γ : AdmissibleHistory P.domain I // P.IsMotion γ}

/-- The action-stationarity specification exists even for a singular Lagrangian. -/
def motionSpecification :
    MotionSpecification P.configuration.tangentStateSpace P.domain.toStateDomain :=
  AdmissibleHistory.motionSpecification P.IsMotion

/-- Compatibility access to configuration-motion results for the supplied Lagrangian. -/
def toMechanicalModel (hP : P.IsRegular) : MechanicalModel :=
  P.lagrangian.toMechanicalModel hP

/-- The common evolution model derived from the same regular model. -/
def toEvolutionModel (hP : P.IsRegular) : EvolutionModel :=
  P.lagrangian.toEvolutionModel hP

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 (hP : P.IsRegular) : (P.toEvolutionModel hP).field.IsC1 :=
  P.lagrangian.toEvolutionModel_isC1 hP

/-- The common field is the Euler–Lagrange field derived under regularity. -/
@[simp] theorem toEvolutionModel_field (hP : P.IsRegular) :
    (P.toEvolutionModel hP).field = (P.lagrangian.dynamics hP).toEvolutionField := rfl

/-- A regular model derives its second-order property together with the field. -/
theorem toEvolutionModel_isSecondOrder (hP : P.IsRegular) :
    (P.toEvolutionModel hP).IsSecondOrder P.configuration rfl :=
  P.lagrangian.toEvolutionModel_isSecondOrder hP

@[simp] theorem toMechanicalModel_eq (hP : P.IsRegular) :
    P.toMechanicalModel hP = P.lagrangian.toMechanicalModel hP := rfl

@[simp] theorem toEvolutionModel_eq (hP : P.IsRegular) :
    P.toEvolutionModel hP = (P.toMechanicalModel hP).toEvolutionModel := rfl

/-- The derived dynamics realize the model's native stationary-action law. -/
theorem toMechanicalModel_motion_iff_stationary (hP : P.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    γ.IsMotion (P.toMechanicalModel hP).law ↔ P.lagrangian.IsStationary γ :=
  P.lagrangian.toMechanicalModel_motion_iff_stationary hP γ

/-- The bundled model derives the same evolution and stationary-history criterion. -/
theorem toEvolutionModel_motion_iff_stationary (hP : P.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    (P.toEvolutionModel hP).IsMotion γ.evolutionHistory ↔ P.lagrangian.IsStationary γ :=
  P.lagrangian.toEvolutionModel_motion_iff_stationary hP γ

/-- A regular model's native motion criterion is exactly its derived evolution equation. -/
theorem toEvolutionModel_motion_iff (hP : P.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    (P.toEvolutionModel hP).IsMotion γ.evolutionHistory ↔ P.IsMotion γ :=
  P.toEvolutionModel_motion_iff_stationary hP γ

/-- Regularity identifies stationary configuration histories with normalized state motions. -/
def motionEquiv (hP : P.IsRegular) (I : TimeInterval) :
    P.Motion I ≃ (P.toEvolutionModel hP).Motion I :=
  (show {γ : AdmissibleHistory P.domain I // P.IsMotion γ} ≃
      AOCM.Motion (P.toMechanicalModel hP) I from
    { toFun := fun γ =>
        ⟨γ.val, (P.toMechanicalModel_motion_iff_stationary hP γ.val).mpr γ.property⟩
      invFun := fun γ => ⟨γ.admissibleHistory,
        (P.toMechanicalModel_motion_iff_stationary hP γ.admissibleHistory).mp γ.equation⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Motion.evolutionEquiv (P.toMechanicalModel hP) I)

/-- Every normalized state motion has exactly one stationary history under regularity. -/
theorem motionEquiv_bijective (hP : P.IsRegular) (I : TimeInterval) :
    Function.Bijective (P.motionEquiv hP I) :=
  (P.motionEquiv hP I).bijective

/-- The correspondence uses the actual position–velocity history. -/
theorem motionEquiv_stateHistory (hP : P.IsRegular) {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) (t : I.Point) :
    (P.motionEquiv hP I γ).curve t = γ.val.stateHistory t := rfl

/-- The correspondence is the admitted time–position–velocity lift as a C¹ map. -/
theorem motionEquiv_curve (hP : P.IsRegular) {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) :
    (P.motionEquiv hP I γ).curve = γ.val.evolutionHistory := rfl

end LagrangianModel

end AOCM
