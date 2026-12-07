/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.MotionLifting
public import AOCM.Dynamics.StateSpace
public import AOCM.Evolution.Basic

/-!
# Configuration motions of a common evolution model

A chosen configuration manifold and the second-order hypothesis recover
configuration histories from state motions. `MechanicalModel` occurs only in
compatibility bridges; the public interface takes shared evolution data and
an explicit second-order proof.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

namespace AdmissibleHistory

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}

/-- The lifted mechanical history, expressed in the common state-manifold interface. -/
def evolutionHistory (γ : AdmissibleHistory D I) :
    ContMDiffMap 𝓘(ℝ, ℝ) Q.tangentStateSpace.extendedModel
      I.Point D.toStateDomain.Point 1 :=
  ⟨γ.stateHistory, γ.stateHistory_contMDiff⟩

@[simp] theorem evolutionHistory_apply (γ : AdmissibleHistory D I) (t : I.Point) :
    γ.evolutionHistory t = γ.stateHistory t := rfl

/-- The common evolution equation is exactly the original configuration motion equation. -/
theorem isMotion_iff_evolution (Γ : SecondOrderField D) (γ : AdmissibleHistory D I) :
    γ.IsMotion Γ ↔ (MechanicalModel.mk Q D Γ).toEvolutionModel.IsMotion
      γ.evolutionHistory := by
  exact ⟨fun h => ⟨γ.stateHistory_time, h⟩, fun h => h.2⟩

end AdmissibleHistory

namespace NormalizedIntegralCurve

variable {M : MechanicalModel} {I : TimeInterval}

/-- A normalized mechanical state curve is a motion of the common evolution model. -/
def toEvolutionMotion (η : NormalizedIntegralCurve M I) : M.toEvolutionModel.Motion I where
  curve := ⟨η.curve, η.curve.contMDiff⟩
  equation := η.equation
  time_eq := η.time_eq

/-- A common evolution motion retains the normalized mechanical state-curve data. -/
def ofEvolutionMotion (η : M.toEvolutionModel.Motion I) : NormalizedIntegralCurve M I where
  curve := ⟨η.curve, η.curve.contMDiff⟩
  equation := η.equation
  time_eq := η.time_eq

end NormalizedIntegralCurve

namespace Motion

variable {M : MechanicalModel} {I : TimeInterval}

/-- Lift a configuration motion to the associated state evolution. -/
def toEvolutionMotion (γ : Motion M I) : M.toEvolutionModel.Motion I :=
  γ.toIntegralCurve.toEvolutionMotion

/-- Reconstruct a configuration motion using the retained second-order condition. -/
def ofEvolutionMotion (η : M.toEvolutionModel.Motion I) : Motion M I :=
  (NormalizedIntegralCurve.ofEvolutionMotion η).toMotion

/-- Reconstruction after lifting preserves the entire configuration motion. -/
@[simp] theorem ofEvolutionMotion_toEvolutionMotion (γ : Motion M I) :
    ofEvolutionMotion γ.toEvolutionMotion = γ := by
  apply Motion.ext
  intro t
  rfl

/-- Lifting after reconstruction preserves the entire admitted state trajectory. -/
@[simp] theorem toEvolutionMotion_ofEvolutionMotion (η : M.toEvolutionModel.Motion I) :
    (ofEvolutionMotion η).toEvolutionMotion = η := by
  apply EvolutionModel.Motion.ext
  intro t
  exact congrFun (NormalizedIntegralCurve.ofEvolutionMotion η).admissibleHistory_stateHistory t

/-- Configuration motions and associated normalized state motions are equivalent. -/
def evolutionEquiv (M : MechanicalModel) (I : TimeInterval) :
    Motion M I ≃ M.toEvolutionModel.Motion I where
  toFun := toEvolutionMotion
  invFun := ofEvolutionMotion
  left_inv := ofEvolutionMotion_toEvolutionMotion
  right_inv := toEvolutionMotion_ofEvolutionMotion

end Motion

namespace EvolutionModelOn

variable {Q : ConfigurationManifold}

/-- A configuration history is a motion when its actual position–velocity lift
is a motion of the supplied evolution model. The predicate needs no field regularity. -/
def IsConfigurationMotion (E : EvolutionModelOn Q.tangentStateSpace)
    {I : TimeInterval} (γ : AdmissibleHistory E.domain.toEvolutionDomain I) : Prop :=
  E.toEvolutionModel.IsMotion γ.evolutionHistory

/-- The direct lifted-motion condition agrees with the regular configuration interface. -/
theorem isConfigurationMotion_iff (E : EvolutionModelOn Q.tangentStateSpace)
    [E.field.IsC1] (h : E.IsSecondOrder) {I : TimeInterval}
    (γ : AdmissibleHistory E.domain.toEvolutionDomain I) :
    E.IsConfigurationMotion γ ↔ γ.IsMotion (E.secondOrderData h).law :=
  (AdmissibleHistory.isMotion_iff_evolution (E.secondOrderData h).law γ).symm

/-- Configuration motions of the common evolution model under the second-order
hypothesis. The proof parameter records a hypothesis, not a second model object. -/
abbrev ConfigurationMotion (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) (I : TimeInterval) := Motion (E.secondOrderData h) I

/-- A common state motion reconstructs a configuration motion under the supplied
second-order hypothesis. -/
def configurationMotionOfStateMotion (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) {I : TimeInterval} (η : E.toEvolutionModel.Motion I) :
    E.ConfigurationMotion h I := Motion.ofEvolutionMotion η

/-- Configuration and state motions are two representations of the same evolution. -/
def configurationMotionEquiv (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) (I : TimeInterval) :
    E.ConfigurationMotion h I ≃ E.toEvolutionModel.Motion I :=
  Motion.evolutionEquiv (E.secondOrderData h) I

/-- The inverse construction recovers the original state motion. -/
@[simp] theorem toStateMotion_configurationMotionOfStateMotion
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder)
    {I : TimeInterval} (η : E.toEvolutionModel.Motion I) :
    (E.configurationMotionOfStateMotion h η).toEvolutionMotion = η :=
  Motion.toEvolutionMotion_ofEvolutionMotion (M := E.secondOrderData h) η

/-- Configuration reconstruction is unique, not merely possible. -/
theorem existsUnique_configurationMotion (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) {I : TimeInterval} (η : E.toEvolutionModel.Motion I) :
    ∃! γ : E.ConfigurationMotion h I, γ.toEvolutionMotion = η := by
  let e := E.configurationMotionEquiv h I
  refine ⟨e.symm η, e.apply_symm_apply η, ?_⟩
  intro γ hγ
  exact e.injective (hγ.trans (e.apply_symm_apply η).symm)

end EvolutionModelOn

namespace EvolutionModel

/-- Configuration motion is the evolution-motion condition on the canonical lift,
after specifying the tangent-state interpretation. No separate law is introduced. -/
def IsConfigurationMotion (E : EvolutionModel) (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) {I : TimeInterval}
    (γ : AdmissibleHistory (E.onTangent Q hS).domain.toEvolutionDomain I) : Prop :=
  (E.onTangent Q hS).IsConfigurationMotion γ

/-- Configuration motions of a common model after specifying its tangent-state
geometry and proving the second-order condition. -/
abbrev ConfigurationMotion (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    (I : TimeInterval) := (E.onTangent Q hS).ConfigurationMotion h I

/-- The configuration-state correspondence directly for the common model object. -/
def configurationMotionEquiv (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    (I : TimeInterval) : E.ConfigurationMotion Q hS h I ≃ E.Motion I := by
  cases E with
  | ofData S data =>
    cases hS
    exact data.configurationMotionEquiv h I

/-- Reconstruct configuration motion without constructing a compatibility model. -/
def configurationMotionOfStateMotion (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    {I : TimeInterval} (η : E.Motion I) : E.ConfigurationMotion Q hS h I :=
  (E.configurationMotionEquiv Q hS h I).symm η

/-- The correspondence is the ordinary position-velocity state lift, after
transport along the supplied identity of state manifolds. -/
theorem configurationMotionEquiv_stateHistory (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) (t : I.Point) :
    E.tangentPoint Q hS ((E.configurationMotionEquiv Q hS h I γ).curve t) =
      γ.admissibleHistory.stateHistory t := by
  cases E with
  | ofData S data =>
    cases hS
    rfl

/-- Reconstructing and lifting preserves the entire common state motion. -/
@[simp] theorem configurationMotionEquiv_configurationMotionOfStateMotion
    (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    {I : TimeInterval} (η : E.Motion I) :
    E.configurationMotionEquiv Q hS h I (E.configurationMotionOfStateMotion Q hS h η) = η :=
  (E.configurationMotionEquiv Q hS h I).apply_symm_apply η

/-- Lifting and reconstructing preserves the entire configuration motion. -/
@[simp] theorem configurationMotionOfStateMotion_configurationMotionEquiv
    (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    {I : TimeInterval} (γ : E.ConfigurationMotion Q hS h I) :
    E.configurationMotionOfStateMotion Q hS h (E.configurationMotionEquiv Q hS h I γ) = γ :=
  (E.configurationMotionEquiv Q hS h I).symm_apply_apply γ

/-- The reconstructed configuration history has exactly the prescribed lifted states. -/
theorem configurationMotionOfStateMotion_stateHistory
    (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    {I : TimeInterval} (η : E.Motion I) (t : I.Point) :
    (E.configurationMotionOfStateMotion Q hS h η).admissibleHistory.stateHistory t =
      E.tangentPoint Q hS (η.curve t) := by
  have he := E.configurationMotionEquiv_stateHistory Q hS h
    (E.configurationMotionOfStateMotion Q hS h η) t
  rw [E.configurationMotionEquiv_configurationMotionOfStateMotion Q hS h η] at he
  exact he.symm

/-- Every common state motion has a unique configuration representation under
its specified second-order interpretation. -/
theorem existsUnique_configurationMotion (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    {I : TimeInterval} (η : E.Motion I) :
    ∃! γ : E.ConfigurationMotion Q hS h I,
      E.configurationMotionEquiv Q hS h I γ = η := by
  let e := E.configurationMotionEquiv Q hS h I
  refine ⟨e.symm η, e.apply_symm_apply η, ?_⟩
  intro γ hγ
  exact e.injective (hγ.trans (e.apply_symm_apply η).symm)

end EvolutionModel

end AOCM
