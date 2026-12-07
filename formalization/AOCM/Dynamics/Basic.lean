/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.StateSpace
public import AOCM.Evolution.LocalEvolution
public import AOCM.Kinematics.History

/-!
# Second-order hypotheses and configuration motions

`EvolutionModel` describes field-based evolution. A specified configuration
manifold and second-order proof supply its configuration interpretation.
The internal compatibility name `MechanicalModel` abbreviates shared evolution
data with that interpretation.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

universe u

variable {Q : ConfigurationManifold}

namespace EvolutionDomain

/-- View the admitted domain on its specified tangent state manifold. -/
abbrev toStateDomain (D : EvolutionDomain Q) : StateDomain Q.tangentStateSpace :=
  ⟨D.openSet, D.nonempty⟩

@[simp] theorem toStateDomain_time (D : EvolutionDomain Q) (z : D.Point) :
    D.toStateDomain.time z = D.time z := rfl

end EvolutionDomain

namespace StateDomain

/-- The configuration-facing view of a domain on a specified tangent state manifold. -/
abbrev toEvolutionDomain (D : StateDomain Q.tangentStateSpace) : EvolutionDomain Q :=
  ⟨D.openSet, D.nonempty⟩

@[simp] theorem toEvolutionDomain_toStateDomain (D : EvolutionDomain Q) :
    D.toStateDomain.toEvolutionDomain = D := rfl

@[simp] theorem toStateDomain_toEvolutionDomain (D : StateDomain Q.tangentStateSpace) :
    D.toEvolutionDomain.toStateDomain = D := rfl

end StateDomain

namespace EvolutionField

/-- The second-order hypothesis relative to the specified configuration geometry.
It requires the configuration derivative to equal the recorded tangent vector. -/
def IsSecondOrder {D : StateDomain Q.tangentStateSpace} (Γ : EvolutionField D) : Prop :=
  ∀ z : D.Point,
    mfderiv Q.evolutionModel Q.model D.toEvolutionDomain.configuration z (Γ.toFun z) =
      D.toEvolutionDomain.velocity z

end EvolutionField

/-- The C¹ second-order specialization used by the regular mechanical
constructions. Its regularity proves the direct local determinism requirements. -/
structure SecondOrderField (D : EvolutionDomain Q) where
  toEvolutionField : EvolutionField D.toStateDomain
  regular : ContMDiff Q.evolutionModel Q.evolutionModel.tangent 1
    (fun z => (⟨z, toEvolutionField.toFun z⟩ : TangentBundle Q.evolutionModel D.Point))
  configuration_component : ∀ z : D.Point,
    mfderiv Q.evolutionModel Q.model D.configuration z (toEvolutionField.toFun z) = D.velocity z

namespace SecondOrderField

/-- Compatibility access to the values of the shared evolution field. -/
abbrev toFun {D : EvolutionDomain Q} (Γ : SecondOrderField D) :=
  Γ.toEvolutionField.toFun

/-- Regular second-order fields supply the C¹ certificate required by the
classical sufficient-condition results. -/
instance evolutionField_isC1 {D : EvolutionDomain Q} (Γ : SecondOrderField D) :
    Γ.toEvolutionField.IsC1 := ⟨Γ.regular⟩

/-- Compatibility access to the clock proof of the shared evolution field. -/
abbrev time_component {D : EvolutionDomain Q} (Γ : SecondOrderField D) :=
  Γ.toEvolutionField.time_component

/-- The bundled configuration-component proof is the second-order predicate. -/
theorem isSecondOrder {D : EvolutionDomain Q} (Γ : SecondOrderField D) :
    Γ.toEvolutionField.IsSecondOrder := Γ.configuration_component

/-- A second-order field determines evolution on the tangent state manifold. -/
abbrev toEvolutionModel {D : EvolutionDomain Q} (Γ : SecondOrderField D) : EvolutionModel :=
  EvolutionModel.mk Q.tangentStateSpace D.toStateDomain Γ.toEvolutionField

end SecondOrderField

namespace EvolutionModelOn

/-- An additional hypothesis on common evolution data, relative to the chosen Q. -/
def IsSecondOrder (E : EvolutionModelOn Q.tangentStateSpace) : Prop :=
  E.field.IsSecondOrder

end EvolutionModelOn

/-- Technical package for applying configuration-level results: the chosen Q,
shared evolution data on TQ, its C¹ certificate, and the second-order hypothesis. This is not a
second primitive notion of model. -/
structure SecondOrderData where
  configuration : ConfigurationManifold.{u}
  evolution : EvolutionModelOn configuration.tangentStateSpace
  second_order : evolution.IsSecondOrder
  regular : evolution.field.IsC1

namespace SecondOrderData

/-- The regular mechanical specialization retains its field certificate. -/
instance evolutionField_isC1 (M : SecondOrderData) : M.evolution.field.IsC1 := M.regular

/-- The domain viewed with its specified configuration geometry. -/
abbrev domain (M : SecondOrderData) : EvolutionDomain M.configuration :=
  M.evolution.domain.toEvolutionDomain

/-- Recover the compatibility field bundle from the common field and its proof. -/
def law (M : SecondOrderData) : SecondOrderField M.domain where
  toEvolutionField := M.evolution.field
  regular := M.evolution.field.regular
  configuration_component := M.second_order

/-- Forget only the additional configuration interpretation and second-order proof. -/
abbrev toEvolutionModel (M : SecondOrderData) : EvolutionModel :=
  M.evolution.toEvolutionModel

end SecondOrderData

/-- Internal compatibility spelling for second-order hypotheses on common
evolution data. The paper uses `EvolutionModel` for field-based evolution. -/
abbrev MechanicalModel := SecondOrderData

namespace MechanicalModel

/-- Compatibility constructor for the former second-order-model interface. -/
def mk (Q : ConfigurationManifold) (D : EvolutionDomain Q) (Γ : SecondOrderField D) :
    MechanicalModel :=
  ⟨Q, ⟨D.toStateDomain, Γ.toEvolutionField, inferInstance, inferInstance⟩,
    Γ.isSecondOrder, inferInstance⟩

abbrev configuration (M : MechanicalModel) := SecondOrderData.configuration M
abbrev domain (M : MechanicalModel) := SecondOrderData.domain M
abbrev law (M : MechanicalModel) := SecondOrderData.law M
abbrev toEvolutionModel (M : MechanicalModel) := SecondOrderData.toEvolutionModel M

end MechanicalModel

namespace EvolutionModelOn

/-- Package a specified tangent-state evolution with its second-order hypothesis
for the existing configuration-level implementation. -/
def secondOrderData (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) : SecondOrderData := ⟨Q, E, h, inferInstance⟩

@[simp] theorem secondOrderData_toEvolutionModel
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) :
    (E.secondOrderData h).toEvolutionModel = E.toEvolutionModel := rfl

end EvolutionModelOn

namespace EvolutionModel

/-- View common evolution data on a specified tangent state manifold. The equality
is supplied explicitly; an arbitrary state manifold does not determine Q. -/
def onTangent (E : EvolutionModel) (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) : EvolutionModelOn Q.tangentStateSpace :=
  hS ▸ E.data

/-- Transport an admitted state along the explicitly supplied tangent-state identity. -/
def tangentPoint (E : EvolutionModel) (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (z : E.domain.Point) :
    (E.onTangent Q hS).domain.Point := by
  cases E with
  | ofData S data =>
    cases hS
    exact z

/-- Transporting the state interpretation preserves a supplied C¹ certificate. -/
instance onTangent_isC1 (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) : (E.onTangent Q hS).field.IsC1 := by
  have hreg : E.field.IsC1 := inferInstance
  cases E with
  | ofData S data =>
    cases hS
    exact hreg

/-- The second-order condition for a common model with specified tangent-state geometry. -/
def IsSecondOrder (E : EvolutionModel) (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) : Prop :=
  (E.onTangent Q hS).IsSecondOrder

/-- Supplying the tangent interpretation does not change the underlying evolution model. -/
@[simp] theorem onTangent_toEvolutionModel (E : EvolutionModel) (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) :
    (E.onTangent Q hS).toEvolutionModel = E := by
  cases E with
  | ofData S data =>
    cases hS
    rfl

end EvolutionModel

namespace AdmissibleHistory

variable {D : EvolutionDomain Q} {I : TimeInterval}

/-- The paper's configuration-motion definition (`def:motion`). Both sides inhabit T_(ell_gamma(t)) D. -/
def IsMotion (γ : AdmissibleHistory D I) (Γ : SecondOrderField D) : Prop :=
  ∀ t : I.Point,
    mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel γ.stateHistory t (1 : ℝ) =
      Γ.toFun (γ.stateHistory t)

end AdmissibleHistory

/-- A configuration motion under the packaged second-order hypotheses. -/
structure Motion (M : MechanicalModel) (I : TimeInterval) where
  admissibleHistory : AdmissibleHistory M.domain I
  equation : admissibleHistory.IsMotion M.law

namespace Motion

variable {M : MechanicalModel} {I J : TimeInterval}

/-- Configuration-motion definition `def:configuration-initial-state`: the state occurs at its physical time. -/
def HasInitialState (γ : Motion M I) (z₀ : M.domain.Point) : Prop :=
  ∃ t : I.Point, γ.admissibleHistory.stateHistory t = z₀

/-- Equality of the configuration histories on the smaller time interval. -/
def Extends (δ : Motion M J) (γ : Motion M I) : Prop :=
  ∃ h : I.openSet ≤ J.openSet, ∀ t : I.Point,
    δ.admissibleHistory.history (TopologicalSpace.Opens.inclusion h t) =
      γ.admissibleHistory.history t

/-- Configuration-motion definition `def:maximal-configuration-motion`: no larger-domain extension exists. -/
def IsMaximal (γ : Motion M I) : Prop :=
  ∀ (J : TimeInterval) (δ : Motion M J), δ.Extends γ → J.openSet = I.openSet

theorem initialState_time_mem (γ : Motion M I) {z₀ : M.domain.Point}
    (h : γ.HasInitialState z₀) : M.domain.time z₀ ∈ I.openSet := by
  obtain ⟨t, rfl⟩ := h
  exact t.property

end Motion

end AOCM
