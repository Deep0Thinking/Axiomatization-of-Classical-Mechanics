/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.Continuation
public import AOCM.Dynamics.EvolutionModel

/-!
# Second-order results for the common evolution model

The public statements use evolution data and an explicit second-order hypothesis.
The former mechanical-model package is confined to compatibility implementations.
These are configuration-motion results; no second-order interpretation is inferred
from an arbitrary state manifold.
-/

@[expose] public section

noncomputable section

namespace AOCM
namespace EvolutionModelOn

variable {Q : ConfigurationManifold}

/-- The maximal configuration-motion interval of specified second-order evolution. -/
def maximalConfigurationInterval (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) (z₀ : E.domain.Point) : TimeInterval :=
  MaximalMotion.interval (E.secondOrderData h) z₀

/-- The maximal configuration motion, obtained directly from common evolution data. -/
def maximalConfigurationMotion (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) (z₀ : E.domain.Point) :
    E.ConfigurationMotion h (E.maximalConfigurationInterval h z₀) :=
  MaximalMotion.motion (E.secondOrderData h) z₀

/-- The constructed maximal configuration motion passes through its prescribed state. -/
theorem maximalConfigurationMotion_hasInitialState
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) (z₀ : E.domain.Point) :
    (E.maximalConfigurationMotion h z₀).HasInitialState z₀ :=
  MaximalMotion.hasInitialState (E.secondOrderData h) z₀

/-- The constructed configuration motion has no proper extension. -/
theorem maximalConfigurationMotion_isMaximal
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) (z₀ : E.domain.Point) :
    (E.maximalConfigurationMotion h z₀).IsMaximal :=
  MaximalMotion.isMaximal (E.secondOrderData h) z₀

/-- Every other configuration motion through the state is a restriction. -/
theorem maximalConfigurationMotion_extends
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) (z₀ : E.domain.Point)
    {I : TimeInterval} (γ : E.ConfigurationMotion h I) (hγ : γ.HasInitialState z₀) :
    (E.maximalConfigurationMotion h z₀).Extends γ :=
  MaximalMotion.extends_every_motion (E.secondOrderData h) z₀ γ hγ

/-- A unique maximal configuration motion follows from common evolution data
and the explicit second-order hypothesis. -/
theorem existsUnique_maximal_configurationMotion
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) (z₀ : E.domain.Point) :
    ∃! p : (I : TimeInterval) × E.ConfigurationMotion h I,
      p.2.HasInitialState z₀ ∧ p.2.IsMaximal :=
  existsUnique_maximal_motion (E.secondOrderData h) z₀

/-- The maximal configuration motion contains every motion through its initial state. -/
theorem exists_maximal_configurationMotion_extending_all
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) (z₀ : E.domain.Point) :
    ∃ (I : TimeInterval) (γ : E.ConfigurationMotion h I),
      γ.HasInitialState z₀ ∧ γ.IsMaximal ∧
        ∀ (J : TimeInterval) (δ : E.ConfigurationMotion h J),
          δ.HasInitialState z₀ → γ.Extends δ :=
  exists_maximal_motion_extending_all (E.secondOrderData h) z₀

/-- Completeness for a specified second-order interpretation of common evolution. -/
def IsComplete (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) : Prop :=
  MechanicalModel.IsComplete (E.secondOrderData h)

/-- Completeness of the specified configuration interpretation.
The existing `IsComplete` spelling denotes the same predicate. -/
abbrev IsConfigurationComplete (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1]
    (h : E.IsSecondOrder) : Prop := E.IsComplete h

/-- Completeness is exactly the existence of global configuration motions. -/
theorem isComplete_iff_global_configurationMotions
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) :
    E.IsComplete h ↔ ∀ z₀ : E.domain.Point,
      ∃ γ : E.ConfigurationMotion h TimeInterval.all, γ.HasInitialState z₀ :=
  MechanicalModel.isComplete_iff_global_motions (E.secondOrderData h)

/-- Configuration completeness is equivalent to global histories through every admitted state. -/
theorem isConfigurationComplete_iff_global_motions
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) :
    E.IsConfigurationComplete h ↔ ∀ z₀ : E.domain.Point,
      ∃ γ : E.ConfigurationMotion h TimeInterval.all, γ.HasInitialState z₀ :=
  E.isComplete_iff_global_configurationMotions h

/-- Finite forward maximal lifetime requires leaving every compact admitted-state set. -/
theorem configurationMotion_not_remain_compact_near_sup
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder)
    {I : TimeInterval} (γ : E.ConfigurationMotion h I) (hmax : γ.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point, c < t.val →
      γ.admissibleHistory.stateHistory t ∈ K :=
  γ.not_remain_compact_near_sup hmax hI hK

/-- The corresponding compact-escape statement at a finite backward endpoint. -/
theorem configurationMotion_not_remain_compact_near_inf
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder)
    {I : TimeInterval} (γ : E.ConfigurationMotion h I) (hmax : γ.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point, t.val < c →
      γ.admissibleHistory.stateHistory t ∈ K :=
  γ.not_remain_compact_near_inf hmax hI hK

end EvolutionModelOn

namespace EvolutionModel

/-- The maximal configuration interval for the supplied second-order interpretation. -/
def maximalConfigurationInterval (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    (z₀ : E.domain.Point) : TimeInterval :=
  (E.onTangent Q hS).maximalConfigurationInterval h (E.tangentPoint Q hS z₀)

/-- The maximal configuration motion through the prescribed admitted state. -/
def maximalConfigurationMotion (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS)
    (z₀ : E.domain.Point) :
    E.ConfigurationMotion Q hS h (E.maximalConfigurationInterval Q hS h z₀) :=
  (E.onTangent Q hS).maximalConfigurationMotion h (E.tangentPoint Q hS z₀)

/-- The maximal configuration motion attains the supplied initial state. -/
theorem maximalConfigurationMotion_hasInitialState (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) (z₀ : E.domain.Point) :
    (E.maximalConfigurationMotion Q hS h z₀).HasInitialState (E.tangentPoint Q hS z₀) :=
  (E.onTangent Q hS).maximalConfigurationMotion_hasInitialState h (E.tangentPoint Q hS z₀)

/-- The constructed configuration motion has no proper extension. -/
theorem maximalConfigurationMotion_isMaximal (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) (z₀ : E.domain.Point) :
    (E.maximalConfigurationMotion Q hS h z₀).IsMaximal :=
  (E.onTangent Q hS).maximalConfigurationMotion_isMaximal h (E.tangentPoint Q hS z₀)

/-- Every configuration motion through the initial state is a restriction of this one. -/
theorem maximalConfigurationMotion_extends (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) (z₀ : E.domain.Point) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) (hγ : γ.HasInitialState (E.tangentPoint Q hS z₀)) :
    (E.maximalConfigurationMotion Q hS h z₀).Extends γ :=
  (E.onTangent Q hS).maximalConfigurationMotion_extends h (E.tangentPoint Q hS z₀) γ hγ

/-- Unique maximal configuration motion, stated directly for the common model object. -/
theorem existsUnique_maximal_configurationMotion (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) (z₀ : E.domain.Point) :
    ∃! p : (I : TimeInterval) × E.ConfigurationMotion Q hS h I,
      p.2.HasInitialState (E.tangentPoint Q hS z₀) ∧ p.2.IsMaximal :=
  (E.onTangent Q hS).existsUnique_maximal_configurationMotion h (E.tangentPoint Q hS z₀)

/-- The maximal extension property, stated directly for the common model. -/
theorem exists_maximal_configurationMotion_extending_all (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) (z₀ : E.domain.Point) :
    ∃ (I : TimeInterval) (γ : E.ConfigurationMotion Q hS h I),
      γ.HasInitialState (E.tangentPoint Q hS z₀) ∧ γ.IsMaximal ∧
        ∀ (J : TimeInterval) (δ : E.ConfigurationMotion Q hS h J),
          δ.HasInitialState (E.tangentPoint Q hS z₀) → γ.Extends δ :=
  (E.onTangent Q hS).exists_maximal_configurationMotion_extending_all h
    (E.tangentPoint Q hS z₀)

/-- Completeness with respect to the supplied configuration interpretation. -/
def IsConfigurationComplete (E : EvolutionModel) [E.field.IsC1] (Q : ConfigurationManifold)
    (hS : E.stateSpace = Q.tangentStateSpace) (h : E.IsSecondOrder Q hS) : Prop :=
  (E.onTangent Q hS).IsComplete h

/-- Global configuration motions characterize completeness for the common model. -/
theorem isConfigurationComplete_iff_global_motions (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) :
    E.IsConfigurationComplete Q hS h ↔ ∀ z₀ : E.domain.Point,
      ∃ γ : E.ConfigurationMotion Q hS h TimeInterval.all,
        γ.HasInitialState (E.tangentPoint Q hS z₀) := by
  cases E with
  | ofData S data =>
    cases hS
    exact data.isComplete_iff_global_configurationMotions h

/-- Finite forward maximal lifetime forces escape from compact sets of the
common admitted state manifold. -/
theorem configurationMotion_not_remain_compact_near_sup (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) (hmax : γ.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point, c < t.val →
      (E.configurationMotionEquiv Q hS h I γ).curve t ∈ K := by
  cases E with
  | ofData S data =>
    cases hS
    exact data.configurationMotion_not_remain_compact_near_sup h γ hmax hI hK

/-- The corresponding backward compact-escape result for the common model. -/
theorem configurationMotion_not_remain_compact_near_inf (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) (hmax : γ.IsMaximal)
    (hI : BddBelow (I.openSet : Set ℝ)) {K : Set E.domain.Point} (hK : IsCompact K) :
    ¬ ∃ c > sInf (I.openSet : Set ℝ), ∀ t : I.Point, t.val < c →
      (E.configurationMotionEquiv Q hS h I γ).curve t ∈ K := by
  cases E with
  | ofData S data =>
    cases hS
    exact data.configurationMotion_not_remain_compact_near_inf h γ hmax hI hK

end EvolutionModel
end AOCM
