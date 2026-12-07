/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.EvolutionResults
public import AOCM.Evolution.Continuation

/-!
# Evolution properties under the configuration-state correspondence

The state lift preserves and reflects initial states, extension, maximality,
and completeness. The second-order results therefore describe the same maximal
evolution as the generic state-manifold theory.
-/

@[expose] public section

noncomputable section

namespace AOCM
namespace Motion

variable {M : MechanicalModel} {I J : TimeInterval}

/-- The state lift preserves and reflects the prescribed initial state. -/
@[simp] theorem toEvolutionMotion_hasInitialState_iff (γ : Motion M I)
    (z₀ : M.domain.Point) :
    γ.toEvolutionMotion.HasInitialState z₀ ↔ γ.HasInitialState z₀ := Iff.rfl

/-- A configuration extension is exactly an extension of its full state lift. -/
@[simp] theorem toEvolutionMotion_extends_iff (δ : Motion M J) (γ : Motion M I) :
    δ.toEvolutionMotion.Extends γ.toEvolutionMotion ↔ δ.Extends γ := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, fun t => congrArg M.domain.configuration (he t)⟩
  · intro h
    exact ⟨h.choose, fun t => δ.state_eq_of_extends γ h t⟩

/-- The correspondence preserves and reflects maximality, including its domain. -/
@[simp] theorem toEvolutionMotion_isMaximal_iff (γ : Motion M I) :
    γ.toEvolutionMotion.IsMaximal ↔ γ.IsMaximal := by
  constructor
  · intro h J δ hδ
    exact h J δ.toEvolutionMotion ((toEvolutionMotion_extends_iff δ γ).mpr hδ)
  · intro h J η hη
    apply h J (ofEvolutionMotion η)
    apply (toEvolutionMotion_extends_iff _ γ).mp
    simpa only [toEvolutionMotion_ofEvolutionMotion] using hη

end Motion

namespace MechanicalModel

/-- The two constructions give the same maximal interval of physical time. -/
theorem maximalInterval_eq_evolution (M : MechanicalModel) (z₀ : M.domain.Point) :
    MaximalMotion.interval M z₀ = EvolutionModel.MaximalMotion.interval M.toEvolutionModel z₀ := by
  apply TimeInterval.ext
  ext t
  change (∃ I, ∃ γ : Motion M I, γ.HasInitialState z₀ ∧ t ∈ I.openSet) ↔
    ∃ I, ∃ η : M.toEvolutionModel.Motion I, η.HasInitialState z₀ ∧ t ∈ I.openSet
  constructor
  · rintro ⟨I, γ, hγ, ht⟩
    exact ⟨I, γ.toEvolutionMotion, hγ, ht⟩
  · rintro ⟨I, η, hη, ht⟩
    refine ⟨I, Motion.ofEvolutionMotion η, ?_, ht⟩
    rw [← Motion.toEvolutionMotion_hasInitialState_iff,
      Motion.toEvolutionMotion_ofEvolutionMotion]
    exact hη

/-- The lifted maximal configuration motion is the generic maximal state motion. -/
theorem maximalMotion_toEvolutionMotion (M : MechanicalModel) (z₀ : M.domain.Point) :
    (⟨MaximalMotion.interval M z₀, (MaximalMotion.motion M z₀).toEvolutionMotion⟩ :
      (I : TimeInterval) × M.toEvolutionModel.Motion I) =
      ⟨EvolutionModel.MaximalMotion.interval M.toEvolutionModel z₀,
        EvolutionModel.MaximalMotion.motion M.toEvolutionModel z₀⟩ := by
  apply (M.toEvolutionModel.existsUnique_maximal_motion z₀).unique
  · exact ⟨MaximalMotion.hasInitialState M z₀,
      (Motion.toEvolutionMotion_isMaximal_iff _).mpr (MaximalMotion.isMaximal M z₀)⟩
  · exact ⟨EvolutionModel.MaximalMotion.hasInitialState M.toEvolutionModel z₀,
      EvolutionModel.MaximalMotion.isMaximal M.toEvolutionModel z₀⟩

/-- Configuration completeness is exactly completeness of the common evolution. -/
theorem isComplete_iff_evolutionComplete (M : MechanicalModel) :
    M.IsComplete ↔ M.toEvolutionModel.IsComplete := by
  rw [M.isComplete_iff_global_motions, M.toEvolutionModel.isComplete_iff_global_motions]
  constructor
  · intro h z₀
    obtain ⟨γ, hγ⟩ := h z₀
    exact ⟨γ.toEvolutionMotion, hγ⟩
  · intro h z₀
    obtain ⟨η, hη⟩ := h z₀
    refine ⟨Motion.ofEvolutionMotion η, ?_⟩
    rw [← Motion.toEvolutionMotion_hasInitialState_iff,
      Motion.toEvolutionMotion_ofEvolutionMotion]
    exact hη

end MechanicalModel

namespace EvolutionModelOn

/-- The chosen second-order interpretation leaves completeness unchanged. -/
theorem isComplete_iff_evolutionComplete {Q : ConfigurationManifold}
    (E : EvolutionModelOn Q.tangentStateSpace) [E.field.IsC1] (h : E.IsSecondOrder) :
    E.IsComplete h ↔ E.toEvolutionModel.IsComplete :=
  MechanicalModel.isComplete_iff_evolutionComplete (E.secondOrderData h)

end EvolutionModelOn

namespace EvolutionModel

/-- Configuration-state correspondence preserves the initial admitted state. -/
theorem configurationMotionEquiv_hasInitialState_iff (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) (z₀ : E.domain.Point) :
    (E.configurationMotionEquiv Q hS h I γ).HasInitialState z₀ ↔
      γ.HasInitialState (E.tangentPoint Q hS z₀) := by
  cases E with
  | ofData S data =>
    cases hS
    exact Motion.toEvolutionMotion_hasInitialState_iff γ z₀

/-- Configuration-state correspondence preserves and reflects extensions. -/
theorem configurationMotionEquiv_extends_iff (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I J : TimeInterval}
    (δ : E.ConfigurationMotion Q hS h J) (γ : E.ConfigurationMotion Q hS h I) :
    (E.configurationMotionEquiv Q hS h J δ).Extends
      (E.configurationMotionEquiv Q hS h I γ) ↔ δ.Extends γ := by
  cases E with
  | ofData S data =>
    cases hS
    exact Motion.toEvolutionMotion_extends_iff δ γ

/-- Configuration-state correspondence preserves and reflects maximality. -/
theorem configurationMotionEquiv_isMaximal_iff (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) {I : TimeInterval}
    (γ : E.ConfigurationMotion Q hS h I) :
    (E.configurationMotionEquiv Q hS h I γ).IsMaximal ↔ γ.IsMaximal := by
  cases E with
  | ofData S data =>
    cases hS
    exact Motion.toEvolutionMotion_isMaximal_iff γ

/-- Completeness belongs to the evolution model, independently of its configuration description. -/
theorem isConfigurationComplete_iff_isComplete (E : EvolutionModel) [E.field.IsC1]
    (Q : ConfigurationManifold) (hS : E.stateSpace = Q.tangentStateSpace)
    (h : E.IsSecondOrder Q hS) :
    E.IsConfigurationComplete Q hS h ↔ E.IsComplete := by
  cases E with
  | ofData S data =>
    cases hS
    exact data.isComplete_iff_evolutionComplete h

end EvolutionModel
end AOCM
