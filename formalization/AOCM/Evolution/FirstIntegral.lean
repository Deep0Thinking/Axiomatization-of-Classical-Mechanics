/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.LocalMotion
public import AOCM.Kinematics.ScalarDerivative

/-!
# First integrals of an evolution model

An observable is a real-valued function on the admitted time–state domain.
Its derivative along the evolution field vanishes exactly when it is constant
along every motion when the observable is C¹. The converse uses the local existence
carried by the model; the forward proof uses only the motion equation. No configuration-space,
force, Lagrangian, or Hamiltonian structure is required.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

namespace EvolutionField

variable {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)

/-- The derivative of an observable in the direction of the evolution field. -/
def observableRate (H : D.Point → ℝ) (z : D.Point) : ℝ :=
  mfderiv S.extendedModel 𝓘(ℝ, ℝ) H z (Γ.toFun z)

/-- A C¹ observable whose derivative along the field vanishes at every admitted state. -/
def IsFirstIntegral (H : D.Point → ℝ) : Prop :=
  ContMDiff S.extendedModel 𝓘(ℝ, ℝ) 1 H ∧ ∀ z, Γ.observableRate H z = 0

end EvolutionField

namespace EvolutionModel

variable (E : EvolutionModel)

/-- The derivative of an observable along the model's evolution field. -/
abbrev observableRate (H : E.domain.Point → ℝ) (z : E.domain.Point) : ℝ :=
  E.field.observableRate H z

/-- A C¹ observable with zero rate throughout the model's admitted domain. -/
abbrev IsFirstIntegral (H : E.domain.Point → ℝ) : Prop :=
  E.field.IsFirstIntegral H

/-- The chain rule identifies the measured rate along a motion with the field rate. -/
theorem observableRate_on_motion (H : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H)
    {I : TimeInterval} (η : E.Motion I) (t : I.Point) :
    TimeInterval.scalarDeriv (H ∘ η.curve) t = E.observableRate H (η.curve t) := by
  have h := mfderiv_comp_apply t (hH.mdifferentiable (by norm_num) (η.curve t))
    (η.curve.contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
  change TimeInterval.scalarDeriv (H ∘ η.curve) t =
    mfderiv E.stateSpace.extendedModel 𝓘(ℝ, ℝ) H (η.curve t)
      (mfderiv 𝓘(ℝ, ℝ) E.stateSpace.extendedModel η.curve t (1 : ℝ)) at h
  rw [η.equation t] at h
  exact h

/-- A first integral is constant along every motion, using only its governing equation. -/
theorem firstIntegral_constant_on_motion (H : E.domain.Point → ℝ)
    (hH : E.IsFirstIntegral H) {I : TimeInterval} (η : E.Motion I) :
    ∀ s t, H (η.curve s) = H (η.curve t) := by
  apply (TimeInterval.scalarDeriv_zero_iff_constant _ (hH.1.comp η.curve.contMDiff)).mp
  intro t
  rw [E.observableRate_on_motion H hH.1 η t]
  exact hH.2 _

/-- A C¹ observable is a first integral exactly when it is constant along all motions
on all nonempty open time intervals. Local existence supplies a motion through each state. -/
theorem firstIntegral_iff_constant_on_motions (H : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H) :
    E.IsFirstIntegral H ↔ ∀ (I : TimeInterval) (η : E.Motion I),
      ∀ s t, H (η.curve s) = H (η.curve t) := by
  constructor
  · intro h I η
    exact E.firstIntegral_constant_on_motion H h η
  · intro h
    refine ⟨hH, fun z => ?_⟩
    obtain ⟨I, η, t, ht⟩ := E.exists_motion_through z
    have hd := (TimeInterval.scalarDeriv_zero_iff_constant _
      (hH.comp η.curve.contMDiff)).mpr (h I η)
    have hh := hd t
    rw [E.observableRate_on_motion H hH η t, ht] at hh
    exact hh

end EvolutionModel

end AOCM
