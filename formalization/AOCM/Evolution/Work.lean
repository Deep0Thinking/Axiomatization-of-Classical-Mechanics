/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.FirstIntegral
public import AOCM.Kinematics.ScalarIntegral

/-!
# Work along evolution motions

Power observables are integrated along actual motions of a general evolution
model. An energy-rate identity yields finite-interval work accounting and a
passive cyclic-work bound. No configuration or tangent-state interpretation,
global existence, or lower energy bound is assumed.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.EvolutionModel

variable (E : EvolutionModel)

/-- Work of a power observable along a motion between admitted times. -/
def work (P : E.domain.Point → ℝ) {I : TimeInterval} (η : E.Motion I)
    (a b : I.Point) : ℝ := I.integral (P ∘ η.curve) a b

/-- The integrated field balance includes the change in stored energy. -/
theorem work_balance (H Pin Pout δ : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ z, E.observableRate H z = Pin z - Pout z - δ z)
    {I : TimeInterval} (η : E.Motion I) (a b : I.Point) :
    E.work Pout η a b = E.work Pin η a b + H (η.curve a) - H (η.curve b) -
      E.work δ η a b :=
  TimeInterval.work_balance (H ∘ η.curve) (Pin ∘ η.curve) (Pout ∘ η.curve)
    (δ ∘ η.curve) (hH.comp η.curve.contMDiff)
    (hPin.comp η.curve.contMDiff.continuous) (hPout.comp η.curve.contMDiff.continuous)
    (hδ.comp η.curve.contMDiff.continuous)
    (fun t => (E.observableRate_on_motion H hH η t).trans (hbalance _)) a b

/-- Nonnegative dissipation bounds output by input and available stored energy. -/
theorem work_le_input_add_energy_drop (H Pin Pout δ : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ z, E.observableRate H z = Pin z - Pout z - δ z)
    (hnonneg : ∀ z, 0 ≤ δ z) {I : TimeInterval} (η : E.Motion I)
    (a b : I.Point) (hab : a.val ≤ b.val) :
    E.work Pout η a b ≤ E.work Pin η a b + H (η.curve a) - H (η.curve b) :=
  TimeInterval.work_le_input_add_energy_drop (H ∘ η.curve) (Pin ∘ η.curve)
    (Pout ∘ η.curve) (δ ∘ η.curve) (hH.comp η.curve.contMDiff)
    (hPin.comp η.curve.contMDiff.continuous) (hPout.comp η.curve.contMDiff.continuous)
    (hδ.comp η.curve.contMDiff.continuous)
    (fun t => (E.observableRate_on_motion H hH η t).trans (hbalance _))
    (fun _ => hnonneg _) a b hab

/-- Equal endpoint energy yields the passive cyclic-work bound. -/
theorem work_le_input_of_energy_eq (H Pin Pout δ : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H)
    (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
    (hbalance : ∀ z, E.observableRate H z = Pin z - Pout z - δ z)
    (hnonneg : ∀ z, 0 ≤ δ z) {I : TimeInterval} (η : E.Motion I)
    (a b : I.Point) (hab : a.val ≤ b.val) (hreturn : H (η.curve a) = H (η.curve b)) :
    E.work Pout η a b ≤ E.work Pin η a b := by
  simpa only [hreturn, add_sub_cancel_right] using
    E.work_le_input_add_energy_drop H Pin Pout δ hH hPin hPout hδ hbalance
      hnonneg η a b hab

end AOCM.EvolutionModel
