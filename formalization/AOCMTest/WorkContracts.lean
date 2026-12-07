/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.Work

/-!
# General-state contracts for finite-interval work

The conclusions use ordinary interval integrals and the rate hypothesis uses
the manifold differential itself. No configuration manifold, mass metric,
force law, or lower bound on stored energy is supplied.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.WorkContracts

open AOCM

variable {S : StateManifold} (E : EvolutionModelOn S)
  (H Pin Pout δ : E.domain.Point → ℝ)
  (hH : ContMDiff S.extendedModel 𝓘(ℝ, ℝ) 1 H)
  (hPin : Continuous Pin) (hPout : Continuous Pout) (hδ : Continuous δ)
  (hbalance : ∀ z, mfderiv S.extendedModel 𝓘(ℝ, ℝ) H z (E.field.toFun z) =
    Pin z - Pout z - δ z)
  {I : TimeInterval} (η : E.toEvolutionModel.Motion I)

/-- The work identity retains the actual time-extended motion and energy endpoints. -/
example (a b : I.Point) :
    (∫ t in a.val..b.val, I.extend (Pout ∘ η.curve) t) =
      (∫ t in a.val..b.val, I.extend (Pin ∘ η.curve) t) +
        H (η.curve a) - H (η.curve b) -
          (∫ t in a.val..b.val, I.extend (δ ∘ η.curve) t) :=
  E.toEvolutionModel.work_balance H Pin Pout δ hH hPin hPout hδ hbalance η a b

/-- Stored-energy release is retained in the bound when endpoint energy differs. -/
example (hnonneg : ∀ z, 0 ≤ δ z) (a b : I.Point) (hab : a.val ≤ b.val) :
    (∫ t in a.val..b.val, I.extend (Pout ∘ η.curve) t) ≤
      (∫ t in a.val..b.val, I.extend (Pin ∘ η.curve) t) +
        H (η.curve a) - H (η.curve b) :=
  E.toEvolutionModel.work_le_input_add_energy_drop H Pin Pout δ hH hPin hPout hδ
    hbalance hnonneg η a b hab

/-- The cyclic bound needs equality of stored energy, not equality of a position projection. -/
example (hnonneg : ∀ z, 0 ≤ δ z) (a b : I.Point) (hab : a.val ≤ b.val)
    (hreturn : H (η.curve a) = H (η.curve b)) :
    (∫ t in a.val..b.val, I.extend (Pout ∘ η.curve) t) ≤
      (∫ t in a.val..b.val, I.extend (Pin ∘ η.curve) t) :=
  E.toEvolutionModel.work_le_input_of_energy_eq H Pin Pout δ hH hPin hPout hδ
    hbalance hnonneg η a b hab hreturn

/-- Equal endpoints give zero work even without a power regularity assumption. -/
example (P : E.domain.Point → ℝ) (a : I.Point) :
    E.toEvolutionModel.work P η a a = 0 := by
  simp only [EvolutionModel.work, TimeInterval.integral, intervalIntegral.integral_same]

end AOCMTest.WorkContracts
