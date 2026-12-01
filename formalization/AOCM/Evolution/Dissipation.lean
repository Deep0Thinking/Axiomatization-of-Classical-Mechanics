module

public import AOCM.Evolution.FirstIntegral
public import AOCM.Kinematics.ScalarMonotonicity

/-!
# Dissipation along general evolution motions

Nonpositive observable rate gives monotonicity along every motion. Under a
continuous nonnegative loss balance, equal endpoint energies force zero loss
throughout the intervening segment. Neither a tangent-state interpretation nor
a lower bound on the energy is required. Zero loss alone does not imply rest.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.EvolutionModel

variable (E : EvolutionModel)

/-- A nonpositive observable rate gives nonincreasing energy along any state motion. -/
theorem energy_antitone (H : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H)
    (hrate : ∀ z, E.observableRate H z ≤ 0)
    {I : TimeInterval} (η : E.Motion I) : Antitone (H ∘ η.curve) :=
  TimeInterval.antitone_of_scalarDeriv_nonpos (H ∘ η.curve)
    (hH.comp η.curve.contMDiff)
    (fun t => (E.observableRate_on_motion H hH η t).trans_le (hrate _))

/-- `prop:energy-return-dissipation`: equal endpoint energies force continuous nonnegative loss to vanish along the
whole intervening segment of a general state motion, including both endpoints. -/
theorem dissipation_zero_on_Icc_of_energy_eq (H δ : E.domain.Point → ℝ)
    (hH : ContMDiff E.stateSpace.extendedModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, E.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    {I : TimeInterval} (η : E.Motion I) (s t : I.Point) (hst : s.val < t.val)
    (hreturn : H (η.curve s) = H (η.curve t)) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → δ (η.curve u) = 0 :=
  TimeInterval.dissipation_zero_on_Icc_of_energy_eq (H ∘ η.curve)
    (δ ∘ η.curve) (hH.comp η.curve.contMDiff)
    (hδ.comp η.curve.contMDiff.continuous)
    (fun u => (E.observableRate_on_motion H hH η u).trans (hbalance _))
    (fun _ => hnonneg _) s t hst hreturn

end AOCM.EvolutionModel
