/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.FirstIntegral
public import AOCM.Kinematics.ScalarMonotonicity

/-!
# Dissipation along general evolution motions

Nonpositive observable rate gives monotonicity along every motion. Under a
continuous nonnegative loss balance, equal endpoint energies force zero loss
throughout the intervening segment. Neither a tangent-state interpretation nor
a lower bound on the energy is required. Zero loss alone does not imply rest.

## Usage and hypotheses

If a C¹ observable has rate `−δ`, with `δ` continuous and nonnegative,
`EvolutionModel.dissipation_zero_on_Icc_of_energy_eq` forces zero loss
between equal-energy endpoints. If zero loss implies zero configuration
velocity, `SecondOrderField.configuration_constant_on_Icc_of_energy_eq`
gives a constant configuration there. An observable factoring through the
tangent state also yields a periodic-state obstruction via
`configuration_constant_of_periodic_state_of_factorization`.
The clock itself is never periodic. No energy lower bound is required;
convergence is a further question.

Sources: [Marsden and West, §§3.1.1–3.1.3](https://www.cds.caltech.edu/~marsden/bib/2001/09-MaWe2001/MaWe2001.pdf)
for forced variational mechanics, and
[López-Gordón, §10](https://arxiv.org/html/2107.03780) for Rayleigh dissipation.
The latter's resistance covector has the opposite sign to the applied force here.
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
