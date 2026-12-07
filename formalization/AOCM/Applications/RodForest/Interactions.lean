/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.InteractionPotential
public import AOCM.Models.ParticleComponents

/-!
# Finite spring and gravitational interaction data

The interaction graphs may contain cycles. Only the specified spring and
inverse-distance pairs are excluded from the admitted domain. The supplied
position witnesses simultaneous compatibility with those exclusions.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest

/-- Physical coefficients and selected interactions, before constructing any dynamics.
`weight` is the prescribed coefficient of vertical gravitational potential;
`coupling` is the prescribed attractive inverse-distance coefficient. -/
structure Interactions (N : ℕ) where
  groundStiffness : Fin N → ℝ
  groundStiffness_nonneg : ∀ i, 0 ≤ groundStiffness i
  groundCenter : Fin N → ℝ
  weight : Fin N → ℝ
  springCount : ℕ
  springEnds : Fin springCount → Fin N × Fin N
  springStiffness : Fin springCount → ℝ
  springStiffness_nonneg : ∀ j, 0 ≤ springStiffness j
  springLength : Fin springCount → ℝ
  springLength_nonneg : ∀ j, 0 ≤ springLength j
  gravityCount : ℕ
  gravityEnds : Fin gravityCount → Fin N × Fin N
  coupling : Fin gravityCount → ℝ
  coupling_nonneg : ∀ j, 0 ≤ coupling j

namespace Interactions
variable {N : ℕ} (P : Interactions N)

/-- Exactly the pairs whose nonzero separation is required by the chosen formulas. -/
def excludedPairs : Finset (Fin N × Fin N) :=
  Finset.univ.image P.springEnds ∪ Finset.univ.image P.gravityEnds

/-- The common interaction domain, constructed using an actual admitted position. -/
abbrev baseDomain (x₀ : Particles.ConfigurationSpace N 3)
    (hx₀ : Particles.AvoidsPairs P.excludedPairs x₀) :=
  Particles.pairDomain P.excludedPairs x₀ hx₀

variable (x₀ : Particles.ConfigurationSpace N 3)
  (hx₀ : Particles.AvoidsPairs P.excludedPairs x₀)

/-- Each selected spring separation is nonzero throughout the declared domain. -/
theorem spring_nonzero (j : Fin P.springCount) (x : (P.baseDomain x₀ hx₀).Point) :
    Particles.separation (P.springEnds j).1 (P.springEnds j).2 x.val.2 ≠ 0 :=
  x.property _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))

/-- Each selected gravitational separation is nonzero throughout the declared domain. -/
theorem gravity_nonzero (j : Fin P.gravityCount) (x : (P.baseDomain x₀ hx₀).Point) :
    Particles.separation (P.gravityEnds j).1 (P.gravityEnds j).2 x.val.2 ≠ 0 :=
  x.property _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))

/-- Ground springs and uniform vertical gravitational potentials. -/
def groundPotential (i : Fin N) : SmoothPotentialOn (P.baseDomain x₀ hx₀) :=
  (Cartesian.scalarSpringPotential _ (Particles.coordinate i 0)
    (P.groundStiffness i) (P.groundCenter i)).add
    (Cartesian.potentialOfConfiguration _
      (fun x => P.weight i * Particles.coordinate i 2 x)
      (fun _ => (contDiff_const.mul (Particles.coordinate i 2).contDiff).contDiffAt))

/-- One specified central spring, without a smooth extension through coincidence. -/
def springPotential (j : Fin P.springCount) : SmoothPotentialOn (P.baseDomain x₀ hx₀) :=
  Cartesian.centralSpringPotential _
    (Particles.separation (P.springEnds j).1 (P.springEnds j).2)
    (P.springStiffness j) (P.springLength j) (P.spring_nonzero x₀ hx₀ j)

/-- One specified attractive inverse-distance interaction. -/
def gravityPotential (j : Fin P.gravityCount) : SmoothPotentialOn (P.baseDomain x₀ hx₀) :=
  Cartesian.inverseDistancePotential _
    (Particles.separation (P.gravityEnds j).1 (P.gravityEnds j).2)
    (P.coupling j) (P.gravity_nonzero x₀ hx₀ j)

/-- Assemble the actual interaction potential from the finite physical data. -/
def potential : SmoothPotentialOn (P.baseDomain x₀ hx₀) :=
  ((SmoothPotentialOn.sum Finset.univ (P.groundPotential x₀ hx₀)).add
    (SmoothPotentialOn.sum Finset.univ (P.springPotential x₀ hx₀))).add
    (SmoothPotentialOn.sum Finset.univ (P.gravityPotential x₀ hx₀))

/-- The assembled object evaluates to the stipulated physical potential, term by term. -/
theorem potential_apply (x : (P.baseDomain x₀ hx₀).Point) :
    P.potential x₀ hx₀ x =
      (∑ i, (P.groundStiffness i / 2 *
        (Particles.coordinate i 0 x.val.2 - P.groundCenter i) ^ 2 +
          P.weight i * Particles.coordinate i 2 x.val.2)) +
      (∑ j, P.springStiffness j / 2 *
        (‖Particles.separation (P.springEnds j).1 (P.springEnds j).2 x.val.2‖ -
          P.springLength j) ^ 2) +
      ∑ j, -(P.coupling j) /
        ‖Particles.separation (P.gravityEnds j).1 (P.gravityEnds j).2 x.val.2‖ := by
  simp [potential, groundPotential, springPotential, gravityPotential,
    SmoothPotentialOn.add, SmoothPotentialOn.sum, Cartesian.scalarSpringPotential,
    Cartesian.centralSpringPotential, Cartesian.inverseDistancePotential,
    Cartesian.potentialOfConfiguration, SmoothPotentialOn.ofFormula,
    Interaction.quadratic, Interaction.centralSpring, Interaction.inverseDistance]

private theorem add_timeDerivative {Q : ConfigurationManifold} {B : PotentialDomain Q}
    (U V : SmoothPotentialOn B) (t : ℝ) (q : Q.Carrier) (hq : (t, q) ∈ B.openSet) :
    (U.add V).timeDerivative t q = U.timeDerivative t q + V.timeDerivative t q := by
  have he : U.add V = SmoothPotentialOn.sum Finset.univ ![U, V] := by
    apply ContMDiffMap.ext
    intro x
    simp [SmoothPotentialOn.add, SmoothPotentialOn.sum, Fin.sum_univ_succ]
  rw [he, SmoothPotentialOn.sum_timeDerivative _ _ t q hq]
  simp [Fin.sum_univ_succ]

/-- Every supplied interaction has fixed coefficients, hence no explicit time dependence. -/
theorem potential_timeDerivative (t : ℝ) (q : (Particles.Configuration N 3).Carrier)
    (hq : (t, q) ∈ (P.baseDomain x₀ hx₀).openSet) :
    (P.potential x₀ hx₀).timeDerivative t q = 0 := by
  unfold potential
  erw [add_timeDerivative (Q := Particles.Configuration N 3) _ _ t q hq,
    add_timeDerivative (Q := Particles.Configuration N 3) _ _ t q hq]
  erw [SmoothPotentialOn.sum_timeDerivative _ _ t q hq,
    SmoothPotentialOn.sum_timeDerivative _ _ t q hq,
    SmoothPotentialOn.sum_timeDerivative _ _ t q hq]
  have hg (i : Fin N) : (P.groundPotential x₀ hx₀ i).timeDerivative t q = 0 := by
    unfold groundPotential
    erw [add_timeDerivative _ _ t q hq,
      Cartesian.scalarSpringPotential_timeDerivative _ _ _ _ t q hq,
      Cartesian.potentialOfConfiguration_timeDerivative _ _ _ t q hq]
    exact zero_add 0
  have hs (j : Fin P.springCount) : (P.springPotential x₀ hx₀ j).timeDerivative t q = 0 :=
    Cartesian.centralSpringPotential_timeDerivative _ _ _ _ _ t q hq
  have hi (j : Fin P.gravityCount) : (P.gravityPotential x₀ hx₀ j).timeDerivative t q = 0 :=
    Cartesian.inverseDistancePotential_timeDerivative _ _ _ _ t q hq
  simp only [hg, hs, hi, Finset.sum_const_zero, add_zero]

end Interactions
end AOCM.RodForest
