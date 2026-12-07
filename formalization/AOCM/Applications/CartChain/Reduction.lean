/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Energy
public import AOCM.Constraints.EquilibriumDomain
public import AOCM.Constraints.NaturalDomain
public import AOCM.Constraints.SecondVariationDomain

/-!
# Open-domain reduction and equilibria of the cart–pendulum model

The collision-singular potential uses the general pullback constructor. With
driving and drag absent, ideal motion is stationary action. With driving absent
but arbitrary nonnegative drag, equilibria are exactly constrained critical
points. No particular equilibrium, collision avoidance or stability is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Cartesian and constrained tangent models retain their canonical identifications.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark.Parameters
variable (P : Parameters)

/-- The application's potential is exactly the general open-domain pullback. -/
theorem potential_eq_pullback : P.potential =
    P.constraint.pullPotentialOn P.ambientPotential P.baseDomain.nonempty := by
  apply ContMDiffMap.ext
  intro x
  erw [P.constraint.pullPotentialOn_apply]
  rfl

/-- Switching off driving and drag eliminates the residual at all admitted states. -/
theorem ambientResidual_eq_zero (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0)
    (z : P.ambientDomain.Point) : P.ambientResidualValue z = 0 := by
  simp [ambientResidualValue, Particles.linearDrag, Particles.harmonicDrive, hA, hη]

/-- With driving off, drag vanishes at rest even when its coefficients are nonzero. -/
theorem residual_rest_zero (hA : P.driveAmplitude = 0) (t : ℝ)
    (q : P.configuration.Carrier) (hq : CollisionFree (P.constraint.toFun q)) :
    P.residual.toFun (P.domain.restStateAt t q hq) = 0 := by
  change (Particles.linearDrag P.drag (P.constraint.differential q 0) +
    Particles.harmonicDrive (coord 0 0) P.driveAmplitude P.driveFrequency t).comp
      (P.constraint.differential q) = 0
  rw [map_zero]
  simp [Particles.linearDrag, Particles.harmonicDrive, hA]

/-- The collision-excluding conservative cart–pendulum system has the reduced
natural variational model, with no new force or existence hypotheses. -/
theorem natural_reduction (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔
      (P.mechanicalModel.metric.naturalLagrangianOn P.potential
        P.baseDomain.covers_evolutionDomain).IsStationary γ := by
  have hF : ∀ z : P.domain.Point, P.mechanicalModel.applied z =
      -P.ambientPotential.configurationDifferential (P.domain.time z)
        (P.constraint.toFun (P.domain.configuration z)) := by
    intro z
    change -(show E →L[ℝ] ℝ from P.ambientPotential.configurationDifferential
      (P.domain.time z) (P.position z)) + P.ambientResidualValue (P.ambientState z) = _
    rw [P.ambientResidual_eq_zero hA hη, add_zero]
    rfl
  have h := P.mechanicalModel.natural_reductionOn P.ambientPotential P.baseDomain.nonempty
    (fun z => z.property) hF γ
  rw [P.potential_eq_pullback]
  exact h

/-- Without a drive, admitted equilibria are precisely constrained critical points.
The drag coefficients need not vanish. -/
theorem equilibrium_iff_critical (hA : P.driveAmplitude = 0)
    (q : P.configuration.Carrier) (hq : CollisionFree (P.constraint.toFun q)) :
    P.mechanicalModel.IsEquilibrium q ↔
      (P.potentialDifferential (P.constraint.toFun q)).comp (P.constraint.differential q) = 0 := by
  have h := P.mechanicalModel.equilibriumOn_iff_potentialCritical_at P.potentialDecomposition
    TimeInterval.all q (fun _ => hq) (fun t => P.residual_rest_zero hA t.val q hq)
    ⟨0, Set.mem_univ _⟩ (by
      intro t
      change P.potential.configurationDifferential t.val q =
        P.potential.configurationDifferential 0 q
      rw [P.potential_differential _ hq, P.potential_differential _ hq])
  change P.mechanicalModel.IsEquilibrium q ↔ P.potential.configurationDifferential 0 q = 0 at h
  rw [P.potential_differential _ hq] at h
  exact h

/-- The potential used in the minimum test is smooth only on the collision-free
constrained configuration slice. -/
theorem critical_minimum_test (q : P.configuration.Carrier)
    (hq : CollisionFree (P.constraint.toFun q))
    (hc : (P.potentialDifferential (P.constraint.toFun q)).comp
      (P.constraint.differential q) = 0) :
    let hne : ∃ r, ((0 : ℝ), r) ∈ P.baseDomain.openSet := ⟨q, hq⟩
    let V := P.potential.slice 0 hne
    let g := (P.baseDomain.sliceInclusion 0 hne).inducedMetric P.mechanicalModel.metric
    let qO : (P.baseDomain.sliceConfiguration 0 hne).Carrier := ⟨q, hq⟩
    ((∀ u : (P.baseDomain.sliceConfiguration 0 hne).Velocity qO, u ≠ 0 →
        0 < g.hessian V qO u u) →
      ∀ᶠ r in 𝓝 qO, r ≠ qO → V qO < V r) ∧
    (IsLocalMin V qO → ∀ u : (P.baseDomain.sliceConfiguration 0 hne).Velocity qO,
      0 ≤ g.hessian V qO u u) := by
  apply P.potential.slice_minimum_test
  rw [P.potential_differential _ hq]
  exact hc

/-- The seven physical constraint multipliers give the second-variation formula
on collision-free configurations, using the actual singular ambient potential. -/
theorem second_variation (q : P.configuration.Carrier)
    (hq : CollisionFree (P.constraint.toFun q)) (coeff : Fin 7 → ℝ)
    (hc : P.potentialDifferential (P.constraint.toFun q) =
      ∑ a, coeff a • (Parameters.constraints.{0} P).differential a (P.constraint.toFun q))
    (u w : P.configuration.Velocity q) :
    let hQ : ∃ r, ((0 : ℝ), r) ∈ P.baseDomain.openSet := ⟨q, hq⟩
    let hM : ∃ x, ((0 : ℝ), x) ∈ P.ambientBaseDomain.openSet := ⟨P.constraint.toFun q, hq⟩
    let gQ := (P.baseDomain.sliceInclusion 0 hQ).inducedMetric P.mechanicalModel.metric
    let gM := (P.ambientBaseDomain.sliceInclusion 0 hM).inducedMetric P.ambientMetric
    gQ.hessian (P.potential.slice 0 hQ) ⟨q, hq⟩ u w =
      gM.hessian (P.constraint.augmentedPotentialOn
        (Parameters.constraints.{0} P) P.ambientPotential 0 hM coeff)
        ⟨P.constraint.toFun q, hq⟩ (P.constraint.differential q u)
          (P.constraint.differential q w) := by
  have hc' : P.ambientPotential.configurationDifferential 0 (P.constraint.toFun q) =
      ∑ a, coeff a • (Parameters.constraints.{0} P).differential a (P.constraint.toFun q) := by
    rw [P.ambientPotential_differential 0 hq]
    exact hc
  have h := P.constraint.second_variationOn
    (Parameters.constraints.{0} P) P.ambientMetric P.ambientPotential
    P.baseDomain.nonempty 0 ⟨q, hq⟩ ⟨q, hq⟩ coeff hc' u w
  rw [← P.potential_eq_pullback] at h
  exact h

end AOCM.CartChainBenchmark.Parameters
