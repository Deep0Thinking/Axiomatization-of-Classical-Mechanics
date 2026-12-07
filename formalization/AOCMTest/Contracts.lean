/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Dynamics.MaximalMotion
public import AOCM.Hamiltonian.LegendreCorrespondence
public import AOCM.Hamiltonian.NaturalDomain
public import AOCM.Lagrangian.Conservation
public import AOCM.Lagrangian.EulerLagrange
public import AOCM.Particles.Identification
public import AOCM.Reference.Changes

/-!
# Contracts for central manuscript statements

These independently stated expected propositions protect the hypotheses and
conclusions of the manuscript's central correspondences. In particular, the
stationarity contracts state the action derivative, maximality states interval
extension, and the constraint contract states the ambient equation explicitly.
They supplement the name/admission baseline and the ordinary interface tests;
they do not certify every mathematical definition or every paper–Lean association.
-/

@[expose] public section

open scoped Manifold ContDiff
open AOCM

noncomputable section

-- Natural-mechanics correspondence admits potentials with excluded singular base points.
-- No potential on all of ℝ × Q, or extension smooth outside B, is required.
example {Q : ConfigurationManifold} (B : PotentialDomain Q) (g : MassMetric Q)
    (U : SmoothPotentialOn B) (w : B.phaseDomain.Point) :
    (g.naturalHamiltonianOn U) w =
      (1 / 2 : ℝ) * w.val.2.snd (g.sharp w.val.2.proj w.val.2.snd) +
        U ⟨(w.val.1, w.val.2.proj), w.property⟩ := by
  exact g.naturalHamiltonianOn_apply U w

example {Q : ConfigurationManifold} (B : PotentialDomain Q) (g : MassMetric Q)
    (U : SmoothPotentialOn B) {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hσ : (g.naturalHamiltonianOn U).IsMotion σ) :
    ∃! γ : AdmissibleHistory B.evolutionDomain I,
      γ.IsMotion (g.lawOfForce g.leviCivita
        (U.conservativeForce B.covers_evolutionDomain)) ∧
      (g.naturalLagrangianOn U B.covers_evolutionDomain).IsStationary γ ∧
      ∀ t, σ t = ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩ := by
  exact g.natural_reconstructOn U σ hσ

-- Unique maximal motion: uniqueness includes the interval, with no completeness premise.
example (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃! p : (I : TimeInterval) × Motion M I,
      (∃ t : p.1.Point, p.2.admissibleHistory.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : Motion M J),
        (∃ h : p.1.openSet ≤ J.openSet, ∀ t : p.1.Point,
          δ.admissibleHistory.history (TopologicalSpace.Opens.inclusion h t) =
            p.2.admissibleHistory.history t) → J.openSet = p.1.openSet := by
  simpa only [Motion.HasInitialState, Motion.IsMaximal, Motion.Extends] using
    existsUnique_maximal_motion M z₀

-- Every other motion through the state is a restriction of the selected motion.
example (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃ (I : TimeInterval) (γ : Motion M I),
      (∃ t : I.Point, γ.admissibleHistory.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : Motion M J),
        (∃ t : J.Point, δ.admissibleHistory.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ I.openSet, ∀ t : J.Point,
            γ.admissibleHistory.history (TopologicalSpace.Opens.inclusion h t) =
              δ.admissibleHistory.history t := by
  obtain ⟨I, γ, hinit, _, hext⟩ := exists_maximal_motion_extending_all M z₀
  exact ⟨I, γ, hinit, hext⟩

-- Euler–Lagrange correspondence uses the actual first variation.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet →
      ∀ V : Lagrangian.Variation γ a b,
        deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 = 0) ↔
      ∀ (φ : ConfigurationChart Q) (t : I.Point), γ.history t ∈ φ.chart.source →
        ∀ i : Fin Q.dim,
          I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
            L.partialX φ i (φ.stateChart D (γ.stateHistory t)) := by
  exact L.stationary_iff_eulerLagrange γ

-- A cyclic momentum is constant on a chart-contained subinterval, even when
-- the original stationary history leaves that chart elsewhere in its domain.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) {I J : TimeInterval} (γ : AdmissibleHistory D I)
    (hstationary : ∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet →
      ∀ V : Lagrangian.Variation γ a b,
        deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 = 0)
    (hJI : J.openSet ≤ I.openSet) (φ : ConfigurationChart Q) (i : Fin Q.dim)
    (hcyclic : ∀ z ∈ (φ.stateChart D).target, L.partialX φ i z = 0)
    (hchart : ∀ t : J.Point, γ.history (Set.inclusion hJI t) ∈ φ.chart.source)
    (s t : J.Point) :
    L.momentum (γ.stateHistory (Set.inclusion hJI s))
        (φ.coordinateVector i (γ.history (Set.inclusion hJI s))) =
      L.momentum (γ.stateHistory (Set.inclusion hJI t))
        (φ.coordinateVector i (γ.history (Set.inclusion hJI t))) := by
  obtain ⟨c, hc⟩ := L.cyclic_momentum_constantOn γ hstationary hJI φ i hcyclic hchart
  exact (hc s).trans (hc t).symm

-- Legendre reconstruction: a C¹ Hamiltonian history yields a unique C² configuration history.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    {L : Lagrangian D} (B : L.Branch) {I : TimeInterval}
    (σ : Hamiltonian.History Q I) (hσ : B.hamiltonian.IsMotion σ) :
    ∃! γ : AdmissibleHistory B.domain I,
      (∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet →
        ∀ V : Lagrangian.Variation γ a b,
          deriv (fun e => B.restrictedLagrangian.action a b (fun t => V.toFun (e, t))) 0 = 0) ∧
      B.phaseLift γ = σ ∧ ∀ t, γ.history t = Q.phaseProjection (σ t) := by
  exact B.reconstruct_unique σ hσ

-- Reference identification: observations are all local motions; connection agreement is local.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (g : MassMetric Q) (conn conn' : ReferenceConnection Q)
    (F F' : GeneralizedForceLaw D)
    (hF : F.IsVelocityIndependent) (hF' : F'.IsVelocityIndependent) :
    (∀ (I : TimeInterval) (γ : AdmissibleHistory D I),
      γ.IsMotion (g.lawOfForce conn F) ↔ γ.IsMotion (g.lawOfForce conn' F')) ↔
      (∀ q ∈ Set.range D.configuration, conn.difference conn' q = 0) ∧ F = F' := by
  rw [← SecondOrderField.eq_iff_same_motions]
  exact g.velocityIndependent_identification conn conn' F F' hF hF'

-- Mass identification: positivity and an existing compatible mass vector are explicit.
example {N d : ℕ} (hN : 0 < N) (hd : 0 < d) {I : TimeInterval}
    (γ : ConfigurationHistory (Particles.Configuration N d) I) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (hbalance : Particles.balanceOperator γ m = 0) :
    (∀ μ : Fin N → ℝ,
      ((∀ i, 0 < μ i) ∧ Particles.balanceOperator γ μ = 0) ↔
        ∃ c : ℝ, 0 < c ∧ μ = c • m) ↔
      Module.finrank ℝ (LinearMap.range (Particles.balanceOperator γ)) = N - 1 := by
  exact (Particles.positive_balance_kernel_iff hN hd γ m hm hbalance).trans
    (Particles.balance_kernel_rank_iff hN γ)

-- Constrained-motion correspondence constructs the continuous ambient reaction.
example (C : HolonomicNewtonianModel) {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    (∃ ρ : ForceHistory (C.constraint.mapHistory γ.history), ∀ t,
      C.constraint.virtualWork (γ.history t) (ρ.toFun t) = 0 ∧
      C.ambientMetric.flat ((C.constraint.mapHistory γ.history) t)
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) =
          C.appliedAlong γ t + ρ.toFun t) ↔
      ∀ t : I.Point,
        mfderiv 𝓘(ℝ, ℝ) C.configuration.evolutionModel γ.stateHistory t (1 : ℝ) =
          C.model.law.toFun (γ.stateHistory t) := by
  exact (C.ideal_iff_intrinsic γ).2
