/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Energy
public import AOCM.Constraints.EquilibriumDomain
public import AOCM.Constraints.Forced
public import AOCM.Hamiltonian.ForcedNatural

/-!
# Forced equations and equilibria of the rod forest

The same potential, metric and residual generate the forced Lagrangian and
Hamiltonian descriptions. Drag and drive remain present. Rest criteria state
admission and vanishing drive explicitly, without assuming global existence
of any moving solution or stability of a critical configuration.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

/-- The natural Lagrangian built from the induced metric and supplied potential. -/
abbrev lagrangian : Lagrangian P.domain :=
  P.mechanicalModel.metric.naturalLagrangianOn P.potential P.baseDomain.covers_evolutionDomain

/-- The natural Hamiltonian on the corresponding admitted cotangent domain. -/
abbrev hamiltonian := P.mechanicalModel.metric.naturalHamiltonianOn P.potential

/-- Ideal Newtonian motions satisfy exactly the forced Euler–Lagrange equations. -/
theorem ideal_iff_forcedEulerLagrange {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.lagrangian.SatisfiesForcedEulerLagrange P.residual γ :=
  P.mechanicalModel.ideal_iff_forcedEulerLagrange P.potential
    P.baseDomain.covers_evolutionDomain P.residual P.potentialDecomposition.equation γ

/-- The same motions satisfy the action identity with the actual residual virtual work. -/
theorem ideal_iff_lagrangeDAlembert {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.lagrangian.SatisfiesLagrangeDAlembert P.residual γ :=
  P.mechanicalModel.ideal_iff_lagrangeDAlembert P.potential
    P.baseDomain.covers_evolutionDomain P.residual P.potentialDecomposition.equation γ

/-- Legendre transport preserves the drag and drive in the momentum equation. -/
theorem ideal_iff_forcedHamiltonian {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.hamiltonian.IsForcedMotion
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual)
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseLift γ) :=
  (P.ideal_iff_forcedEulerLagrange γ).trans
    (P.mechanicalModel.metric.naturalOn_forced_iff_hamiltonian P.potential P.residual γ)

/-- Every forced Hamiltonian motion reconstructs exactly one ideal constrained history. -/
theorem forcedHamiltonian_reconstruct_unique {I : TimeInterval}
    (σ : Hamiltonian.History P.configuration I)
    (hσ : P.hamiltonian.IsForcedMotion
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual) σ) :
    ∃! γ : AdmissibleHistory P.domain I,
      P.mechanicalModel.IsIdealMotion γ ∧
        (P.mechanicalModel.metric.naturalBranchOn P.potential).phaseLift γ = σ ∧
          ∀ t, γ.history t = P.configuration.phaseProjection (σ t) := by
  have hσ' : (P.mechanicalModel.metric.naturalBranchOn P.potential).hamiltonian.IsForcedMotion
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual) σ := by
    rwa [P.mechanicalModel.metric.naturalBranchOn_hamiltonian]
  obtain ⟨γ, hγ, _⟩ :=
    (P.mechanicalModel.metric.naturalBranchOn P.potential).forced_reconstruct_unique P.residual σ hσ'
  rw [P.mechanicalModel.metric.naturalBranchOn_restrictedLagrangian] at hγ
  refine ⟨γ, ⟨(P.ideal_iff_forcedEulerLagrange γ).mpr hγ.1, hγ.2⟩, ?_⟩
  intro δ hδ
  exact AdmissibleHistory.ext (fun t => (hδ.2.2 t).trans (hγ.2.2 t).symm)

/-- The actual Legendre lift is a bijection between the two solution families. -/
theorem forcedHamiltonian_history_bijection (I : TimeInterval) :
    Function.Bijective (fun γ : {γ : AdmissibleHistory P.domain I //
      P.mechanicalModel.IsIdealMotion γ} =>
      (⟨(P.mechanicalModel.metric.naturalBranchOn P.potential).phaseLift γ.val,
        (P.ideal_iff_forcedHamiltonian γ.val).mp γ.property⟩ :
        {σ : Hamiltonian.History P.configuration I // P.hamiltonian.IsForcedMotion
          ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual) σ})) := by
  constructor
  · intro γ δ h
    apply Subtype.ext
    apply AdmissibleHistory.ext
    intro t
    exact congrArg (fun σ : {σ : Hamiltonian.History P.configuration I //
      P.hamiltonian.IsForcedMotion
        ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual) σ} =>
      P.configuration.phaseProjection (σ.val t)) h
  · intro σ
    obtain ⟨γ, hγ, _⟩ := P.forcedHamiltonian_reconstruct_unique σ.val σ.property
    exact ⟨⟨γ, hγ.1⟩, Subtype.ext hγ.2.1⟩

/-- The forced Lagrangian description has exactly the constructed mechanical energy. -/
theorem lagrangian_energy (z : P.domain.Point) : P.lagrangian.energy z = P.energy z := by
  rw [P.mechanicalModel.metric.naturalOn_energy]
  rfl

/-- Hamiltonian energy agrees with the same mechanical energy under the actual Legendre map. -/
theorem hamiltonian_energy (z : P.domain.Point) :
    P.hamiltonian ((P.mechanicalModel.metric.naturalBranchOn P.potential).diffeo z) =
      P.energy z := by
  have he : (P.mechanicalModel.metric.naturalBranchOn P.potential).diffeo z =
      (⟨P.lagrangian.legendre z, z.property⟩ : P.baseDomain.phaseDomain.Point) :=
    Subtype.ext ((P.mechanicalModel.metric.naturalBranchOn P.potential).formula z)
  rw [he, P.mechanicalModel.metric.naturalHamiltonianOn_legendre_energy,
    P.lagrangian_energy]

/-- Viscous drag vanishes at rest; the drive is the only residual rest force. -/
theorem residual_rest_zero (t : ℝ) (q : P.configuration.Carrier)
    (hq : (t, P.constraint.toFun q) ∈ P.ambientBaseDomain.openSet)
    (hF : (P.drive.toFun
      (P.ambientState (P.domain.restStateAt t q hq))).comp
        (P.constraint.differential q) = 0) :
    P.residual.toFun (P.domain.restStateAt t q hq) = 0 := by
  change (Particles.linearDrag P.drag (P.constraint.differential q 0) +
    (show E r e →L[ℝ] ℝ from
      P.drive.toFun (P.ambientState (P.domain.restStateAt t q hq)))).comp
      (P.constraint.differential q) = 0
  rw [map_zero]
  simpa [Particles.linearDrag] using hF

/-- With no drive at rest, equilibrium on an admitted interval is constrained criticality. -/
theorem equilibriumOn_iff_critical (I : TimeInterval) (q : P.configuration.Carrier)
    (hq : ∀ t : I.Point, (t.val, P.constraint.toFun q) ∈ P.ambientBaseDomain.openSet)
    (hF : ∀ t : I.Point, (P.drive.toFun
      (P.ambientState (P.domain.restStateAt t.val q (hq t)))).comp
        (P.constraint.differential q) = 0) :
    P.mechanicalModel.IsEquilibriumOn I q ↔ ∀ t : I.Point,
      (P.ambientPotential.configurationDifferential t.val (P.constraint.toFun q)).comp
        (P.constraint.differential q) = 0 := by
  rw [P.mechanicalModel.equilibriumOn_iff_potentialCritical P.potentialDecomposition I q hq
    (fun t => P.residual_rest_zero t.val q (hq t) (hF t))]
  apply forall_congr'
  intro t
  erw [P.constraint.pullPotentialOn_differential P.ambientPotential
    P.admitted_nonempty t.val q (hq t)]

end AOCM.RodForest.MechanicalData
