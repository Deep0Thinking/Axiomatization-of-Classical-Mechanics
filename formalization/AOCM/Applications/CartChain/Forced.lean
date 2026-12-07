/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Energy
public import AOCM.Constraints.Forced
public import AOCM.Constraints.Rayleigh
public import AOCM.Hamiltonian.ForcedNatural
public import AOCM.Models.ParticleDissipation

/-!
# Forced formulations of the driven, damped cart–pendulum chain

All five masses, seven constraints, collision exclusions, drag and driving
remain those of the constructed benchmark. The induced kinetic metric and
restricted potential give equivalent forced variational and Hamiltonian
descriptions. The Rayleigh potential reproduces the existing viscous loss;
the drive remains an independent external force.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Every reduced covector acts on the actual tangent space of the constraint manifold.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark.Parameters
variable (P : Parameters)

/-- Kinetic energy minus the declared collision-free potential. -/
abbrev lagrangian : Lagrangian P.domain :=
  P.mechanicalModel.metric.naturalLagrangianOn P.potential P.baseDomain.covers_evolutionDomain

/-- The full driven and damped model satisfies exactly the forced Euler–Lagrange equations. -/
theorem ideal_iff_forcedEulerLagrange {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.lagrangian.SatisfiesForcedEulerLagrange P.residual γ :=
  P.mechanicalModel.ideal_iff_forcedEulerLagrange P.potential
    P.baseDomain.covers_evolutionDomain P.residual P.potentialDecomposition.equation γ

/-- The same motions satisfy the action principle with the full residual virtual work. -/
theorem ideal_iff_lagrangeDAlembert {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ P.lagrangian.SatisfiesLagrangeDAlembert P.residual γ :=
  P.mechanicalModel.ideal_iff_lagrangeDAlembert P.potential
    P.baseDomain.covers_evolutionDomain P.residual P.potentialDecomposition.equation γ

/-- Legendre transport retains the drag and drive in the momentum equation. -/
theorem ideal_iff_forcedHamiltonian {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔
      (P.mechanicalModel.metric.naturalHamiltonianOn P.potential).IsForcedMotion
        ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual)
        ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseLift γ) :=
  (P.ideal_iff_forcedEulerLagrange γ).trans
    (P.mechanicalModel.metric.naturalOn_forced_iff_hamiltonian P.potential P.residual γ)

/-- Particlewise viscous dissipation restricted through the constraint tangent map. -/
def rayleigh : RayleighPotential P.domain :=
  P.constraint.pullRayleigh P.domain P.ambientDomain (fun z => z.property)
    (Particles.rayleighPotential P.ambientDomain P.drag)

/-- The reduced potential uses all five actual ambient speeds. -/
theorem rayleigh_apply (z : P.domain.Point) :
    P.rayleigh z = (1 / 2 : ℝ) * ∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2 := by
  exact Particles.rayleighPotential_apply P.ambientDomain P.drag (P.ambientState z)

/-- The parameter assumptions make the reduced dissipation nonnegative, including zero drag. -/
theorem rayleigh_nonnegative (z : P.domain.Point) : 0 ≤ P.rayleigh z :=
  Particles.rayleighPotential_nonnegative P.ambientDomain P.drag P.drag_nonneg (P.ambientState z)

/-- The full residual is Rayleigh drag plus the independently prescribed drive. -/
theorem residual_rayleigh_drive (z : P.domain.Point) :
    P.residual.toFun z = P.rayleigh.force.toFun z +
      (Particles.harmonicDrive (coord 0 0) P.driveAmplitude P.driveFrequency (P.domain.time z)).comp
        (P.constraint.differential (P.domain.configuration z)) := by
  change P.residual.toFun z =
    (P.constraint.pullRayleigh P.domain P.ambientDomain (fun z => z.property)
      (Particles.rayleighPotential P.ambientDomain P.drag)).force.toFun z + _
  rw [P.constraint.pullRayleigh_force, Particles.rayleighPotential_force]
  change (Particles.linearDrag P.drag (P.velocity z) +
    Particles.harmonicDrive (coord 0 0) P.driveAmplitude P.driveFrequency (P.domain.time z)).comp
      (P.constraint.differential (P.domain.configuration z)) = _
  rw [ContinuousLinearMap.add_comp]
  rfl

/-- The exact energy rate is supplied driving power minus twice Rayleigh dissipation. -/
theorem energy_balance_rayleigh (z : P.domain.Point) :
    P.model.law.observableRate P.energy z =
      P.drive (P.domain.time z) * coord 0 0 (P.velocity z) - 2 * P.rayleigh z := by
  rw [P.energy_balance, P.rayleigh_apply]
  ring

/-- The new natural Lagrangian has exactly the benchmark's existing mechanical energy. -/
theorem lagrangian_energy (z : P.domain.Point) : P.lagrangian.energy z = P.energy z := by
  rw [P.mechanicalModel.metric.naturalOn_energy]
  rfl

/-- The force-containing variational principle retains the benchmark's energy balance. -/
theorem forced_variational_energy_balance {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I)
    (hγ : P.lagrangian.SatisfiesLagrangeDAlembert P.residual γ) (t : I.Point) :
    I.scalarDeriv (P.energy ∘ γ.stateHistory) t =
      P.drive t.val * coord 0 0 (P.velocity (γ.stateHistory t)) -
        2 * P.rayleigh (γ.stateHistory t) := by
  have hm := (P.mechanicalModel.ideal_iff_intrinsic γ).2.mp
    ((P.ideal_iff_lagrangeDAlembert γ).mpr hγ)
  rw [P.model.law.observableRate_on_motion P.energy
    (P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric) γ hm,
    P.energy_balance_rayleigh]
  rfl

/-- The Hamiltonian and the original mechanical energy agree under the metric Legendre map. -/
theorem hamiltonian_energy (z : P.domain.Point) :
    (P.mechanicalModel.metric.naturalHamiltonianOn P.potential)
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).diffeo z) = P.energy z := by
  have he : (P.mechanicalModel.metric.naturalBranchOn P.potential).diffeo z =
      (⟨P.lagrangian.legendre z, z.property⟩ : P.baseDomain.phaseDomain.Point) :=
    Subtype.ext ((P.mechanicalModel.metric.naturalBranchOn P.potential).formula z)
  rw [he, P.mechanicalModel.metric.naturalHamiltonianOn_legendre_energy,
    P.lagrangian_energy]

/-- The forced Hamiltonian description has the same driving-minus-dissipation balance. -/
theorem forced_hamiltonian_energy_balance {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I)
    (hγ : (P.mechanicalModel.metric.naturalHamiltonianOn P.potential).IsForcedMotion
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseForce P.residual)
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).phaseLift γ)) (t : I.Point) :
    I.scalarDeriv (fun s => (P.mechanicalModel.metric.naturalHamiltonianOn P.potential)
      ((P.mechanicalModel.metric.naturalBranchOn P.potential).diffeo (γ.stateHistory s))) t =
        P.drive t.val * coord 0 0 (P.velocity (γ.stateHistory t)) -
          2 * P.rayleigh (γ.stateHistory t) := by
  simp_rw [P.hamiltonian_energy]
  exact P.forced_variational_energy_balance γ
    ((P.ideal_iff_lagrangeDAlembert γ).mp ((P.ideal_iff_forcedHamiltonian γ).mpr hγ)) t

end AOCM.CartChainBenchmark.Parameters
