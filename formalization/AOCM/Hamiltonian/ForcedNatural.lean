/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.ForcedReconstruction
public import AOCM.Hamiltonian.NaturalDomain
public import AOCM.Lagrangian.ForcedNatural

/-!
# Forced natural mechanics in Lagrangian and Hamiltonian variables

The natural metric branch covers every velocity and momentum fiber over the
declared open base domain. External force is transported at the inverse
Legendre state; no assumption that it is conservative is imposed.
-/

@[expose] public section

noncomputable section

namespace AOCM

namespace Lagrangian.Branch
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
  (B : L.Branch) (F : GeneralizedForceLaw B.domain)

/-- The actual forced action principle corresponds to forced Hamilton equations. -/
theorem lagrangeDAlembert_iff_hamiltonian {I : TimeInterval}
    (γ : AdmissibleHistory B.domain I) :
    B.restrictedLagrangian.SatisfiesLagrangeDAlembert F γ ↔
      B.hamiltonian.IsForcedMotion (B.phaseForce F) (B.phaseLift γ) :=
  (B.restrictedLagrangian.lagrangeDAlembert_iff_forcedEulerLagrange F γ).trans
    (B.forcedEulerLagrange_iff_hamiltonian F γ)

end Lagrangian.Branch

namespace MassMetric
variable {Q : ConfigurationManifold} {B : PotentialDomain Q}
  (g : MassMetric Q) (U : SmoothPotentialOn B) (F : GeneralizedForceLaw B.evolutionDomain)

/-- Natural forced Euler–Lagrange equations correspond on the entire declared base domain. -/
theorem naturalOn_forced_iff_hamiltonian {I : TimeInterval}
    (γ : AdmissibleHistory B.evolutionDomain I) :
    (g.naturalLagrangianOn U B.covers_evolutionDomain).SatisfiesForcedEulerLagrange F γ ↔
      (g.naturalHamiltonianOn U).IsForcedMotion
        ((g.naturalBranchOn U).phaseForce F) ((g.naturalBranchOn U).phaseLift γ) := by
  have h := (g.naturalBranchOn U).forcedEulerLagrange_iff_hamiltonian F γ
  rwa [g.naturalBranchOn_restrictedLagrangian, g.naturalBranchOn_hamiltonian] at h

/-- Newton, forced Euler–Lagrange and forced Hamilton motion describe the same histories. -/
theorem naturalOn_motion_iff_forcedHamiltonian {I : TimeInterval}
    (γ : AdmissibleHistory B.evolutionDomain I) :
    γ.IsMotion (U.newtonianModel B.covers_evolutionDomain F g g.leviCivita).model.law ↔
      (g.naturalHamiltonianOn U).IsForcedMotion
        ((g.naturalBranchOn U).phaseForce F) ((g.naturalBranchOn U).phaseLift γ) :=
  (g.naturalOn_forced_iff_motion U B.covers_evolutionDomain F γ).symm.trans
    (g.naturalOn_forced_iff_hamiltonian U F γ)

end MassMetric
end AOCM
