/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Pendulum.QuadraticDrag
public import AOCM.Constraints.Forced
public import AOCM.Hamiltonian.ForcedNatural

/-!
# Forced variational mechanics with genuinely C¹ quadratic drag

The unit-circle pendulum keeps its original force at rest. Its smooth
kinetic-minus-gravity Lagrangian and C¹ drag covector give the same ideal
motions and cubic energy loss as the force model. No C² force hypothesis is
introduced by the variational or Legendre correspondence.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.QuadraticDragPendulum
open Pendulum (configuration domain)

/-- The gravitational potential on the full circle base domain. -/
def potentialOn (g c : ℝ) : SmoothPotentialOn (PotentialDomain.full configuration) :=
  ((mechanicalModel g c).pullPotential (ambientPotential g)).restrictTo
    (PotentialDomain.full configuration)

/-- Restricting the global potential to the full base changes no derivative. -/
theorem potentialOn_differential (g c t : ℝ) (q : configuration.Carrier) :
    (potentialOn g c).configurationDifferential t q =
      (decomposition g c).potential.configurationDifferential t q := by
  unfold DomainPotential.configurationDifferential Potential.configurationDifferential
  rw [show (potentialOn g c).extend =
    ((mechanicalModel g c).pullPotential (ambientPotential g)) from
      SmoothPotential.restrictTo_full_extend _]
  rfl

/-- The original kinetic and gravitational Lagrangian, with drag kept external. -/
abbrev lagrangian (g c : ℝ) : Lagrangian domain :=
  (mechanicalModel g c).metric.naturalLagrangianOn (potentialOn g c)
    (fun _ => Set.mem_univ _)

/-- The force split uses the actual C¹ drag covector, including at zero angular rate. -/
theorem force_split (g c : ℝ) (z : domain.Point) :
    (mechanicalModel g c).inducedForce.toFun z =
      -(potentialOn g c).configurationDifferential (domain.time z) (domain.configuration z) +
        (show configuration.Covector (domain.configuration z) from
          (dragModel c).inducedForce.toFun z) := by
  rw [potentialOn_differential]
  exact (decomposition g c).equation z

/-- Forced Euler–Lagrange and ideal constrained motions are equivalent for the C¹ model. -/
theorem ideal_iff_forcedEulerLagrange (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    (mechanicalModel g c).IsIdealMotion γ ↔
      (lagrangian g c).SatisfiesForcedEulerLagrange (dragModel c).inducedForce γ :=
  (mechanicalModel g c).ideal_iff_forcedEulerLagrange (potentialOn g c)
    (fun _ => Set.mem_univ _) (dragModel c).inducedForce (force_split g c) γ

/-- The actual forced action principle also accepts the unsmoothed C¹ drag. -/
theorem ideal_iff_lagrangeDAlembert (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    (mechanicalModel g c).IsIdealMotion γ ↔
      (lagrangian g c).SatisfiesLagrangeDAlembert (dragModel c).inducedForce γ :=
  (mechanicalModel g c).ideal_iff_lagrangeDAlembert (potentialOn g c)
    (fun _ => Set.mem_univ _) (dragModel c).inducedForce (force_split g c) γ

/-- Legendre transport preserves the same C¹ damped pendulum motion. -/
theorem ideal_iff_forcedHamiltonian (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    (mechanicalModel g c).IsIdealMotion γ ↔
      ((mechanicalModel g c).metric.naturalHamiltonianOn (potentialOn g c)).IsForcedMotion
        (((mechanicalModel g c).metric.naturalBranchOn (potentialOn g c)).phaseForce
          (dragModel c).inducedForce)
        (((mechanicalModel g c).metric.naturalBranchOn (potentialOn g c)).phaseLift γ) :=
  (ideal_iff_forcedEulerLagrange g c γ).trans
    ((mechanicalModel g c).metric.naturalOn_forced_iff_hamiltonian
      (potentialOn g c) (dragModel c).inducedForce γ)

/-- The variational description has the same cubic dissipative energy derivative. -/
theorem variational_energy_balance (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I)
    (hγ : (lagrangian g c).SatisfiesLagrangeDAlembert (dragModel c).inducedForce γ)
    (t : I.Point) :
    I.scalarDeriv (energy g c ∘ γ.stateHistory) t =
      -c * |angularRate (γ.stateHistory t)| ^ 3 :=
  energy_balance_on_motion g c γ ((ideal_iff_lagrangeDAlembert g c γ).mpr hγ) t

end AOCM.QuadraticDragPendulum
