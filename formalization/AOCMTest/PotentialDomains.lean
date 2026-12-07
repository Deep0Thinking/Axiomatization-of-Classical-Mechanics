/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.NaturalDomain

/-!
# Contracts for potentials on open time–configuration domains

These statements bind the domain, coverage, potential and physical hypotheses
independently. They prevent the local-domain extension from silently requiring
smoothness across excluded configurations or strengthening the balance premises.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest
open AOCM

/-- C² potential energy balance needs only the domain covering the admitted states. -/
example {Q : ConfigurationManifold} (D : EvolutionDomain Q) (B : PotentialDomain Q)
    (hD : B.Covers D) (U : PotentialOn B) (F R : GeneralizedForceLaw D)
    (hF : ∀ z : D.Point, F.toFun z =
      -U.configurationDifferential (D.time z) (D.configuration z) + R.toFun z)
    (g : MassMetric Q) (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (z : D.Point) :
    (g.lawOfForce conn F).observableRate
        (fun y => g.kineticEnergy D y + U.extend (D.time y, D.configuration y)) z =
      U.timeDerivative (D.time z) (D.configuration z) + R.toFun z (D.velocity z) := by
  let V : PotentialDecompositionOn F := ⟨B, hD, U, R, hF⟩
  exact V.mechanicalEnergy_balance g conn hc z

/-- The stationary-action/Newton equivalence holds on arbitrary covering base domains. -/
example {Q : ConfigurationManifold} (D : EvolutionDomain Q) (B : PotentialDomain Q)
    (hD : B.Covers D) (U : SmoothPotentialOn B) (g : MassMetric Q)
    (I : TimeInterval) (γ : AdmissibleHistory D I) :
    (g.naturalLagrangianOn U hD).IsStationary γ ↔
      ∀ t : I.Point, g.leviCivita.acceleration γ.history t =
        -g.sharp (γ.history t) (U.configurationDifferential t.val (γ.history t)) :=
  g.naturalOn_stationary_iff_Newton U hD γ

/-- Restricting a global potential changes no natural Lagrangian, for any admitted domain. -/
example {Q : ConfigurationManifold} (D : EvolutionDomain Q)
    (U : SmoothPotential Q) (g : MassMetric Q) :
    g.naturalLagrangianOn (U.restrictTo (PotentialDomain.full Q)) (fun _ => Set.mem_univ _) =
      g.naturalLagrangian U D := g.naturalLagrangianOn_restrict_full U D

end AOCMTest
