/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.ForceComposition
public import AOCM.Energy.PotentialConstruction
public import AOCM.Lagrangian.NaturalDomain

/-!
# Constructing forces and energy balances from potential and residual data

The result is the existing Newtonian model, with its existing mechanical
model. The variational correspondence is proved separately in
`AOCM.Lagrangian.ForcedNatural`.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

namespace SmoothPotentialOn
variable {Q : ConfigurationManifold} {B : PotentialDomain Q} {D : EvolutionDomain Q}
  (U : SmoothPotentialOn B) (hD : B.Covers D) (R : GeneralizedForceLaw D)

/-- Assemble conservative and residual forces without assuming a dynamical field. -/
def forceWithResidual : GeneralizedForceLaw D := (U.conservativeForce hD).add R

/-- The assembled force has the intended potential decomposition. -/
def decompositionWithResidual : PotentialDecompositionOn (U.forceWithResidual hD R) where
  domain := B
  covers := hD
  potential := U.toPotential
  residual := R
  equation := fun _ => rfl

/-- Construct an existing Newtonian model from positive metric and force data. -/
def newtonianModel (g : MassMetric Q) (conn : ReferenceConnection Q) : NewtonianModel :=
  ⟨Q, D, g, conn, U.forceWithResidual hD R⟩

/-- Energy balance of the constructed model, under metric compatibility. -/
theorem newtonianModel_energy_balance (g : MassMetric Q) (conn : ReferenceConnection Q)
    (hc : conn.IsMetricCompatible g) (z : D.Point) :
    (U.newtonianModel hD R g conn).model.law.observableRate
      ((U.decompositionWithResidual hD R).mechanicalEnergy g) z =
      U.timeDerivative (D.time z) (D.configuration z) + R.power z :=
  (U.decompositionWithResidual hD R).mechanicalEnergy_balance g conn hc z

/-- The model's mechanical energy is kinetic plus the supplied potential. -/
theorem decompositionWithResidual_energy (g : MassMetric Q) (z : D.Point) :
    (U.decompositionWithResidual hD R).mechanicalEnergy g z =
      g.kineticEnergy D z + U ⟨(D.time z, D.configuration z), hD z⟩ := by
  change g.kineticEnergy D z + U.extend (D.time z, D.configuration z) = _
  rw [U.extend_at ⟨_, hD z⟩]

end SmoothPotentialOn
end AOCM
