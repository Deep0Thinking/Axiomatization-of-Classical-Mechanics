/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Balance
public import AOCM.Force.AccelerationComparison
public import AOCM.Geometry.Connection.MetricDerivative

/-!
# Kinetic balance without metric compatibility

The compatible Koszul connection and the already proved acceleration-change
formula give the kinetic derivative for every reference connection. Substituting
the original force law proves the paper's general kinetic-balance proposition
(`prop:general-kinetic-balance`), pointwise
and along motions, without restricting the admitted domain or adding hypotheses.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q) {D : EvolutionDomain Q}

/-- For any second-order field, the kinetic derivative includes half of the covariant metric derivative on its velocity triple. -/
theorem general_kinetic_rate (conn : ReferenceConnection Q)
    (Γ : SecondOrderField D) (z : D.Point) :
    Γ.observableRate (g.kineticEnergy D) z =
      g.flat (D.configuration z) (conn.lawAcceleration Γ z) (D.velocity z) +
        (1 / 2 : ℝ) * conn.metricDerivative g (D.configuration z) (D.velocity z) (D.velocity z) (D.velocity z) := by
  rw [g.compatible_kinetic_rate g.koszulConnection g.koszulConnection_compatible,
    conn.lawAcceleration_difference g.koszulConnection,
    ReferenceConnection.metricDerivative_apply]
  simp only [MassMetric.flat_apply, map_add, add_apply]
  rw [g.symmetric (D.configuration z) (D.velocity z)]
  ring

/-- General kinetic balance (`prop:general-kinetic-balance`) in metric/connection/force variables, without a metric-compatibility assumption. -/
theorem general_work_energy (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D) (z : D.Point) :
    (g.lawOfForce conn F).observableRate (g.kineticEnergy D) z = F.power z +
      (1 / 2 : ℝ) * conn.metricDerivative g (D.configuration z) (D.velocity z) (D.velocity z) (D.velocity z) := by
  rw [g.general_kinetic_rate conn, g.lawOfForce_acceleration, g.flat_sharp]
  rfl

/-- The general kinetic balance along every actual motion, with the original state-history derivative. -/
theorem general_work_energy_on_motion (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion (g.lawOfForce conn F)) (t : I.Point) :
    TimeInterval.scalarDeriv (g.kineticEnergy D ∘ γ.stateHistory) t =
      F.toFun (γ.stateHistory t) (γ.history.velocity t) +
        (1 / 2 : ℝ) * conn.metricDerivative g (γ.history t) (γ.history.velocity t)
          (γ.history.velocity t) (γ.history.velocity t) := by
  rw [(g.lawOfForce conn F).observableRate_on_motion _
    (g.kineticEnergy_smooth.of_le (by simp)) γ hγ t, g.general_work_energy conn F]
  rfl

end AOCM.MassMetric

namespace AOCM.NewtonianModel

/-- General kinetic balance (`prop:general-kinetic-balance`) for every Newtonian model and every admitted state. -/
theorem general_kinetic_balance (P : NewtonianModel) (z : P.domain.Point) :
    P.model.law.observableRate (P.massMetric.kineticEnergy P.domain) z = P.force.power z +
      (1 / 2 : ℝ) * P.connection.metricDerivative P.massMetric
        (P.domain.configuration z) (P.domain.velocity z) (P.domain.velocity z) (P.domain.velocity z) :=
  P.massMetric.general_work_energy P.connection P.force z

end AOCM.NewtonianModel
