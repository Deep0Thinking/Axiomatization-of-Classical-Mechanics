/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Force
public import AOCM.Applications.CartChain.Forest
public import AOCM.Applications.RodForest.Energy
public import AOCM.Applications.RodForest.Model

/-!
# The cart–pendulum mechanical specification as a rod forest

The original masses, singular potential, drag, drive and collision exclusions
are supplied unchanged to the reusable constructor. Its ambient applied force
agrees exactly with the force in the existing application.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark.Parameters
variable (P : Parameters)

/-- Supply the complete existing cart–pendulum data to the general forest constructor. -/
def forestData : RodForest.MechanicalData 2 3 where
  geometry := forestGeometry P.railSeparation P.length P.length_pos
  mass := P.mass
  mass_pos := P.mass_pos
  ambientBaseDomain := P.ambientBaseDomain
  ambientPotential := P.ambientPotential
  drag := P.drag
  drag_nonneg := P.drag_nonneg
  drive := Particles.driveLaw P.ambientDomain (coord 0 0) P.driveAmplitude P.driveFrequency
  witnessTime := 0
  witness := P.restingPosition
  witness_constraint := forestGeometry_restingPosition P.railSeparation P.length P.length_pos
  witness_admitted := P.restingPosition_collisionFree

/-- The reusable specification retains the exact original constraint equations. -/
theorem forestData_equations :
    P.forestData.geometry.equations = equations P.railSeparation P.length :=
  forestGeometry_equations P.railSeparation P.length P.length_pos

/-- Every ambient force evaluation is unchanged by the new packaging. -/
theorem forestData_applied (z : P.ambientDomain.Point) :
    P.forestData.ambientApplied.toFun z = P.ambientAppliedValue z := by
  rfl

/-- The resulting generic configuration has the same eight degrees of freedom. -/
theorem forestData_dimension : P.forestData.configuration.dim = 8 :=
  P.forestData.configuration_dim

/-- The forest constructor retains the cart system's physical kinetic and potential energy. -/
theorem forestData_energy (z : P.forestData.domain.Point) :
    P.forestData.energy z =
      (1 / 2 : ℝ) * (∑ i, P.mass i *
        ‖pos i (P.forestData.velocity z)‖ ^ 2) +
        P.potentialValue (P.forestData.position z) := by
  rw [RodForest.MechanicalData.energy_formula]
  rfl

/-- The assembled cart potential is time independent on every admitted state. -/
theorem forestData_potential_timeDerivative
    (z : P.forestData.domain.Point) :
    P.forestData.ambientPotential.timeDerivative
      (P.forestData.domain.time z) (P.forestData.position z) = 0 :=
  Cartesian.potentialOfConfiguration_timeDerivative P.ambientBaseDomain P.potentialValue
    (fun x => P.potentialValue_contDiffAt x.property) _ _ z.property

/-- The assembled drive supplies the prescribed horizontal force to cart zero. -/
theorem forestData_drive_power (z : P.forestData.domain.Point) :
    P.forestData.drive.power (P.forestData.ambientState z) =
      P.driveAmplitude * Real.cos (P.driveFrequency * P.forestData.domain.time z) *
        coord 0 0 (P.forestData.velocity z) := rfl

/-- Exact energy balance for the cart data supplied to the reusable forest constructor. -/
theorem forestData_energy_balance {I : TimeInterval}
    (γ : AdmissibleHistory P.forestData.domain I)
    (hγ : P.forestData.mechanicalModel.IsIdealMotion γ) (t : I.Point) :
    TimeInterval.scalarDeriv (P.forestData.energy ∘ γ.stateHistory) t =
      P.driveAmplitude * Real.cos (P.driveFrequency * t.val) *
        coord 0 0 (P.forestData.velocity (γ.stateHistory t)) -
      ∑ i, P.drag i * ‖pos i (P.forestData.velocity (γ.stateHistory t))‖ ^ 2 := by
  rw [P.forestData.energy_balance_on_motion γ hγ t]
  erw [P.forestData_potential_timeDerivative (γ.stateHistory t),
    P.forestData_drive_power (γ.stateHistory t)]
  rw [zero_add]
  rfl

/-- Turning off this cart drive gives a nonpositive energy derivative along every ideal motion. -/
theorem forestData_energy_rate_nonpos (hA : P.driveAmplitude = 0)
    {I : TimeInterval} (γ : AdmissibleHistory P.forestData.domain I)
    (hγ : P.forestData.mechanicalModel.IsIdealMotion γ) (t : I.Point) :
    TimeInterval.scalarDeriv (P.forestData.energy ∘ γ.stateHistory) t ≤ 0 := by
  rw [P.forestData_energy_balance γ hγ t, hA, zero_mul, zero_mul, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg
    (fun i _ => mul_nonneg (P.drag_nonneg i) (sq_nonneg _)))

/-- Turning off cart drive and drag makes the assembled energy constant on every motion interval. -/
theorem forestData_energy_constant (hA : P.driveAmplitude = 0)
    (hη : ∀ i, P.drag i = 0) {I : TimeInterval}
    (γ : AdmissibleHistory P.forestData.domain I)
    (hγ : P.forestData.mechanicalModel.IsIdealMotion γ) :
    ∀ s t : I.Point,
      P.forestData.energy (γ.stateHistory s) =
        P.forestData.energy (γ.stateHistory t) := by
  have hE := P.forestData.energy_conserved
    P.forestData_potential_timeDerivative
    (fun z => by rw [P.forestData_drive_power, hA, zero_mul, zero_mul]) hη
  exact (P.forestData.model.law.firstIntegral_iff_constant_on_motions
    P.forestData.energy hE.1).mp hE I γ
      ((P.forestData.mechanicalModel.ideal_iff_intrinsic γ).2.mp hγ)

end AOCM.CartChainBenchmark.Parameters
