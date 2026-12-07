/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Correspondence
public import AOCM.Applications.RodForest.Dynamics

/-!
# A branched mechanical system from physical component data

Four positive masses, three rigid rods, a rail, ground springs, a cross-branch
spring, an inverse-distance attraction, viscous drag and a harmonic drive
construct one model. No field, reaction or force decomposition is supplied.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.BranchedMechanics
open AOCM AOCM.RodForest

def geometry : Geometry 1 3 where
  roots_pos := by decide
  parent := ![0, 0, 1]
  parent_lt := by intro j; fin_cases j <;> decide
  length := fun _ => 1
  length_pos := by intro j; norm_num
  offset := fun _ _ => 0

def down : V := EuclideanSpace.single 2 (-1)

def seed : E 1 3 := Particles.assemble 4 3 ![0, down, -down, down + down]

theorem seed_constraint : geometry.equations seed = 0 := by
  rw [geometry.equations_eq_zero_iff]
  constructor
  · intro i a
    fin_cases i
    fin_cases a <;> simp [seed, geometry, Geometry.transverse, Particles.coordinate]
  · intro j
    fin_cases j <;> simp [Geometry.link, geometry, seed, down]

def interactions : Interactions 4 where
  groundStiffness := fun _ => 2
  groundStiffness_nonneg := fun _ => by norm_num
  groundCenter := fun _ => 0
  weight := fun _ => 1
  springCount := 1
  springEnds := fun _ => (1, 2)
  springStiffness := fun _ => 3
  springStiffness_nonneg := fun _ => by norm_num
  springLength := fun _ => 1
  springLength_nonneg := fun _ => by norm_num
  gravityCount := 1
  gravityEnds := fun _ => (2, 3)
  coupling := fun _ => 2
  coupling_nonneg := fun _ => by norm_num

theorem seed_admitted : Particles.AvoidsPairs interactions.excludedPairs seed := by
  intro ij hij
  have h : ij = (1, 2) ∨ ij = (2, 3) := by
    simpa [Interactions.excludedPairs, interactions] using hij
  rcases h with rfl | rfl
  · apply sub_ne_zero.mpr
    intro he
    have hz := congrArg (fun v : V => v 2) he
    change (-1 : ℝ) = -(-1 : ℝ) at hz
    norm_num at hz
  ·
    apply sub_ne_zero.mpr
    intro he
    have hz := congrArg (fun v : V => v 2) he
    change -(-1 : ℝ) = (-1 : ℝ) + (-1 : ℝ) at hz
    norm_num at hz

def system : MechanicalData 1 3 where
  geometry := geometry
  mass := fun _ => 1
  mass_pos := fun _ => by norm_num
  ambientBaseDomain := interactions.baseDomain seed seed_admitted
  ambientPotential := interactions.potential seed seed_admitted
  drag := fun _ => (1 / 2 : ℝ)
  drag_nonneg := fun _ => by norm_num
  drive := Particles.driveLaw _ (Particles.coordinate 0 0) 2 3
  witnessTime := 0
  witness := seed
  witness_constraint := seed_constraint
  witness_admitted := seed_admitted

theorem configuration_dim : system.configuration.dim = 7 := by simp

/-- The complete force data construct a genuine second-order evolution. -/
theorem evolution_isSecondOrder : system.toEvolutionModel.IsSecondOrder system.configuration rfl :=
  system.toEvolutionModel_isSecondOrder

/-- The interaction graph couples branches without adding rigid constraint equations. -/
theorem excludedPairs_eq : interactions.excludedPairs = {(1, 2), (2, 3)} := by
  simp [Interactions.excludedPairs, interactions]

/-- Compatible ambient rest data lift uniquely without choosing any dynamical field. -/
theorem initialState_existsUnique : ∃! z : system.domain.Point,
    system.domain.time z = 0 ∧ system.position z = seed ∧ system.velocity z = 0 :=
  system.existsUnique_initialState 0 seed 0 seed_constraint seed_admitted (map_zero _)

/-- The exact balance retains drive power and viscous loss in a genuinely branched system. -/
theorem energy_balance (z : system.domain.Point) :
    system.model.law.observableRate system.energy z =
      2 * Real.cos (3 * system.domain.time z) *
        Particles.coordinate 0 0 (system.velocity z) -
      ∑ i, (1 / 2 : ℝ) * ‖Particles.component 4 3 i (system.velocity z)‖ ^ 2 := by
  rw [system.energy_balance]
  have ht := interactions.potential_timeDerivative seed seed_admitted
    (system.domain.time z) (system.position z) z.property
  change system.ambientPotential.timeDerivative
    (system.domain.time z) (system.position z) = 0 at ht
  erw [ht]
  rw [zero_add]
  rfl

/-- The full driven and damped system also has the proved forced variational description. -/
theorem ideal_iff_lagrangeDAlembert {I : TimeInterval} (γ : AdmissibleHistory system.domain I) :
    system.mechanicalModel.IsIdealMotion γ ↔
      system.lagrangian.SatisfiesLagrangeDAlembert system.residual γ :=
  system.ideal_iff_lagrangeDAlembert γ

/-- The independently constructed model has exactly the corresponding forced phase motions. -/
theorem forcedHamiltonian_history_bijection (I : TimeInterval) :
    Function.Bijective (fun γ : {γ : AdmissibleHistory system.domain I //
      system.mechanicalModel.IsIdealMotion γ} =>
      (⟨(system.mechanicalModel.metric.naturalBranchOn system.potential).phaseLift γ.val,
        (system.ideal_iff_forcedHamiltonian γ.val).mp γ.property⟩ :
        {σ : Hamiltonian.History system.configuration I // system.hamiltonian.IsForcedMotion
          ((system.mechanicalModel.metric.naturalBranchOn system.potential).phaseForce system.residual) σ})) :=
  system.forcedHamiltonian_history_bijection I

end AOCM.RodForest.BranchedMechanics
