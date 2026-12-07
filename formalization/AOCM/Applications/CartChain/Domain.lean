/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Geometry
public import AOCM.Energy.PotentialDomain

/-!
# Parameters and collision-free states of the cart–pendulum model

The configuration is the complete regular level. Only the admitted open domain
excludes particle collisions. Every tangent velocity is admitted above an allowed
configuration; ambient velocities are obtained through the actual embedding.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Identify the packaged Cartesian carrier with its ambient vector space.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark

/-- Physical parameters of the fixed-rail, massless-rod benchmark.
The same positive particle masses are used for inertia and pair gravity. -/
structure Parameters where
  railSeparation : ℝ
  railSeparation_pos : 0 < railSeparation
  length : Fin 3 → ℝ
  length_pos : ∀ j, 0 < length j
  mass : Fin 5 → ℝ
  mass_pos : ∀ i, 0 < mass i
  uniformGravity : ℝ
  uniformGravity_nonneg : 0 ≤ uniformGravity
  gravitationalConstant : ℝ
  gravitationalConstant_pos : 0 < gravitationalConstant
  groundStiffness : Fin 2 → ℝ
  groundStiffness_pos : ∀ i, 0 < groundStiffness i
  groundCenter : Fin 2 → ℝ
  springStiffness : ℝ
  springStiffness_pos : 0 < springStiffness
  springLength : ℝ
  springLength_pos : 0 < springLength
  drag : Fin 5 → ℝ
  drag_nonneg : ∀ i, 0 ≤ drag i
  driveAmplitude : ℝ
  driveFrequency : ℝ
  driveFrequency_pos : 0 < driveFrequency

/-- Relative displacement of two particles, with the first index setting its sign. -/
def separation (i j : Fin 5) : E →L[ℝ] V := Particles.separation i j

/-- No two distinct particle labels occupy the same ambient point. -/
def CollisionFree (x : E) : Prop := ∀ i j : Fin 5, i ≠ j → separation i j x ≠ 0

theorem collisionFree_isOpen : IsOpen {x : E | CollisionFree x} := by
  convert Particles.avoidsPairs_isOpen (Particles.pairs 5) using 1
  ext x
  exact (Particles.avoidsPairs_all_iff x).symm

namespace Parameters
variable (P : Parameters)

/-- The chosen eight-dimensional regular-level configuration manifold. -/
abbrev configuration := CartChainBenchmark.configuration P.railSeparation P.length P.length_pos

/-- Inclusion of the constraint configuration into the five-particle space. -/
abbrev constraint := CartChainBenchmark.constraint P.railSeparation P.length P.length_pos

/-- The seven specified constraint equations, including their regularity proof. -/
abbrev constraints := constraintEquations P.railSeparation P.length P.length_pos

/-- The hanging ambient position used to prove domain nonemptiness. -/
abbrev restingPosition := CartChainBenchmark.restingPosition P.railSeparation P.length

theorem restingPosition_collisionFree : CollisionFree P.restingPosition := by
  intro i j hij
  exact sub_ne_zero.mpr
    (resting_collisionFree P.railSeparation P.railSeparation_pos P.length P.length_pos i j hij)

/-- A constrained configuration with the specified hanging ambient position. -/
def restingConfiguration : P.configuration.Carrier :=
  (exists_configuration_of_equations P.railSeparation P.length P.length_pos
    P.restingPosition (restingPosition_equations P.railSeparation P.length)).choose

@[simp] theorem restingConfiguration_image :
    P.constraint.toFun P.restingConfiguration = P.restingPosition :=
  (exists_configuration_of_equations P.railSeparation P.length P.length_pos
    P.restingPosition (restingPosition_equations P.railSeparation P.length)).choose_spec

/-- The open ambient base domain; the singular potential is defined only here. -/
def ambientBaseDomain : PotentialDomain Ambient where
  openSet := ⟨{x | CollisionFree x.2}, collisionFree_isOpen.preimage continuous_snd⟩
  nonempty := ⟨(0, P.restingPosition), P.restingPosition_collisionFree⟩

/-- All ambient velocities above a collision-free ambient position. -/
abbrev ambientDomain := P.ambientBaseDomain.evolutionDomain

/-- The constrained base domain with collisions excluded. -/
def baseDomain : PotentialDomain P.configuration :=
  P.constraint.pullbackBaseDomain P.ambientBaseDomain (by
    refine ⟨(0, P.restingConfiguration), ?_⟩
    change CollisionFree (P.constraint.toFun P.restingConfiguration)
    rw [P.restingConfiguration_image]
    exact P.restingPosition_collisionFree)

/-- Exactly the states over admitted constrained positions, with all tangent velocities. -/
abbrev domain := P.baseDomain.evolutionDomain

/-- A state constructor whose membership proof enforces collision exclusion. -/
def initialState (t : ℝ) (q : P.configuration.Carrier) (v : P.configuration.Velocity q)
    (hq : CollisionFree (P.constraint.toFun q)) : P.domain.Point :=
  ⟨P.configuration.state t q v, hq⟩

/-- A concrete admitted state at any initial time, with hanging positions and zero velocity. -/
def restingState (t : ℝ) : P.domain.Point :=
  P.initialState t P.restingConfiguration 0
    (by rw [P.restingConfiguration_image]; exact P.restingPosition_collisionFree)

/-- The ambient state records the embedded position and the actual tangent velocity. -/
def ambientState (z : P.domain.Point) : P.ambientDomain.Point :=
  P.constraint.admittedStateMap P.domain P.ambientDomain (fun w => w.property) z

/-- The ambient position of an admitted constrained state. -/
def position (z : P.domain.Point) : E := P.constraint.toFun (P.domain.configuration z)

/-- The ambient velocity satisfies the differentiated constraint equations. -/
def velocity (z : P.domain.Point) : E :=
  P.constraint.differential (P.domain.configuration z) (P.domain.velocity z)

@[simp] theorem ambientState_time (z : P.domain.Point) :
    P.ambientDomain.time (P.ambientState z) = P.domain.time z := rfl

@[simp] theorem ambientState_position (z : P.domain.Point) :
    P.ambientDomain.configuration (P.ambientState z) = P.position z := rfl

@[simp] theorem ambientState_velocity (z : P.domain.Point) :
    P.ambientDomain.velocity (P.ambientState z) = P.velocity z := rfl

/-- The embedding of admitted states is smooth, including its velocity component. -/
theorem ambientState_smooth :
    ContMDiff P.configuration.evolutionModel Ambient.evolutionModel ∞ P.ambientState :=
  P.constraint.admittedStateMap_smooth P.domain P.ambientDomain (fun z => z.property)

/-- The constant positive particle mass metric in ambient space. -/
def ambientMetric : MassMetric Ambient := Particles.massMetric 5 3 P.mass P.mass_pos

end Parameters
end AOCM.CartChainBenchmark
