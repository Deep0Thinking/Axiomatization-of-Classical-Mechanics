/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.PotentialDomain
public import AOCM.Geometry.InteractionCalculus
public import AOCM.Lagrangian.MetricHessian
public import AOCM.Particles.Basic

/-!
# Components for finite particle models

Particle labels and spatial dimension are arbitrary. A rail fixes one Cartesian
coordinate; a physical line in three dimensions needs two such equations.
Rod equations use relative displacement. Their combined rank must still be
proved before constructing a constrained configuration manifold.

## Usage and hypotheses

A construction from supplied data typically proceeds as follows:

1. Choose `Particles.Configuration N d` and positive masses for
   `Particles.massMetric`. Gravitational couplings are independent inputs.
2. Supply an open domain and an admitted witness. `Particles.pairDomain`
   excludes selected coincidences while admitting all velocities over its base.
3. Assemble `SmoothPotentialOn` values with `scalarSpringPotential`,
   `centralSpringPotential`, `inverseDistancePotential`, and finite sums.
   The latter two potentials require nonzero displacement.
4. Add residual forces using `dragLaw`, `driveLaw`, `covectorLaw`,
   `GeneralizedForceLaw.add` and `.sum`.
5. Use `U.newtonianModel hD R g conn`, where `hD` proves potential-domain
   coverage. `decompositionWithResidual` records the force split.
   `newtonianModel_energy_balance` requires metric compatibility.

`Applications.Particles.ThreeParticle` assembles three
particles with attraction, springs, drag and driving.
`AOCM.Applications.Gravity.TwoBody` uses the same
potential interface for its correspondence results.

`Particles.CenterOfMass` proves affine center-of-mass motion for fixed
positive masses, reciprocal internal forces and zero external resultant.
`centerOfMass_affine_of_resultant_zero_on` needs this condition only along
the motion; `centerOfMass_constant_of_initial_momentum_zero` additionally
uses zero initial total momentum. Centrality and energy conservation are
not required. Supports and exchanged matter must be included in the accounting.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Identify the packaged Cartesian configuration with its coordinate vector space.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

variable {N d : ℕ}

local instance : ChartedSpace (ConfigurationSpace N d) (Configuration N d).Carrier :=
  inferInstanceAs (ChartedSpace (Configuration N d).ModelSpace (Configuration N d).Carrier)

local instance : ChartedSpace (Configuration N d).ModelSpace (ConfigurationSpace N d) :=
  inferInstanceAs (ChartedSpace (ConfigurationSpace N d) (ConfigurationSpace N d))

/-- One spatial coordinate of one particle. -/
def coordinate (i : Fin N) (a : Fin d) : ConfigurationSpace N d →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) a).comp (component N d i)

/-- Oriented relative displacement, usable for rods, springs and pair potentials. -/
def separation (i j : Fin N) : ConfigurationSpace N d →L[ℝ] Space d :=
  component N d i - component N d j

@[simp] theorem separation_apply (i j : Fin N) (x : ConfigurationSpace N d) :
    separation i j x = component N d i x - component N d j x := rfl

/-- The configurations at which every specified pair has nonzero separation.
The pair set may omit pairs with no singular interaction. -/
def AvoidsPairs (s : Finset (Fin N × Fin N)) (x : ConfigurationSpace N d) : Prop :=
  ∀ ij ∈ s, separation ij.1 ij.2 x ≠ 0

/-- A finite collection of collision exclusions defines an open set. -/
theorem avoidsPairs_isOpen (s : Finset (Fin N × Fin N)) :
    IsOpen {x : ConfigurationSpace N d | AvoidsPairs s x} := by
  simp only [AvoidsPairs, Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro ij
  apply isOpen_iInter_of_finite
  intro _
  exact isOpen_ne.preimage (separation ij.1 ij.2).continuous

/-- All unordered distinct pairs, represented once in increasing label order. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter (fun ij => ij.1 < ij.2)

/-- All-pairs exclusion is equivalent to distinct particle positions. -/
theorem avoidsPairs_all_iff (x : ConfigurationSpace N d) :
    AvoidsPairs (pairs N) x ↔ ∀ i j : Fin N, i ≠ j → separation i j x ≠ 0 := by
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · have hn := h (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
  · intro h ij hij
    exact h ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)

/-- A collision-excluding base domain constructed with an actual admitted witness. -/
def pairDomain (s : Finset (Fin N × Fin N)) (x₀ : ConfigurationSpace N d)
    (hx₀ : AvoidsPairs s x₀) : PotentialDomain (Configuration N d) where
  openSet := ⟨{x | AvoidsPairs s x.2}, (avoidsPairs_isOpen s).preimage continuous_snd⟩
  nonempty := ⟨(0, x₀), hx₀⟩

/-- A rail component with a prescribed coordinate offset. -/
def rail (i : Fin N) (a : Fin d) (offset : ℝ) : SmoothScalar (Configuration N d) :=
  ⟨fun x => coordinate i a x - offset, (coordinate i a).contMDiff.sub contMDiff_const⟩

/-- The rail's differential is its coordinate covector. -/
theorem rail_hasFDerivAt (i : Fin N) (a : Fin d) (offset : ℝ)
    (x : ConfigurationSpace N d) :
    HasFDerivAt (fun y : ConfigurationSpace N d => rail i a offset y) (coordinate i a) x :=
  (coordinate i a).hasFDerivAt.sub_const offset

/-- A rod equation for a specified linear relative displacement.
Use `separation i j` for a rod joining two particle labels. -/
def rod (A : ConfigurationSpace N d →L[ℝ] Space d) (length : ℝ) :
    SmoothScalar (Configuration N d) :=
  ⟨fun x => Interaction.rod A length (show ConfigurationSpace N d from x),
    (Interaction.rod_contDiff A length).contMDiff⟩

/-- Positive masses give the usual sum of particle kinetic energies. -/
theorem massMetric_kineticEnergy (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (D : EvolutionDomain (Configuration N d)) (z : D.Point) :
    (massMetric N d m hm).kineticEnergy D z =
      (1 / 2 : ℝ) * ∑ i, m i * ‖component N d i (D.velocity z)‖ ^ 2 := by
  unfold MassMetric.kineticEnergy
  rw [massMetric_apply]
  simp only [real_inner_self_eq_norm_sq]

end AOCM.Particles
