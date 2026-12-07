/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.NaturalDomain
public import AOCM.Models.InteractionPotential
public import AOCM.Models.ParticleComponents
public import AOCM.Particles.MassMetricDual

/-!
# Two-body gravity on a collision-free domain

The configuration space remains the Cartesian space of two particles in three
dimensions. Only the admitted time–configuration domain excludes collisions.
The inverse-distance potential is smooth wherever the two positions
differ, without requiring a smooth extension through collision.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

-- The Cartesian carrier is packaged as a configuration manifold.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.TwoBodyGravity


abbrev Configuration := Particles.Configuration 2 3
abbrev PositionSpace := Particles.ConfigurationSpace 2 3
abbrev SpatialVector := Particles.Space 3

-- These instances identify the packaged Cartesian model with its concrete carrier.
local instance : ChartedSpace PositionSpace Configuration.Carrier :=
  inferInstanceAs (ChartedSpace Configuration.ModelSpace Configuration.Carrier)

local instance : ChartedSpace Configuration.ModelSpace PositionSpace :=
  inferInstanceAs (ChartedSpace PositionSpace PositionSpace)


/-- Relative position of the first particle with respect to the second. -/
def separation : PositionSpace →L[ℝ] SpatialVector :=
  Particles.separation 0 1

@[simp] theorem separation_apply (q : PositionSpace) :
    separation q = Particles.component 2 3 0 q - Particles.component 2 3 1 q := rfl

/-- The time–configuration points at which the particles are distinct. -/
def collisionFree : Set (ℝ × PositionSpace) := {x | separation x.2 ≠ 0}

theorem collisionFree_isOpen : IsOpen collisionFree :=
  isOpen_ne.preimage (separation.continuous.comp continuous_snd)

theorem collisionFree_nonempty : collisionFree.Nonempty := by
  let e : SpatialVector := WithLp.toLp 2 ![1, 0, 0]
  let q : PositionSpace := Particles.assemble 2 3 ![e, 0]
  refine ⟨(0, q), ?_⟩
  change separation q ≠ 0
  simp only [separation_apply, q, Particles.component_assemble,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  intro h
  have he := congrArg (fun v : SpatialVector => v 0) h
  norm_num [e] at he

/-- An ambient representative of the inverse-distance potential.
Only its restriction to `collisionFree` describes the mechanical potential. -/
def potentialValue (κ : ℝ) (x : ℝ × PositionSpace) : ℝ := -κ / ‖separation x.2‖

/-- Smoothness requires no condition at the excluded collision configurations. -/
theorem potentialValue_contDiffAt (κ : ℝ) {x : ℝ × PositionSpace}
    (hx : x ∈ collisionFree) : ContDiffAt ℝ ∞ (potentialValue κ) x := by
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × PositionSpace => separation y.2) x :=
    (separation.contDiff.comp contDiff_snd).contDiffAt
  exact contDiffAt_const.div (hs.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- Smoothness of the time-independent configuration potential. -/
theorem configurationPotential_contDiffAt (κ : ℝ) {q : PositionSpace}
    (hq : separation q ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => -κ / ‖separation q‖) q :=
  Interaction.inverseDistance_contDiffAt separation κ hq

/-- The derivative of separation length away from a collision. -/
theorem separation_norm_hasFDerivAt {q : PositionSpace} (hq : separation q ≠ 0) :
    HasFDerivAt (fun q => ‖separation q‖)
      (‖separation q‖⁻¹ • (innerSL ℝ (separation q)).comp separation) q :=
  Interaction.norm_hasFDerivAt separation hq

/-- The potential's configuration differential has the inverse-square force coefficient. -/
theorem potentialValue_hasFDerivAt (κ : ℝ) {q : PositionSpace}
    (hq : separation q ≠ 0) :
    HasFDerivAt (fun q => -κ / ‖separation q‖)
      ((κ / ‖separation q‖ ^ 3) • (innerSL ℝ (separation q)).comp separation) q :=
  Interaction.inverseDistance_hasFDerivAt separation κ hq

/-- The attractive force on the first particle; the second receives its negative. -/
def firstForce (κ : ℝ) (q : PositionSpace) : SpatialVector :=
  (-κ / ‖separation q‖ ^ 3) • separation q

/-- The reciprocal pair of inverse-square gravitational forces. -/
def forcePair (κ : ℝ) (q : PositionSpace) : Fin 2 → SpatialVector :=
  ![firstForce κ q, -firstForce κ q]

@[simp] theorem forcePair_zero (κ : ℝ) (q : PositionSpace) :
    forcePair κ q 0 = firstForce κ q := rfl

@[simp] theorem forcePair_one (κ : ℝ) (q : PositionSpace) :
    forcePair κ q 1 = -firstForce κ q := rfl

/-- Newton's reciprocal force relation holds pointwise. -/
theorem forcePair_sum (κ : ℝ) (q : PositionSpace) :
    forcePair κ q 0 + forcePair κ q 1 = 0 := add_neg_cancel _

/-- The explicitly prescribed inverse-square force is smooth away from collision. -/
theorem firstForce_contDiffAt (κ : ℝ) {q : PositionSpace} (hq : separation q ≠ 0) :
    ContDiffAt ℝ ∞ (firstForce κ) q :=
  (contDiffAt_const.div ((separation.contDiff.contDiffAt.norm ℝ hq).pow 3)
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hq))).smul separation.contDiff.contDiffAt

/-- The actual potential differential, evaluated on a pair of virtual displacements. -/
theorem potentialValue_fderiv_apply (κ : ℝ) {q : PositionSpace}
    (hq : separation q ≠ 0) (w : PositionSpace) :
    fderiv ℝ (fun q => -κ / ‖separation q‖) q w =
      (κ / ‖separation q‖ ^ 3) * inner ℝ (separation q) (separation w) := by
  rw [(potentialValue_hasFDerivAt κ hq).fderiv]
  rfl

/-- The negative differential is exactly the assembled two-particle force covector. -/
theorem forceCovector_eq_negative_differential (κ : ℝ) {q : PositionSpace}
    (hq : separation q ≠ 0) :
    Particles.forceCovector (forcePair κ q) =
      -fderiv ℝ (fun q => -κ / ‖separation q‖) q := by
  ext w
  change Particles.forceCovector (forcePair κ q) w =
    -(fderiv ℝ (fun q => -κ / ‖separation q‖) q w)
  rw [Particles.forceCovector_apply, Fin.sum_univ_two, potentialValue_fderiv_apply κ hq]
  simp only [forcePair_zero, forcePair_one, inner_neg_left,
    firstForce, real_inner_smul_left, separation_apply, inner_sub_right]
  ring

/-- The collision-free base domain of the gravitational model. -/
def baseDomain : PotentialDomain Configuration :=
  ⟨⟨collisionFree, collisionFree_isOpen⟩, collisionFree_nonempty⟩

/-- Every velocity is admitted above a collision-free time–configuration point. -/
abbrev domain : EvolutionDomain Configuration := baseDomain.evolutionDomain

/-- The inverse-distance potential as a smooth function on its actual domain. -/
def potential (κ : ℝ) : SmoothPotentialOn baseDomain :=
  Cartesian.inverseDistancePotential baseDomain separation κ (fun x => x.property)

/-- The total derivative representative agrees locally with the physical formula. -/
theorem potential_extend_eventuallyEq (κ : ℝ) {x : ℝ × PositionSpace}
    (hx : x ∈ collisionFree) :
    (potential κ).extend =ᶠ[𝓝 x] potentialValue κ := by
  filter_upwards [collisionFree_isOpen.mem_nhds hx] with y hy
  exact (potential κ).extend_at ⟨y, hy⟩

/-- The declared-domain differential is the actual inverse-distance differential. -/
theorem potential_differential (κ : ℝ) {t : ℝ} {q : PositionSpace}
    (hq : separation q ≠ 0) :
    (potential κ).configurationDifferential t q =
      (κ / ‖separation q‖ ^ 3) • (innerSL ℝ (separation q)).comp separation := by
  rw [(potential κ).configurationDifferential_eq_mfderiv t q hq]
  have he : (fun r : PositionSpace => (potential κ).extend (t, r)) =ᶠ[𝓝 q]
      (fun r => -κ / ‖separation r‖) := by
    filter_upwards [(isOpen_ne.preimage separation.continuous).mem_nhds hq] with r hr
    exact (potential κ).extend_at ⟨(t, r), hr⟩
  change mfderiv 𝓘(ℝ, PositionSpace) 𝓘(ℝ, ℝ)
    (fun r : PositionSpace => (potential κ).extend (t, r)) q = _
  exact (he.mfderiv_eq (I := 𝓘(ℝ, PositionSpace)) (I' := 𝓘(ℝ, ℝ))).trans
    (by rw [mfderiv_eq_fderiv]; exact (potentialValue_hasFDerivAt κ hq).fderiv)

/-- The potential has zero explicit time derivative throughout its admitted domain. -/
theorem potential_timeDerivative (κ : ℝ) {t : ℝ} {q : PositionSpace}
    (hq : separation q ≠ 0) : (potential κ).timeDerivative t q = 0 := by
  have he := (potential_extend_eventuallyEq κ (x := (t, q)) hq).mfderiv_eq
    (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, PositionSpace)) (I' := 𝓘(ℝ, ℝ))
  unfold DomainPotential.timeDerivative
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PositionSpace)) 𝓘(ℝ, ℝ)
    (potential κ).extend (t, q) (1, 0) = 0
  rw [he]
  have hq' : MDifferentiableAt 𝓘(ℝ, PositionSpace) 𝓘(ℝ, ℝ)
      (fun r : PositionSpace => -κ / ‖separation r‖) q :=
    (configurationPotential_contDiffAt κ hq).contMDiffAt.mdifferentiableAt (by simp)
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PositionSpace)) 𝓘(ℝ, ℝ)
    ((fun r : PositionSpace => -κ / ‖separation r‖) ∘ Prod.snd) (t, q) (1, 0) = 0
  rw [mfderiv_comp (t, q) hq' mdifferentiableAt_snd, mfderiv_snd]
  change (mfderiv 𝓘(ℝ, PositionSpace) 𝓘(ℝ, ℝ)
    (fun r : PositionSpace => -κ / ‖separation r‖) q) 0 = 0
  exact map_zero _

/-- The domain-restricted conservative law is precisely the explicit particle force. -/
theorem conservativeForce_apply (κ : ℝ) (z : domain.Point) :
    ((potential κ).conservativeForce baseDomain.covers_evolutionDomain).toFun z =
      Particles.forceCovector (forcePair κ (domain.configuration z)) := by
  change -(potential κ).configurationDifferential (domain.time z) (domain.configuration z) = _
  have hd := potential_differential κ (t := domain.time z)
    (q := domain.configuration z) z.property
  have hf := forceCovector_eq_negative_differential κ (q := domain.configuration z) z.property
  exact (congrArg Neg.neg hd).trans
    ((congrArg Neg.neg (potentialValue_hasFDerivAt κ z.property).fderiv).symm.trans hf.symm)

/-- Physical parameters of attractive two-body gravity. -/
structure Parameters where
  gravitationalConstant : ℝ
  firstMass : ℝ
  secondMass : ℝ
  gravitationalConstant_pos : 0 < gravitationalConstant
  firstMass_pos : 0 < firstMass
  secondMass_pos : 0 < secondMass

namespace Parameters

/-- The two fixed positive inertial masses used also in this Newtonian interaction. -/
def mass (P : Parameters) : Fin 2 → ℝ := ![P.firstMass, P.secondMass]

theorem mass_positive (P : Parameters) (i : Fin 2) : 0 < P.mass i := by
  fin_cases i
  · exact P.firstMass_pos
  · exact P.secondMass_pos

/-- Coupling coefficient in the Newtonian potential. -/
def coupling (P : Parameters) : ℝ :=
  P.gravitationalConstant * P.firstMass * P.secondMass

theorem coupling_pos (P : Parameters) : 0 < P.coupling :=
  mul_pos (mul_pos P.gravitationalConstant_pos P.firstMass_pos) P.secondMass_pos

/-- The usual constant mass metric, on the unchanged Cartesian configuration space. -/
def metric (P : Parameters) : MassMetric Configuration :=
  Particles.massMetric 2 3 P.mass P.mass_positive

/-- The flat reference connection is compatible with the particle mass metric. -/
theorem metric_compatible (P : Parameters) :
    (Cartesian.flatConnection 6).IsMetricCompatible P.metric :=
  Particles.massMetric_compatible 2 3 P.mass P.mass_positive

/-- Smoothness of each actual force component on the admitted state domain. -/
theorem force_regular (P : Parameters) (i : Fin 2) :
    ContMDiff Configuration.evolutionModel 𝓘(ℝ, SpatialVector) 1
      (fun z : domain.Point => forcePair P.coupling (domain.configuration z) i) := by
  have h : ContMDiff Configuration.evolutionModel 𝓘(ℝ, SpatialVector) ∞
      (fun z : domain.Point => firstForce P.coupling (domain.configuration z)) := by
    intro z
    have hf : ContMDiffAt 𝓘(ℝ, PositionSpace) 𝓘(ℝ, SpatialVector) ∞
        (firstForce P.coupling) (domain.configuration z) :=
      (firstForce_contDiffAt P.coupling z.property).contMDiffAt
    have hq : ContMDiffAt Configuration.evolutionModel 𝓘(ℝ, PositionSpace) ∞
        (fun z : domain.Point => domain.configuration z) z := domain.configuration_smooth z
    exact hf.comp z hq
  fin_cases i
  · exact h.of_le (by simp)
  · exact h.neg.of_le (by simp)

/-- A literal instance of the manuscript's positive-mass Newtonian particle model. -/
def mechanicalModel (P : Parameters) : Particles.Model 2 3 where
  positive_particles := by decide
  positive_dimension := by decide
  domain := domain
  mass := P.mass
  mass_positive := P.mass_positive
  force i := ⟨fun z => forcePair P.coupling (domain.configuration z) i, P.force_regular i⟩

/-- The generalized force assembled from the particles agrees with the potential law. -/
theorem mechanicalModel_force (P : Parameters) :
    P.mechanicalModel.newtonianModel.force =
      (potential P.coupling).conservativeForce baseDomain.covers_evolutionDomain := by
  apply GeneralizedForceLaw.ext
  funext z
  exact (conservativeForce_apply P.coupling z).symm

/-- The particle equation is the standard reciprocal inverse-square equation. -/
theorem newton_equations (P : Parameters) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    γ.IsMotion P.mechanicalModel.model.law ↔ ∀ (t : I.Point) (i : Fin 2),
      P.mass i • Particles.component 2 3 i (IntervalCoordinates.acceleration γ.history t) =
        forcePair P.coupling (γ.history t) i :=
  P.mechanicalModel.newton_second_law γ

/-- The actual natural Lagrangian on the same collision-free state domain. -/
def lagrangian (P : Parameters) : Lagrangian domain :=
  P.metric.naturalLagrangianOn (potential P.coupling) baseDomain.covers_evolutionDomain

theorem lagrangian_regular (P : Parameters) : P.lagrangian.IsRegular :=
  P.metric.naturalOn_regular (potential P.coupling) baseDomain.covers_evolutionDomain

/-- The natural Lagrangian and the explicit particle model have exactly the same law. -/
theorem lagrangian_dynamics (P : Parameters) :
    P.lagrangian.dynamics P.lagrangian_regular = P.mechanicalModel.model.law := by
  apply P.metric.associatedForce_injective (Cartesian.flatConnection 6)
  change P.metric.associatedForce (Cartesian.flatConnection 6)
      (P.lagrangian.dynamics P.lagrangian_regular) =
    P.metric.associatedForce (Cartesian.flatConnection 6)
      (P.metric.lawOfForce (Cartesian.flatConnection 6) P.mechanicalModel.newtonianModel.force)
  rw [P.metric.associatedForce_lawOfForce]
  apply GeneralizedForceLaw.ext
  funext z
  change P.metric.flat (domain.configuration z)
      ((Cartesian.flatConnection 6).lawAcceleration
        (P.lagrangian.dynamics P.lagrangian_regular) z) = _
  change P.metric.flat (domain.configuration z)
    ((Cartesian.flatConnection 6).lawAcceleration
      ((P.metric.naturalLagrangianOn (potential P.coupling)
        baseDomain.covers_evolutionDomain).dynamics
          (P.metric.naturalOn_regular (potential P.coupling) baseDomain.covers_evolutionDomain)) z) = _
  rw [P.metric.naturalOn_dynamics_acceleration (potential P.coupling)
    baseDomain.covers_evolutionDomain (Cartesian.flatConnection 6) P.metric_compatible]
  exact conservativeForce_apply P.coupling z

/-- Fixed-endpoint stationarity and the particle Newton equation characterize the same histories. -/
theorem stationary_iff_motion (P : Parameters) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    P.lagrangian.IsStationary γ ↔ γ.IsMotion P.mechanicalModel.model.law := by
  rw [← P.lagrangian.dynamics_stationary P.lagrangian_regular γ, P.lagrangian_dynamics]

/-- The gravitational force has zero residual in its potential decomposition on the admitted domain. -/
def potentialDecomposition (P : Parameters) :
    PotentialDecompositionOn P.mechanicalModel.newtonianModel.force where
  domain := baseDomain
  covers := baseDomain.covers_evolutionDomain
  potential := (potential P.coupling).toPotential
  residual := GeneralizedForceLaw.zero domain
  equation z := by
    exact (conservativeForce_apply P.coupling z).symm.trans (add_zero _).symm

/-- The total mechanical energy of the two particles and their gravitational interaction. -/
def energy (P : Parameters) (z : domain.Point) : ℝ :=
  P.potentialDecomposition.mechanicalEnergy P.metric z

/-- The domain-specific energy has the usual sum-of-kinetic-energies formula. -/
theorem energy_formula (P : Parameters) (z : domain.Point) :
    P.energy z =
      P.firstMass * ‖Particles.component 2 3 0 (domain.velocity z)‖ ^ 2 / 2 +
      P.secondMass * ‖Particles.component 2 3 1 (domain.velocity z)‖ ^ 2 / 2 -
      P.coupling / ‖separation (domain.configuration z)‖ := by
  change P.metric.kineticEnergy domain z + (potential P.coupling).extend
    (domain.time z, domain.configuration z) = _
  rw [(potential P.coupling).extend_at
    ⟨(domain.time z, domain.configuration z), z.property⟩]
  change (1 / 2 : ℝ) * P.metric.form (domain.configuration z)
    (domain.velocity z) (domain.velocity z) + potentialValue P.coupling
      (domain.time z, domain.configuration z) = _
  dsimp only [metric]
  rw [Particles.massMetric_apply, Fin.sum_univ_two]
  simp only [mass, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, potentialValue]
  ring

/-- The gravitational natural Lagrangian is kinetic energy minus the negative potential. -/
theorem lagrangian_formula (P : Parameters) (z : domain.Point) :
    P.lagrangian z =
      P.firstMass * ‖Particles.component 2 3 0 (domain.velocity z)‖ ^ 2 / 2 +
      P.secondMass * ‖Particles.component 2 3 1 (domain.velocity z)‖ ^ 2 / 2 +
      P.coupling / ‖separation (domain.configuration z)‖ := by
  change P.metric.kineticEnergy domain z - (potential P.coupling).extend
    (domain.time z, domain.configuration z) = _
  rw [(potential P.coupling).extend_at
    ⟨(domain.time z, domain.configuration z), z.property⟩]
  change (1 / 2 : ℝ) * P.metric.form (domain.configuration z)
    (domain.velocity z) (domain.velocity z) - potentialValue P.coupling
      (domain.time z, domain.configuration z) = _
  dsimp only [metric]
  rw [Particles.massMetric_apply, Fin.sum_univ_two]
  simp only [mass, Matrix.cons_val_zero, Matrix.cons_val_one,
    real_inner_self_eq_norm_sq, potentialValue]
  ring

/-- Mechanical energy is conserved along every admitted particle motion. -/
theorem energy_conserved (P : Parameters) :
    P.mechanicalModel.model.law.IsFirstIntegral P.energy :=
  P.potentialDecomposition.mechanicalEnergy_conserved P.metric (Cartesian.flatConnection 6)
    P.metric_compatible (fun z => potential_timeDerivative P.coupling z.property) rfl

/-- The Lagrangian energy is the same conserved mechanical quantity. -/
theorem lagrangian_energy (P : Parameters) (z : domain.Point) :
    P.lagrangian.energy z = P.energy z :=
  P.metric.naturalOn_energy (potential P.coupling) baseDomain.covers_evolutionDomain z

/-- The Legendre momentum is the pair of inertial momenta `mᵢ vᵢ`. -/
theorem lagrangian_momentum (P : Parameters) (z : domain.Point) :
    P.lagrangian.momentum z = Particles.forceCovector
      (fun i => P.mass i • Particles.component 2 3 i (domain.velocity z)) := by
  exact (P.metric.naturalOn_momentum (potential P.coupling)
    baseDomain.covers_evolutionDomain z).trans
      (Particles.massMetric_flat 2 3 P.mass P.mass_positive _ _)

/-- The global Legendre diffeomorphism over all collision-free base points. -/
def legendreDiffeomorph (P : Parameters) :
    Diffeomorph Configuration.evolutionModel Configuration.extendedPhaseModel
      domain.Point baseDomain.phaseDomain.Point ∞ :=
  P.metric.legendreDiffeomorphOn baseDomain

/-- The Legendre map sends each velocity pair to the pair of inertial momenta. -/
theorem legendreDiffeomorph_apply (P : Parameters) (z : domain.Point) :
    (P.legendreDiffeomorph z).val =
      (domain.time z, ⟨domain.configuration z, Particles.forceCovector
        (fun i => P.mass i • Particles.component 2 3 i (domain.velocity z))⟩) := by
  change (domain.time z, (⟨domain.configuration z,
    P.metric.flat (domain.configuration z) (domain.velocity z)⟩ : Configuration.PhaseSpace)) = _
  dsimp only [metric]
  rw [Particles.massMetric_flat]

/-- The Hamiltonian on all momenta above the collision-free base domain. -/
def hamiltonian (P : Parameters) : Hamiltonian baseDomain.phaseDomain :=
  P.metric.naturalHamiltonianOn (potential P.coupling)

/-- A collision-free phase point written using the two spatial momentum vectors. -/
def phasePoint (t : ℝ) (q : PositionSpace) (hq : separation q ≠ 0)
    (p : Fin 2 → SpatialVector) : baseDomain.phaseDomain.Point :=
  ⟨(t, ⟨q, Particles.forceCovector p⟩), hq⟩

/-- Spatial momentum pairs represent every covector in the admitted phase domain. -/
theorem exists_phasePoint (w : baseDomain.phaseDomain.Point) :
    ∃ (t : ℝ) (q : PositionSpace) (hq : separation q ≠ 0) (p : Fin 2 → SpatialVector),
      phasePoint t q hq p = w := by
  obtain ⟨p, hp⟩ := Particles.forceCovector_surjective 2 3 w.val.2.snd
  refine ⟨w.val.1, w.val.2.proj, w.property, p, ?_⟩
  apply Subtype.ext
  change (w.val.1, ⟨w.val.2.proj, Particles.forceCovector p⟩) = w.val
  rw [hp]

/-- The inverse Legendre map divides each momentum by its positive particle mass. -/
theorem legendreDiffeomorph_symm_apply (P : Parameters) (t : ℝ) (q : PositionSpace)
    (hq : separation q ≠ 0) (p : Fin 2 → SpatialVector) :
    (P.legendreDiffeomorph.symm (phasePoint t q hq p)).val =
      Configuration.state t q (Particles.assemble 2 3 (fun i => (P.mass i)⁻¹ • p i)) := by
  change Configuration.state t q (P.metric.sharp q (Particles.forceCovector p)) = _
  dsimp only [metric]
  rw [Particles.massMetric_sharp_forceCovector]

/-- The Hamiltonian has the usual kinetic-energy-in-momenta formula. -/
theorem hamiltonian_formula (P : Parameters) (t : ℝ) (q : PositionSpace)
    (hq : separation q ≠ 0) (p : Fin 2 → SpatialVector) :
    P.hamiltonian (phasePoint t q hq p) =
      ‖p 0‖ ^ 2 / (2 * P.firstMass) + ‖p 1‖ ^ 2 / (2 * P.secondMass) -
      P.coupling / ‖separation q‖ := by
  rw [hamiltonian, P.metric.naturalHamiltonianOn_apply]
  change (1 / 2 : ℝ) * Particles.forceCovector p
      (P.metric.sharp q (Particles.forceCovector p)) + -P.coupling / ‖separation q‖ = _
  dsimp only [metric]
  rw [Particles.massMetric_dual_kinetic_energy, Fin.sum_univ_two]
  simp only [mass, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The Hamiltonian pulls back to the same mechanical energy under the Legendre map. -/
theorem hamiltonian_legendre_energy (P : Parameters) (z : domain.Point) :
    P.hamiltonian ⟨P.lagrangian.legendre z, z.property⟩ = P.energy z := by
  exact (P.metric.naturalHamiltonianOn_legendre_energy (potential P.coupling) z).trans
    (P.lagrangian_energy z)

/-- Every particle motion is equivalent to a Hamiltonian motion with its metric momentum. -/
theorem motion_iff_hamiltonian (P : Parameters) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) :
    γ.IsMotion P.mechanicalModel.model.law ↔ ∃ σ : Hamiltonian.History Configuration I,
      (∀ t, σ t = ⟨γ.history t, P.metric.flat (γ.history t) (γ.history.velocity t)⟩) ∧
      P.hamiltonian.IsMotion σ :=
  (P.stationary_iff_motion γ).symm.trans
    (P.metric.three_formulationsOn (potential P.coupling) γ).2.1

/-- Every Hamiltonian motion reconstructs exactly one admitted particle motion. -/
theorem hamiltonian_reconstruct (P : Parameters) {I : TimeInterval}
    (σ : Hamiltonian.History Configuration I) (hσ : P.hamiltonian.IsMotion σ) :
    ∃! γ : AdmissibleHistory domain I,
      γ.IsMotion P.mechanicalModel.model.law ∧ P.lagrangian.IsStationary γ ∧
      ∀ t, σ t = ⟨γ.history t, P.metric.flat (γ.history t) (γ.history.velocity t)⟩ := by
  obtain ⟨γ, hγ, huniq⟩ := P.metric.natural_reconstructOn (potential P.coupling) σ hσ
  refine ⟨γ, ⟨(P.stationary_iff_motion γ).mp hγ.2.1, hγ.2⟩, ?_⟩
  intro δ hδ
  apply huniq δ
  exact ⟨(P.metric.three_formulationsOn (potential P.coupling) δ).1.mpr hδ.2.1, hδ.2⟩

end Parameters

end AOCM.TwoBodyGravity
