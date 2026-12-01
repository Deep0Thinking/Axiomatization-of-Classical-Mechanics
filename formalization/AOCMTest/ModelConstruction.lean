module

public import AOCM.Examples.TwoBodyGravity
public import AOCM.Particles.AppliedForces

/-!
# Contracts for reusable model assembly

A separate three-particle planar system combines an inverse-distance interaction,
a central spring, a scalar spring, drag and a drive. It uses the public component
constructors and the existing Newtonian model. No field or energy law is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.ModelConstruction
open AOCM

abbrev Q := Particles.Configuration 3 2
abbrev E := Particles.ConfigurationSpace 3 2
abbrev V := Particles.Space 2

def seed : E := Particles.assemble 3 2
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

theorem seed_admitted : Particles.AvoidsPairs (Particles.pairs 3) seed := by
  apply (Particles.avoidsPairs_all_iff seed).mpr
  intro i j hij
  apply sub_ne_zero.mpr
  intro h
  have hx := congrArg (fun v : V => v 0) h
  have hy := congrArg (fun v : V => v 1) h
  fin_cases i <;> fin_cases j
  all_goals simp [seed] at hij hx hy

def baseDomain : PotentialDomain Q := Particles.pairDomain (Particles.pairs 3) seed seed_admitted

abbrev domain := baseDomain.evolutionDomain

theorem separation_ne (x : baseDomain.Point) (i j : Fin 3) (hij : i ≠ j) :
    Particles.separation i j (show E from x.val.2) ≠ 0 :=
  (Particles.avoidsPairs_all_iff _).mp x.property i j hij

def interactions : Fin 3 → SmoothPotentialOn baseDomain :=
  ![Cartesian.inverseDistancePotential baseDomain (Particles.separation 0 1) 2
      (fun x => separation_ne x 0 1 (by decide)),
    Cartesian.centralSpringPotential baseDomain (Particles.separation 1 2) 3 1
      (fun x => separation_ne x 1 2 (by decide)),
    Cartesian.scalarSpringPotential baseDomain (Particles.coordinate 0 0) 4 0]

def potential : SmoothPotentialOn baseDomain := SmoothPotentialOn.sum Finset.univ interactions

def residual : GeneralizedForceLaw domain :=
  (Particles.dragLaw domain (fun _ => 1)).add
    (Particles.driveLaw domain (Particles.coordinate 2 1) 2 3)

def metric : MassMetric Q := Particles.massMetric 3 2 (fun _ => 1) (fun _ => by norm_num)

def mechanicalModel : NewtonianModel :=
  potential.newtonianModel baseDomain.covers_evolutionDomain residual metric
    (Cartesian.flatConnection 6)

def energy :=
  (potential.decompositionWithResidual baseDomain.covers_evolutionDomain residual).mechanicalEnergy
    metric

/-- The assembled potential retains each physical term and counts each pair once. -/
example (x : baseDomain.Point) :
    potential x = -2 / ‖Particles.separation 0 1 (show E from x.val.2)‖ +
      3 / 2 * (‖Particles.separation 1 2 (show E from x.val.2)‖ - 1) ^ 2 +
      4 / 2 * (Particles.coordinate 0 0 (show E from x.val.2)) ^ 2 := by
  change (∑ i : Fin 3, interactions i x) = _
  simp [Fin.sum_univ_succ, interactions, Cartesian.inverseDistancePotential,
    Cartesian.centralSpringPotential, Cartesian.scalarSpringPotential,
    Cartesian.potentialOfConfiguration, SmoothPotentialOn.ofFormula,
    Interaction.inverseDistance, Interaction.centralSpring, Interaction.quadratic, Particles.separation]
  ring

/-- The actual force is the negative sum of potential differentials plus drag and drive. -/
example (z : domain.Point) :
    mechanicalModel.force.toFun z =
      -(∑ i : Fin 3, (interactions i).configurationDifferential
        (domain.time z) (domain.configuration z)) + residual.toFun z := by
  change -potential.configurationDifferential (domain.time z) (domain.configuration z) + _ = _
  exact congrArg (fun α : Q.Covector (domain.configuration z) => -α + residual.toFun z)
    (SmoothPotentialOn.sum_configurationDifferential Finset.univ interactions
      (domain.time z) (domain.configuration z) z.property)

/-- The constructor recovers the drive power minus the three viscous losses. -/
example (z : domain.Point) :
    mechanicalModel.model.law.observableRate energy z =
      2 * Real.cos (3 * domain.time z) * Particles.coordinate 2 1 (domain.velocity z) -
        ∑ i, ‖Particles.component 3 2 i (domain.velocity z)‖ ^ 2 := by
  have h := potential.newtonianModel_energy_balance baseDomain.covers_evolutionDomain
    residual metric (Cartesian.flatConnection 6)
    (Particles.massMetric_compatible 3 2 (fun _ => 1) (fun _ => by norm_num)) z
  change mechanicalModel.model.law.observableRate energy z =
    potential.timeDerivative (domain.time z) (domain.configuration z) + residual.power z at h
  have ht : potential.timeDerivative (domain.time z) (domain.configuration z) = 0 := by
    change (SmoothPotentialOn.sum Finset.univ interactions).timeDerivative
      (domain.time z) (domain.configuration z) = 0
    rw [SmoothPotentialOn.sum_timeDerivative Finset.univ interactions
      (domain.time z) (domain.configuration z) z.property]
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i
    · exact Cartesian.inverseDistancePotential_timeDerivative baseDomain
        (Particles.separation 0 1) 2 (fun x => separation_ne x 0 1 (by decide))
        (domain.time z) (domain.configuration z) z.property
    · exact Cartesian.centralSpringPotential_timeDerivative baseDomain
        (Particles.separation 1 2) 3 1 (fun x => separation_ne x 1 2 (by decide))
        (domain.time z) (domain.configuration z) z.property
    · exact Cartesian.scalarSpringPotential_timeDerivative baseDomain
        (Particles.coordinate 0 0) 4 0 (domain.time z) (domain.configuration z) z.property
  rw [h, ht, zero_add]
  change Particles.linearDrag (fun _ : Fin 3 => (1 : ℝ)) (domain.velocity z) (domain.velocity z) +
    Particles.harmonicDrive (Particles.coordinate 2 1) 2 3 (domain.time z) (domain.velocity z) = _
  rw [Particles.linearDrag_power, Particles.harmonicDrive_power]
  simp only [one_mul]
  ring

/-- Positive masses still produce the expected finite kinetic energy. -/
example (z : domain.Point) : metric.kineticEnergy domain z =
    (1 / 2 : ℝ) * ∑ i, ‖Particles.component 3 2 i (domain.velocity z)‖ ^ 2 := by
  simpa only [metric, one_mul] using Particles.massMetric_kineticEnergy
    (fun _ : Fin 3 => (1 : ℝ)) (fun _ => by norm_num) domain z

/-- General drag is dissipative under exactly the sign hypothesis used by the constructor. -/
example (η : Fin 3 → ℝ) (hη : ∀ i, 0 ≤ η i) (z : domain.Point) :
    (Particles.dragLaw domain η).power z ≤ 0 :=
  Particles.linearDrag_power_nonpos η hη (domain.velocity z)

/-- Repeating a scalar constraint cannot supply a rank-two constraint map. -/
example (A : E →L[ℝ] ℝ) : ¬ Function.Surjective (A.prod A) := by
  intro h
  obtain ⟨v, hv⟩ := h (0, 1)
  have h0 : A v = 0 := congrArg Prod.fst hv
  have h1 : A v = 1 := congrArg Prod.snd hv
  linarith

/-- Reusing the inverse-distance constructor leaves the old two-body force formula intact. -/
example (κ : ℝ) (z : TwoBodyGravity.domain.Point) :
    ((TwoBodyGravity.potential κ).conservativeForce
      TwoBodyGravity.baseDomain.covers_evolutionDomain).toFun z =
        Particles.forceCovector (TwoBodyGravity.forcePair κ
          (TwoBodyGravity.domain.configuration z)) := TwoBodyGravity.conservativeForce_apply κ z

end AOCMTest.ModelConstruction
