/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.NaturalCoordinates
public import AOCM.Reference.Changes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Natural Newtonian–Lagrangian correspondence and boundary terms
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- Equality of the constructed laws for natural systems. -/
theorem newton_lagrange (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    (g.naturalLagrangian U D).dynamics (g.natural_regular U D) =
      g.lawOfForce g.leviCivita (U.conservativeForce D) := by
  apply g.associatedForce_injective g.leviCivita
  rw [g.associatedForce_lawOfForce]
  apply GeneralizedForceLaw.ext
  funext z
  exact g.natural_dynamics_acceleration U g.leviCivita g.leviCivita_compatible z

theorem natural_stationary_iff_Newton (U : SmoothPotential Q) {D : EvolutionDomain Q}
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalLagrangian U D).IsStationary γ ↔
      ∀ t, g.leviCivita.acceleration γ.history t =
        -g.sharp (γ.history t) (U.toPotential.configurationDifferential t.val (γ.history t)) := by
  rw [← (g.naturalLagrangian U D).dynamics_stationary (g.natural_regular U D) γ,
    g.newton_lagrange, g.isMotion_iff_Newton]
  apply forall_congr'
  intro t
  change g.flat (γ.history t) (g.leviCivita.acceleration γ.history t) =
    -U.toPotential.configurationDifferential t.val (γ.history t) ↔ _
  rw [g.flat_eq_iff, map_neg]

/-- Derived from the momentum formula and the energy definitions. -/
theorem natural_energy (U : SmoothPotential Q) (D : EvolutionDomain Q) (z : D.Point) :
    (g.naturalLagrangian U D).energy z = g.kineticEnergy D z + U.onStates D z := by
  unfold Lagrangian.energy
  rw [g.natural_momentum]
  change g.form (D.configuration z) (D.velocity z) (D.velocity z) -
    ((1 / 2 : ℝ) * g.form (D.configuration z) (D.velocity z) (D.velocity z) - U.onStates D z) =
    (1 / 2 : ℝ) * g.form (D.configuration z) (D.velocity z) (D.velocity z) + U.onStates D z
  ring
end MassMetric

namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Add the actual total time derivative of a smooth scalar function. -/
def addBoundary (χ : SmoothPotential Q) : Lagrangian D :=
  ⟨fun z => L z + χ.totalDerivative D z, L.contMDiff.add (χ.totalDerivative_smooth D)⟩

namespace Variation

variable {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Variation γ a b)

/-- Every allowed variation curve has a continuous action integrand on its segment. -/
theorem integrand_continuousOn {e : ℝ} (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) :
    ContinuousOn
      (fun t => L.extend (Q.state t (V.toFun (e, t))
        (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => V.toFun (e, s)) t (1 : ℝ)))) (Set.Icc a b) := by
  intro t ht
  have hL : ContinuousAt L.extend
      (Q.state t (V.toFun (e, t))
        (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => V.toFun (e, s)) t (1 : ℝ))) :=
    (L.extend_contMDiffAt ⟨_, V.admitted e he t ht⟩).continuousAt
  exact hL.comp_continuousWithinAt
    (f := fun s => Q.state s (V.toFun (e, s))
      (mfderiv 𝓘(ℝ, ℝ) Q.model (fun u => V.toFun (e, u)) s (1 : ℝ)))
    (V.state_continuousOn he t ht)

/-- Adding a total time derivative changes the action by the endpoint values. -/
theorem action_addBoundary (χ : SmoothPotential Q) (hab : a ≤ b) {e : ℝ}
    (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) :
    (L.addBoundary χ).action a b (fun t => V.toFun (e, t)) =
      L.action a b (fun t => V.toFun (e, t)) +
        (χ (b, V.toFun (e, b)) - χ (a, V.toFun (e, a))) := by
  let z := fun t => Q.state t (V.toFun (e, t))
    (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => V.toFun (e, s)) t (1 : ℝ))
  have hL : IntervalIntegrable (fun t => L.extend (z t)) MeasureTheory.volume a b :=
    (V.integrand_continuousOn L he).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable (fun t => (L.addBoundary χ).extend (z t))
      MeasureTheory.volume a b :=
    (V.integrand_continuousOn (L.addBoundary χ) he).intervalIntegrable_of_Icc hab
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun s => χ (s, V.toFun (e, s)))
        ((L.addBoundary χ).extend (z t) - L.extend (z t)) t := by
    rw [Set.uIcc_of_le hab] at ht
    convert! χ.curve_hasDerivAt
      ((V.slice_contMDiffAt he ht).mdifferentiableAt (by norm_num)) using 1
    unfold extend
    rw [dite_eq_left (V.admitted e he t ht), dite_eq_left (V.admitted e he t ht)]
    change L ⟨z t, _⟩ +
      (χ.toPotential.timeDerivative t (V.toFun (e, t)) +
        χ.toPotential.configurationDifferential t (V.toFun (e, t))
          (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => V.toFun (e, s)) t (1 : ℝ))) -
      L ⟨z t, _⟩ = _
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hB.sub hL)
  rw [intervalIntegral.integral_sub hB hL] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Fixed endpoints make the action shift independent of the variation parameter near zero. -/
theorem action_addBoundary_eventually_eq (χ : SmoothPotential Q) (hab : a ≤ b) :
    (fun e => (L.addBoundary χ).action a b (fun t => V.toFun (e, t))) =ᶠ[nhds 0]
      (fun e => L.action a b (fun t => V.toFun (e, t)) +
        (χ (b, I.extend γ.history b) - χ (a, I.extend γ.history a))) := by
  filter_upwards [isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Set.Ioo (-V.epsilon) V.epsilon from
      ⟨neg_neg_of_pos V.epsilon_positive, V.epsilon_positive⟩)] with e he
  rw [V.action_addBoundary L χ hab he, (V.endpoints e he).1, (V.endpoints e he).2]

end Variation

/-- First variations, not just equations of motion, are preserved. -/
theorem boundary_stationary (χ : SmoothPotential Q) {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (L.addBoundary χ).IsStationary γ ↔ L.IsStationary γ := by
  unfold IsStationary
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  apply forall_congr'
  intro hI
  apply forall_congr'
  intro V
  rw [(V.action_addBoundary_eventually_eq L χ hab.le).deriv_eq, deriv_add_const]

/-- Locally in an admitted velocity fiber, a boundary term is affine in velocity. -/
theorem boundary_fiber_eventually_eq (χ : SmoothPotential Q) (z : D.Point) :
    (L.addBoundary χ).fiberFunction (D.time z) (D.configuration z) =ᶠ[nhds (D.velocity z)]
      (fun v => L.fiberFunction (D.time z) (D.configuration z) v +
        (χ.toPotential.timeDerivative (D.time z) (D.configuration z) +
          χ.toPotential.configurationDifferential (D.time z) (D.configuration z) v)) := by
  filter_upwards [D.eventually_state_mem z] with v hv
  unfold fiberFunction extend
  rw [dite_eq_left hv, dite_eq_left hv]
  rfl

/-- A boundary term shifts canonical momentum by its configuration differential. -/
theorem boundary_momentum (χ : SmoothPotential Q) (z : D.Point) :
    (L.addBoundary χ).momentum z = L.momentum z +
      χ.toPotential.configurationDifferential (D.time z) (D.configuration z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  unfold momentum
  rw [(L.boundary_fiber_eventually_eq χ z).fderiv_eq]
  have hL := (L.fiberFunction_contDiffAt z).differentiableAt (by simp)
  have hχ := (χ.toPotential.configurationDifferential (D.time z)
    (D.configuration z)).hasFDerivAt (x := D.velocity z) |>.const_add
      (χ.toPotential.timeDerivative (D.time z) (D.configuration z))
  exact (hL.hasFDerivAt.add hχ).fderiv

/-- A boundary term leaves the velocity Hessian unchanged. -/
theorem boundary_velocityHessian (χ : SmoothPotential Q) (z : D.Point) :
    (L.addBoundary χ).velocityHessian z = L.velocityHessian z := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  have he : fderiv ℝ ((L.addBoundary χ).fiberFunction (D.time z) (D.configuration z))
      =ᶠ[nhds (D.velocity z)]
      (fun v => fderiv ℝ (L.fiberFunction (D.time z) (D.configuration z)) v +
        χ.toPotential.configurationDifferential (D.time z) (D.configuration z)) := by
    filter_upwards [D.eventually_state_mem z] with v hv
    exact L.boundary_momentum χ ⟨Q.state (D.time z) (D.configuration z) v, hv⟩
  unfold velocityHessian
  rw [he.fderiv_eq, fderiv_add_const]

/-- A boundary term shifts Lagrangian energy by minus its explicit time derivative. -/
theorem boundary_energy (χ : SmoothPotential Q) (z : D.Point) :
    (L.addBoundary χ).energy z = L.energy z -
      χ.toPotential.timeDerivative (D.time z) (D.configuration z) := by
  unfold energy
  rw [L.boundary_momentum]
  change L.momentum z (D.velocity z) +
    χ.toPotential.configurationDifferential (D.time z) (D.configuration z) (D.velocity z) -
    (L z + (χ.toPotential.timeDerivative (D.time z) (D.configuration z) +
      χ.toPotential.configurationDifferential (D.time z) (D.configuration z) (D.velocity z))) = _
  ring
end Lagrangian
end AOCM
