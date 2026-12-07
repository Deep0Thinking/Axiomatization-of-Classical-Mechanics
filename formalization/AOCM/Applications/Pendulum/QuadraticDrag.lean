/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Pendulum.Model
public import AOCM.Constraints.Construction
public import AOCM.Constraints.Holonomic
public import AOCM.Models.QuadraticDrag
public import AOCM.Particles.AppliedForces
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# A constrained pendulum with quadratic angular drag

The bob has unit mass and unit length. The configuration is the actual unit
circle embedded in the plane. Gravity and an independently prescribed drag
covector construct a C¹ holonomic model. No angular ODE, reaction or
energy law is assumed. Positive `g` and nonnegative `c` give the usual physical
parameters; the construction itself also makes sense for other real values.

This benchmark establishes construction, ideal-motion correspondence, reaction
reconstruction and energy balance. It does not assert global existence,
stability or convergence.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- The ambient Cartesian fibers are the native plane and its continuous dual.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.QuadraticDragPendulum
open Pendulum (Plane configuration domain position ambientVelocity inclusion planeMetric)

abbrev Ambient := Cartesian.configuration 2
abbrev ambientDomain := Examples.fullDomain Ambient

local instance : ChartedSpace Ambient.ModelSpace Plane :=
  inferInstanceAs (ChartedSpace Plane Plane)

/-- Cartesian coordinate covectors, independent of position and motion. -/
def coord (j : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) j

/-- On the unit circle, this covector measures signed angular velocity. -/
def angularCovector (x : Plane) : Plane →L[ℝ] ℝ :=
  (-x 1) • coord 0 + (x 0) • coord 1

/-- The angular covector varies smoothly with the ambient position. -/
theorem angularCovector_contDiff : ContDiff ℝ ∞ angularCovector := by
  unfold angularCovector
  fun_prop

/-- The angular rate uses the actual tangent map of the circle embedding. -/
def angularRate (z : domain.Point) : ℝ :=
  angularCovector (position (domain.configuration z))
    (ambientVelocity (domain.configuration z) (domain.velocity z))

/-- The angular covector evaluates to one on the positively oriented unit tangent. -/
theorem angularCovector_tangent (a : ℝ) :
    angularCovector (CircleKinematics.position a) (CircleKinematics.tangent a) = 1 := by
  rw [CircleKinematics.position_eq, CircleKinematics.tangent_eq]
  simp only [angularCovector, coord, add_apply, smul_apply, smul_eq_mul,
    PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq a]

/-- Any C² angular lift has exactly the angular rate used by the force law.
The construction does not assume that every circle history has a chosen global lift. -/
theorem angularRate_of_lift {I : TimeInterval} (γ : AdmissibleHistory domain I)
    (θ : IntervalCoordinates.History I ℝ)
    (hθ : ∀ t, position (γ.history t) = CircleKinematics.position (θ t)) (t : I.Point) :
    angularRate (γ.stateHistory t) = IntervalCoordinates.velocity θ t := by
  have he : (inclusion.mapHistory γ.history : IntervalCoordinates.History I Plane) =
      CircleKinematics.history θ := by
    apply DFunLike.ext
    exact hθ
  have hv : ambientVelocity (γ.history t) (γ.history.velocity t) =
      IntervalCoordinates.velocity θ t • CircleKinematics.tangent (θ t) := by
    rw [← Pendulum.ambient_history_velocity, he, CircleKinematics.history_velocity]
  change angularCovector (position (γ.history t))
    (ambientVelocity (γ.history t) (γ.history.velocity t)) = _
  rw [hv, hθ, map_smul, angularCovector_tangent, smul_eq_mul, mul_one]

/-- Ambient drag acts along the circle's oriented tangent covector. -/
def ambientDrag (c : ℝ) (z : ambientDomain.Point) : Plane →L[ℝ] ℝ :=
  QuadraticDrag.force c
    (angularCovector (ambientDomain.configuration z) (ambientDomain.velocity z)) •
      angularCovector (ambientDomain.configuration z)

/-- The ambient drag is C¹ also at rest. -/
theorem ambientDrag_contMDiff (c : ℝ) :
    ContMDiff Ambient.evolutionModel 𝓘(ℝ, Plane →L[ℝ] ℝ) 1 (ambientDrag c) := by
  have hα := angularCovector_contDiff.contMDiff.comp ambientDomain.configuration_smooth
  have hω := hα.clm_apply (Particles.velocityProjection_smooth (N := 1) (d := 2) ambientDomain)
  exact ((QuadraticDrag.force_contDiff c).contMDiff.comp
    (hω.of_le (by simp))).smul (hα.of_le (by simp))

/-- Applied ambient force is gravity plus drag. -/
def ambientApplied (g c : ℝ) (z : ambientDomain.Point) : Plane →L[ℝ] ℝ :=
  (-g) • coord 1 + ambientDrag c z

/-- The complete applied covector family is C¹ in the actual ambient bundle. -/
theorem ambientApplied_regular (g c : ℝ) :
    ContMDiff Ambient.evolutionModel Ambient.cotangentModel 1
      (fun z => (⟨ambientDomain.configuration z, ambientApplied g c z⟩ :
        Ambient.CotangentBundle)) :=
  Particles.covector_regular (N := 1) (d := 2) ambientDomain (by simp) _
    (contMDiff_const.add (ambientDrag_contMDiff c))

/-- The actual constrained Newtonian model; its C¹ parameter is essential. -/
def mechanicalModel (g c : ℝ) : HolonomicNewtonianModel 1 :=
  inclusion.modelOfAmbient planeMetric domain ambientDomain
    (fun _ => Set.mem_univ _) (ambientApplied g c) (ambientApplied_regular g c)

/-- The model is constructed from the applied force, metric and embedding. -/
abbrev model (g c : ℝ) : MechanicalModel := (mechanicalModel g c).model

/-- The constructed maximal motion is an ideal constrained motion through the given state. -/
theorem maximal_motion_ideal (g c : ℝ) (z : domain.Point) :
    (mechanicalModel g c).IsIdealMotion (MaximalMotion.motion (model g c) z).admissibleHistory :=
  ((mechanicalModel g c).ideal_iff_intrinsic _).2.mpr
    (MaximalMotion.motion (model g c) z).equation

/-- Drag alone is pulled back through the same constraint geometry. -/
def dragModel (c : ℝ) : HolonomicNewtonianModel 1 :=
  inclusion.modelOfAmbient planeMetric domain ambientDomain
    (fun _ => Set.mem_univ _) (ambientDrag c)
    (Particles.covector_regular (N := 1) (d := 2) ambientDomain (by simp) _ (ambientDrag_contMDiff c))

/-- Power of the constructed residual force is exactly the cubic angular loss. -/
theorem drag_power (c : ℝ) (z : domain.Point) :
    (dragModel c).inducedForce.power z = -c * |angularRate z| ^ 3 := by
  change QuadraticDrag.force c (angularRate z) * angularRate z = _
  exact QuadraticDrag.power c (angularRate z)

/-- Ambient gravitational potential for unit mass. -/
def ambientPotential (g : ℝ) : SmoothPotential Ambient :=
  ⟨fun tx => g * coord 1 tx.2,
    contMDiff_const.mul ((coord 1).contMDiff.comp contMDiff_snd)⟩

/-- Gravity is the negative configuration differential of the stated potential. -/
theorem ambientPotential_differential (g t : ℝ) (x : Plane) :
    (ambientPotential g).toPotential.configurationDifferential t x = g • coord 1 := by
  rw [SmoothPotential.configurationDifferential_eq_mfderiv]
  exact (g • coord 1).hasMFDerivAt.mfderiv

/-- A verified split into gravity and the constructed drag force. -/
def decomposition (g c : ℝ) : PotentialDecomposition (mechanicalModel g c).inducedForce where
  potential := ((mechanicalModel g c).pullPotential (ambientPotential g)).toPotential
  residual := (dragModel c).inducedForce
  equation z := by
    change domain.Point at z
    ext w
    change configuration.Velocity (domain.configuration z) at w
    rw [(mechanicalModel g c).pullPotential_differential, ambientPotential_differential]
    change ((-g) * coord 1 (ambientVelocity (domain.configuration z) w) +
      ambientDrag c (inclusion.admittedStateMap domain ambientDomain
        (fun _ => Set.mem_univ _) z) (ambientVelocity (domain.configuration z) w)) = _
    change -g * coord 1 (ambientVelocity (domain.configuration z) w) +
      ambientDrag c (inclusion.admittedStateMap domain ambientDomain
        (fun _ => Set.mem_univ _) z) (ambientVelocity (domain.configuration z) w) =
      -(g * coord 1 (ambientVelocity (domain.configuration z) w)) +
      ambientDrag c (inclusion.admittedStateMap domain ambientDomain
        (fun _ => Set.mem_univ _) z) (ambientVelocity (domain.configuration z) w)
    ring

/-- Mechanical energy of this same model, with the supplied gravitational potential. -/
def energy (g c : ℝ) : domain.Point → ℝ :=
  (decomposition g c).mechanicalEnergy (mechanicalModel g c).metric

/-- The energy has its usual kinetic-plus-height expression. -/
theorem energy_eq (g c : ℝ) (z : domain.Point) :
    energy g c z = (1 / 2 : ℝ) *
      ‖ambientVelocity (domain.configuration z) (domain.velocity z)‖ ^ 2 +
        g * position (domain.configuration z) 1 := by
  change (1 / 2 : ℝ) * Pendulum.circleMetric.form _ _ _ + _ = _
  rw [Pendulum.circleMetric_apply, real_inner_self_eq_norm_sq]
  rfl

/-- The potential has no explicit time dependence. -/
theorem potential_timeDerivative (g c t : ℝ) (q : configuration.Carrier) :
    (decomposition g c).potential.timeDerivative t q = 0 := by
  let V := (mechanicalModel g c).pullPotential (ambientPotential g)
  have hU := V.contMDiff.mdifferentiable (by simp) (t, q)
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod configuration.model)
      (fun r : ℝ => (r, q)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] configuration.Velocity q)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const q t)
  have h := mfderiv_comp_apply t hU hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv] at h
  change (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun _ : ℝ => g * position q 1) t (1 : ℝ)) =
      (decomposition g c).potential.timeDerivative t q at h
  simpa only [mfderiv_const, zero_apply] using h.symm

/-- The evolution law dissipates precisely the cubic angular power. -/
theorem energy_balance (g c : ℝ) (z : domain.Point) :
    (model g c).law.observableRate (energy g c) z = -c * |angularRate z| ^ 3 := by
  have h := (decomposition g c).mechanicalEnergy_balance (mechanicalModel g c).metric
    (mechanicalModel g c).metric.leviCivita (mechanicalModel g c).metric.leviCivita_compatible z
  change (model g c).law.observableRate (energy g c) z = _ at h
  rw [h, potential_timeDerivative, zero_add]
  exact drag_power c z

/-- Along every ideal motion, the actual derivative has the same dissipative value. -/
theorem energy_balance_on_motion (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) (hγ : (mechanicalModel g c).IsIdealMotion γ)
    (t : I.Point) :
    TimeInterval.scalarDeriv (energy g c ∘ γ.stateHistory) t =
      -c * |angularRate (γ.stateHistory t)| ^ 3 := by
  rw [(model g c).law.observableRate_on_motion (energy g c)
    ((decomposition g c).mechanicalEnergy_contMDiff (mechanicalModel g c).metric) γ
    (((mechanicalModel g c).ideal_iff_intrinsic γ).2.mp hγ), energy_balance]

/-- Dissipation is nonpositive when the drag coefficient is nonnegative. -/
theorem energy_rate_nonpos (g c : ℝ) (hc : 0 ≤ c) (z : domain.Point) :
    (model g c).law.observableRate (energy g c) z ≤ 0 := by
  rw [energy_balance]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
    (pow_nonneg (abs_nonneg _) _)

/-- The actual reconstructed reaction annihilates every tangent displacement. -/
theorem reaction_ideal (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) (hγ : (mechanicalModel g c).IsIdealMotion γ)
    (t : I.Point) :
    inclusion.IsIdealReaction (γ.history t) ((mechanicalModel g c).reactionValue γ t) :=
  ((mechanicalModel g c).ideal_iff_intrinsic γ).1.mp hγ t

/-- The ideal reaction supplies no power along a fixed-circle motion. -/
theorem reaction_power_zero (g c : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) (hγ : (mechanicalModel g c).IsIdealMotion γ)
    (t : I.Point) :
    (mechanicalModel g c).reactionValue γ t
      (ambientVelocity (γ.history t) (γ.history.velocity t)) = 0 :=
  congrArg (fun α => α (γ.history.velocity t)) (reaction_ideal g c γ hγ t)

end AOCM.QuadraticDragPendulum
