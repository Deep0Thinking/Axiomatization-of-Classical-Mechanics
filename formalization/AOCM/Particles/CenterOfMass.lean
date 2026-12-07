/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Balance

/-!
# Uniform center-of-mass motion

Reciprocal internal forces cannot change the uniform motion of the whole system's
center of mass when the external resultant vanishes. Particle masses are fixed
and positive as part of `Model`; no centrality or energy-conservation
assumption is needed. The conclusions hold on the given motion interval.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles.Model

variable {N d : ℕ} (P : Model N d)

/-- The derivative of the mass-weighted position equals total momentum divided by total mass. -/
theorem centerHistory_velocity {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (t : I.Point) :
    IntervalCoordinates.velocity (P.centerHistory γ) t =
      P.centerVelocity (γ.stateHistory t) := by
  have h := (IntervalCoordinates.linearMap_mfderiv (E := ConfigurationSpace N d)
    γ.history (γ.history.contMDiff.of_le (by norm_num)) P.centerOfMass t).symm
  calc
    _ = P.centerOfMass (IntervalCoordinates.velocity γ.history t) := h
    _ = _ := by
      simp [centerOfMass, centerVelocity, linearMomentum, velocity,
        IntervalCoordinates.velocity, ConfigurationHistory.velocity]
      rfl

/-- Momentum conservation needs a vanishing external resultant only along the given motion. -/
theorem linearMomentum_conserved_on (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : γ.IsMotion P.model.law)
    (hext : ∀ t, F.resultant (γ.stateHistory t) = 0) :
    ∀ s t, P.linearMomentum (γ.stateHistory s) =
      P.linearMomentum (γ.stateHistory t) := by
  apply (IntervalCoordinates.rate_zero_iff_constant _
    (P.linearMomentum_regular.comp γ.stateHistory_contMDiff)).mp
  intro t
  exact (P.linearMomentum_balance F hF γ hγ t).trans (hext t)

/-- With reciprocal internal forces and zero external resultant along a motion, the center
follows the affine history determined by its position and velocity at any admitted time. -/
theorem centerOfMass_affine_of_resultant_zero_on (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : γ.IsMotion P.model.law)
    (hext : ∀ t, F.resultant (γ.stateHistory t) = 0) (s t : I.Point) :
    P.centerOfMass (γ.history t) = P.centerOfMass (γ.history s) +
      (t.val - s.val) • P.centerVelocity (γ.stateHistory s) := by
  let v := P.centerVelocity (γ.stateHistory s)
  let ξ := P.centerHistory γ
  let η := IntervalCoordinates.linearHistory I v
  have hv (r : I.Point) : IntervalCoordinates.velocity ξ r = v := by
    rw [show ξ = P.centerHistory γ from rfl, P.centerHistory_velocity]
    exact congrArg (fun p => P.totalMass⁻¹ • p)
      (P.linearMomentum_conserved_on F hF γ hγ hext r s)
  let f : I.Point → Space d := fun r => ξ r - η r
  have hξ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d) 1 ξ :=
    ξ.contMDiff.of_le (by norm_num)
  have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d) 1 η :=
    η.contMDiff.of_le (by norm_num)
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d) 1 f := hξ.sub hη
  have hd (r : I.Point) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d) f r (1 : ℝ) = 0 := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d)
      ((ξ : I.Point → Space d) - (η : I.Point → Space d)) r (1 : ℝ) = 0
    rw [mfderiv_sub (hξ.mdifferentiable (by norm_num) r)
      (hη.mdifferentiable (by norm_num) r)]
    change IntervalCoordinates.velocity ξ r - IntervalCoordinates.velocity η r = 0
    rw [hv, IntervalCoordinates.linearHistory_velocity, sub_self]
  have hc := (IntervalCoordinates.rate_zero_iff_constant f hf).mp hd t s
  change ξ t - t.val • v = ξ s - s.val • v at hc
  change ξ t = ξ s + (t.val - s.val) • v
  calc
    ξ t = (ξ t - t.val • v) + t.val • v := (sub_add_cancel _ _).symm
    _ = (ξ s - s.val • v) + t.val • v := by rw [hc]
    _ = ξ s + (t.val - s.val) • v := by module

/-- No internal propulsion: a vanishing external resultant throughout the domain gives uniform
center-of-mass motion for every admitted motion, for any reciprocal internal forces. -/
theorem centerOfMass_affine (F : Interaction P) (hF : F.Reciprocal)
    (hext : ∀ z, F.resultant z = 0) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (s t : I.Point) :
    P.centerOfMass (γ.history t) = P.centerOfMass (γ.history s) +
      (t.val - s.val) • P.centerVelocity (γ.stateHistory s) :=
  P.centerOfMass_affine_of_resultant_zero_on F hF γ hγ (fun _ => hext _) s t

/-- An initially stationary center of mass cannot be displaced by reciprocal internal forces
alone. Individual particles may move; only the initial total momentum must vanish. -/
theorem centerOfMass_constant_of_initial_momentum_zero (F : Interaction P)
    (hF : F.Reciprocal) {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : γ.IsMotion P.model.law) (hext : ∀ t, F.resultant (γ.stateHistory t) = 0)
    (s : I.Point) (hp : P.linearMomentum (γ.stateHistory s) = 0) (t : I.Point) :
    P.centerOfMass (γ.history t) = P.centerOfMass (γ.history s) := by
  rw [P.centerOfMass_affine_of_resultant_zero_on F hF γ hγ hext s t]
  simp [centerVelocity, hp]

end AOCM.Particles.Model
