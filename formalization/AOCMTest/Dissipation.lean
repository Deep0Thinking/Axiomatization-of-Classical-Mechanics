module

public import AOCM.Examples.QuadraticDragObstruction

/-!
# Contracts for energy-return obstructions

The pendulum tests retain the actual circle and tangent velocities. The undamped
oscillator provides a nonconstant periodic motion with constant energy, showing
why nonnegative loss alone cannot imply the strict-dissipation conclusion.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest.Dissipation
open AOCM

/-- Positive quadratic drag detects rest in the intrinsic tangent fiber, without an angle lift. -/
example (c : ℝ) (hc : 0 < c) (z : Pendulum.domain.Point) :
    c * |QuadraticDragPendulum.angularRate z| ^ 3 = 0 ↔ Pendulum.domain.velocity z = 0 :=
  QuadraticDragPendulum.powerLoss_eq_zero_iff c hc z

/-- The physical kinetic-plus-height energy cannot return while the constrained bob moves. -/
example (g c : ℝ) (hc : 0 < c) {I : TimeInterval}
    (γ : AdmissibleHistory Pendulum.domain I)
    (hγ : (QuadraticDragPendulum.mechanicalModel g c).IsIdealMotion γ)
    (s t : I.Point) (hst : s.val < t.val)
    (hreturn : (1 / 2 : ℝ) *
        ‖Pendulum.ambientVelocity (γ.history s) (γ.history.velocity s)‖ ^ 2 +
          g * Pendulum.position (γ.history s) 1 =
      (1 / 2 : ℝ) * ‖Pendulum.ambientVelocity (γ.history t) (γ.history.velocity t)‖ ^ 2 +
          g * Pendulum.position (γ.history t) 1) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ.history u = γ.history s := by
  apply QuadraticDragPendulum.configuration_constant_on_Icc_of_energy_eq g c hc γ hγ s t hst
  simpa only [QuadraticDragPendulum.energy_eq, AdmissibleHistory.stateHistory_configuration,
    AdmissibleHistory.stateHistory_velocity] using hreturn

/-- Positive-period return is stated in the actual tangent bundle, without an angle lift
and without requiring the time coordinate to be periodic. -/
example (g c : ℝ) (hc : 0 < c)
    (γ : AdmissibleHistory Pendulum.domain TimeInterval.all)
    (hγ : (QuadraticDragPendulum.mechanicalModel g c).IsIdealMotion γ)
    (T : ℝ) (hT : 0 < T)
    (hperiodic : Function.Periodic
      (fun r : ℝ => (γ.history.stateHistory ⟨r, Set.mem_univ _⟩).2) T) :
    ∀ s t, γ.history s = γ.history t :=
  QuadraticDragPendulum.configuration_constant_of_periodic_state g c hc γ hγ T hT hperiodic

/-- Semidefinite loss allows a nonconstant periodic oscillator. The state returning after
one period is the position–velocity pair, not the time-extended state. -/
example : ∃ q : ℝ → ℝ, ContDiff ℝ 2 q ∧
    (∀ t, HasDerivAt (Coordinates.stateHistory q)
      (Coordinates.field (fun z => -z.2.1) (Coordinates.stateHistory q t)) t) ∧
    Function.Periodic (fun t => (q t, deriv q t)) (2 * Real.pi) ∧
    (∀ t, (1 / 2 : ℝ) * ((q t) ^ 2 + (deriv q t) ^ 2) = 1 / 2) ∧
    q (Real.pi / 2) ≠ q 0 := by
  refine ⟨Real.sin, Real.contDiff_sin, ?_, ?_, ?_, ?_⟩
  · intro t
    apply (Coordinates.motion_iff_secondOrder Real.contDiff_sin _ t).mpr
    simp [Coordinates.stateHistory, Real.deriv_sin, Real.deriv_cos]
  · intro t
    simp only [Real.deriv_sin, Real.sin_periodic t, Real.cos_periodic t]
  · intro t
    rw [Real.deriv_sin, Real.sin_sq_add_cos_sq]
    norm_num
  · simp

end AOCMTest.Dissipation
