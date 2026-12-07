/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Pendulum.QuadraticDrag
public import AOCM.Energy.Dissipation

/-!
# Energy-return obstruction for a pendulum with quadratic drag

The angular covector detects every nonzero tangent velocity of the actual unit
circle. Positive drag therefore dissipates energy strictly away from rest,
without choosing a global angular lift or imposing C² regularity on the drag.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Align the circle's actual tangent fibers with its embedded plane representatives.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.QuadraticDragPendulum
open Pendulum (Plane configuration domain position ambientVelocity)

/-- The angular covector detects rest in the actual tangent fiber of the unit circle. -/
theorem angularRate_eq_zero_iff (z : domain.Point) :
    angularRate z = 0 ↔ domain.velocity z = 0 := by
  let q := domain.configuration z
  let w := ambientVelocity q (domain.velocity z)
  have ht : position q 0 * w 0 + position q 1 * w 1 = 0 := by
    have h := (Pendulum.tangent_representation q w).mp ⟨domain.velocity z, rfl⟩
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, mul_comm] using h
  have hn : (position q 0) ^ 2 + (position q 1) ^ 2 = 1 := by
    have hq : ‖position q‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right, position] using q.property
    have h := real_inner_self_eq_norm_sq (position q)
    rw [hq] at h
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, pow_two, one_mul] using h
  constructor
  · intro h
    have hc : -position q 1 * w 0 + position q 0 * w 1 = 0 := by
      simpa only [angularRate, angularCovector, coord, add_apply, smul_apply,
        smul_eq_mul, PiLp.proj_apply] using h
    have hw : w = 0 := by
      ext j
      fin_cases j
      · change w 0 = 0
        linear_combination position q 0 * ht - position q 1 * hc - w 0 * hn
      · change w 1 = 0
        linear_combination position q 1 * ht + position q 0 * hc - w 1 * hn
    apply Pendulum.tangent_representation_injective q
    exact hw.trans (map_zero (Pendulum.inclusion.differential q)).symm
  · intro h
    simp only [angularRate, h, ambientVelocity, map_zero]

/-- The stored energy is C¹ on the same admitted state domain. -/
theorem energy_contMDiff (g c : ℝ) :
    ContMDiff configuration.evolutionModel 𝓘(ℝ, ℝ) 1 (energy g c) :=
  (decomposition g c).mechanicalEnergy_contMDiff (mechanicalModel g c).metric

/-- Cubic power loss of the actual drag force. -/
def powerLoss (c : ℝ) (z : domain.Point) : ℝ := c * |angularRate z| ^ 3

/-- The power loss is regular across rest, despite the force being only C¹. -/
theorem powerLoss_contMDiff (c : ℝ) :
    ContMDiff configuration.evolutionModel 𝓘(ℝ, ℝ) 1 (powerLoss c) := by
  have h := (dragModel c).inducedForce.power_contMDiff.neg
  convert! h using 1
  funext z
  rw [drag_power]
  simp only [powerLoss, neg_mul, neg_neg]

/-- Nonnegative coefficients give nonnegative loss. -/
theorem powerLoss_nonneg (c : ℝ) (hc : 0 ≤ c) (z : domain.Point) :
    0 ≤ powerLoss c z := mul_nonneg hc (pow_nonneg (abs_nonneg _) _)

/-- Strictly positive drag detects every nonzero velocity of the constrained bob. -/
theorem powerLoss_eq_zero_iff (c : ℝ) (hc : 0 < c) (z : domain.Point) :
    powerLoss c z = 0 ↔ domain.velocity z = 0 := by
  rw [powerLoss, mul_eq_zero]
  simp only [ne_of_gt hc, false_or, pow_eq_zero_iff (by norm_num : 3 ≠ 0),
    abs_eq_zero, angularRate_eq_zero_iff]

/-- Returning to the same position–velocity state returns the stored energy;
the time coordinate is allowed to change. -/
theorem energy_eq_of_kinematicState_eq (g c : ℝ) (z w : domain.Point)
    (h : z.val.2 = w.val.2) : energy g c z = energy g c w := by
  rw [energy_eq, energy_eq]
  exact congrArg (fun s : configuration.KinematicState =>
    (1 / 2 : ℝ) * ‖ambientVelocity s.proj s.snd‖ ^ 2 + g * position s.proj 1) h

/-- With strictly positive drag, the energy derivative vanishes exactly at rest. -/
theorem energy_rate_eq_zero_iff (g c : ℝ) (hc : 0 < c) (z : domain.Point) :
    (model g c).law.observableRate (energy g c) z = 0 ↔ domain.velocity z = 0 := by
  rw [energy_balance, ← QuadraticDrag.power, QuadraticDrag.power_eq_zero_iff c hc,
    angularRate_eq_zero_iff]

/-- The quadratic-drag obstruction: positive quadratic drag forbids energy return along a moving segment
of any actual ideal constrained pendulum motion. -/
theorem configuration_constant_on_Icc_of_energy_eq (g c : ℝ) (hc : 0 < c)
    {I : TimeInterval} (γ : AdmissibleHistory domain I)
    (hγ : (mechanicalModel g c).IsIdealMotion γ) (s t : I.Point) (hst : s.val < t.val)
    (hreturn : energy g c (γ.stateHistory s) = energy g c (γ.stateHistory t)) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ.history u = γ.history s :=
  (model g c).law.configuration_constant_on_Icc_of_energy_eq (energy g c) (powerLoss c)
    (energy_contMDiff g c) (powerLoss_contMDiff c).continuous
    (fun z => by simpa only [powerLoss, neg_mul] using energy_balance g c z)
    (powerLoss_nonneg c hc.le) (fun z => (powerLoss_eq_zero_iff c hc z).mp)
    γ (((mechanicalModel g c).ideal_iff_intrinsic γ).2.mp hγ) s t hst hreturn

/-- Returning to a position–velocity state under positive drag forces rest throughout
the intervening segment; the extended states have different time coordinates. -/
theorem configuration_constant_on_Icc_of_state_return (g c : ℝ) (hc : 0 < c)
    {I : TimeInterval} (γ : AdmissibleHistory domain I)
    (hγ : (mechanicalModel g c).IsIdealMotion γ) (s t : I.Point) (hst : s.val < t.val)
    (hreturn : (γ.history.stateHistory s).2 = (γ.history.stateHistory t).2) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ.history u = γ.history s :=
  configuration_constant_on_Icc_of_energy_eq g c hc γ hγ s t hst
    (energy_eq_of_kinematicState_eq g c _ _ hreturn)

/-- The quadratic-drag obstruction: a positive-period position–velocity history of this constrained
pendulum is constant when the quadratic drag coefficient is positive. -/
theorem configuration_constant_of_periodic_state (g c : ℝ) (hc : 0 < c)
    (γ : AdmissibleHistory domain TimeInterval.all)
    (hγ : (mechanicalModel g c).IsIdealMotion γ) (T : ℝ) (hT : 0 < T)
    (hperiodic : ∀ r : ℝ,
      (γ.history.stateHistory ⟨r + T, Set.mem_univ _⟩).2 =
        (γ.history.stateHistory ⟨r, Set.mem_univ _⟩).2) :
    ∀ s t, γ.history s = γ.history t :=
  (model g c).law.configuration_constant_of_periodic_state (energy g c) (powerLoss c)
    (energy_contMDiff g c) (powerLoss_contMDiff c).continuous
    (fun z => by simpa only [powerLoss, neg_mul] using energy_balance g c z)
    (powerLoss_nonneg c hc.le) (fun z => (powerLoss_eq_zero_iff c hc z).mp)
    (energy_eq_of_kinematicState_eq g c) γ
    (((mechanicalModel g c).ideal_iff_intrinsic γ).2.mp hγ) T hT hperiodic

end AOCM.QuadraticDragPendulum
