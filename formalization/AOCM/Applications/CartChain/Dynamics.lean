/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Energy
public import AOCM.Constraints.MultiplierReconstruction

/-!
# Motions, compatible initial data and reactions of the cart–pendulum model

All general results are instantiated with the concrete model. The seven
multiplier coefficients are determined by the inverse Gram matrix. Their work
formula distinguishes the four rail support components and the three axial rod
forces, including the sign convention for tension.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.CartChainBenchmark.Parameters

local instance : ChartedSpace E Ambient.Carrier :=
  inferInstanceAs (ChartedSpace Ambient.ModelSpace Ambient.Carrier)

local instance : ChartedSpace Ambient.ModelSpace E :=
  inferInstanceAs (ChartedSpace E E)

variable (P : Parameters)

/-- The constructed state always satisfies all seven position constraints. -/
theorem position_constraints (z : P.domain.Point) :
    equations P.railSeparation P.length (P.position z) = 0 := by
  have h := P.constraints.function_zero (P.domain.configuration z)
  rw [constraintEquations_function] at h
  exact h

/-- The abstract constraint covectors are exactly the seven displayed derivatives. -/
theorem constraint_differential (x : E) (a : Fin 7) :
    P.constraints.differential a x = scalarDerivative x a := by
  ext w
  rw [P.constraints.differential_apply]
  change (show CSpace from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CSpace)
    P.constraints.function x w) a = _
  rw [constraintEquations_function]
  exact equations_derivative P.railSeparation P.length x w a

/-- The embedded velocity satisfies the seven differentiated constraints. -/
theorem velocity_constraints (z : P.domain.Point) (a : Fin 7) :
    scalarDerivative (P.position z) a (P.velocity z) = 0 := by
  have h := P.constraints.tangent_le_kernel (P.domain.configuration z)
    ⟨P.domain.velocity z, rfl⟩
  rw [← P.constraint_differential]
  erw [P.constraints.differential_apply]
  exact congrArg (fun y : CSpace => y a) h

/-- Ambient position and velocity data satisfying the actual constraints give an admitted state. -/
theorem exists_initialState (t : ℝ) (x u : E)
    (hc : equations P.railSeparation P.length x = 0) (hx : CollisionFree x)
    (hu : ∀ a, scalarDerivative x a u = 0) :
    ∃ z : P.domain.Point, P.domain.time z = t ∧ P.position z = x ∧ P.velocity z = u := by
  have hc' : P.constraints.function x = 0 := by
    rw [constraintEquations_function]
    exact hc
  have hu' : mfderiv Ambient.model 𝓘(ℝ, CSpace) P.constraints.function x u = 0 := by
    change (show CSpace from mfderiv Ambient.model 𝓘(ℝ, CSpace)
      P.constraints.function x u) = 0
    ext a
    rw [constraintEquations_function]
    exact (equations_derivative P.railSeparation P.length x u a).trans (hu a)
  obtain ⟨z, hz⟩ := P.constraints.exists_admittedState P.ambientBaseDomain
    P.baseDomain.nonempty t x u hc' hx hu'
  exact ⟨z, congrArg Prod.fst hz,
    congrArg (fun s : Ambient.EvolutionSpace => s.2.proj) hz,
    congrArg (fun s : Ambient.EvolutionSpace => (show E from s.2.snd)) hz⟩

/-- Construct an admitted state directly from compatible ambient initial data. -/
def initialStateFromAmbient (t : ℝ) (x u : E)
    (hc : equations P.railSeparation P.length x = 0) (hx : CollisionFree x)
    (hu : ∀ a, scalarDerivative x a u = 0) : P.domain.Point :=
  (P.exists_initialState t x u hc hx hu).choose

theorem initialStateFromAmbient_spec (t : ℝ) (x u : E)
    (hc : equations P.railSeparation P.length x = 0) (hx : CollisionFree x)
    (hu : ∀ a, scalarDerivative x a u = 0) :
    let z := P.initialStateFromAmbient t x u hc hx hu
    P.domain.time z = t ∧ P.position z = x ∧ P.velocity z = u :=
  (P.exists_initialState t x u hc hx hu).choose_spec

/-- This particular physical model has a unique maximal ideal motion through every admitted state. -/
theorem unique_maximal_ideal_motion (z₀ : P.domain.Point) :
    ∃! p : (I : TimeInterval) × AdmissibleHistory P.domain I,
      P.mechanicalModel.IsIdealMotion p.2 ∧ (∃ t, p.2.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : AdmissibleHistory P.domain J),
        P.mechanicalModel.IsIdealMotion δ → (∃ t, δ.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ p.1.openSet,
            ∀ t : J.Point, p.2.history (Set.inclusion h t) = δ.history t :=
  P.mechanicalModel.unique_maximal_ideal_motion z₀

/-- The four rail coefficients followed by the three axial rod coefficients. -/
def multipliers (z : P.domain.Point) : Fin 7 → ℝ :=
  P.mechanicalModel.multipliers P.constraints z

/-- The inverse Gram formula is well defined at every admitted configuration. -/
theorem gram_positive (z : P.domain.Point) :
    (P.constraints.gram P.ambientMetric (P.domain.configuration z)).PosDef :=
  P.constraints.gram_positive P.ambientMetric (P.domain.configuration z)

/-- All seven reaction coefficients are fixed by the applied force and constraint curvature. -/
theorem multipliers_formula (z : P.domain.Point) :
    P.multipliers z = -((P.constraints.gram P.ambientMetric (P.domain.configuration z))⁻¹.mulVec
      (P.mechanicalModel.multiplierRHS P.constraints z)) := rfl

/-- The actual ambient reaction covector, reconstructed from the seven coefficients. -/
def reaction (z : P.domain.Point) : Ambient.Covector (P.position z) :=
  P.mechanicalModel.reactionState P.constraints z

/-- The reaction is the linear combination of the actual seven rail/rod differentials. -/
theorem reaction_formula (z : P.domain.Point) :
    P.reaction z = ∑ a, P.multipliers z a • scalarDerivative (P.position z) a := by
  change (∑ a, P.multipliers z a • P.constraints.differential a (P.position z)) = _
  simp only [P.constraint_differential]

/-- The first four coefficients are the positive y/z support-force components on carts zero and one. -/
theorem rail_reaction_work (z : P.domain.Point) (a : Fin 4) (w : E) :
    (P.multipliers z (a.castLE (by decide)) •
      scalarDerivative (P.position z) (a.castLE (by decide))) w =
      P.multipliers z (a.castLE (by decide)) *
        coord (![0, 0, 1, 1] a) (![1, 2, 1, 2] a) w := by
  fin_cases a <;> rfl

/-- Ideal reactions annihilate the embedded physical velocity. -/
theorem reaction_power_zero (z : P.domain.Point) : P.reaction z (P.velocity z) = 0 := by
  have h := P.mechanicalModel.reactionState_ideal P.constraints z
  exact congrArg (fun α : P.configuration.Covector (P.domain.configuration z) =>
    α (P.domain.velocity z)) h

/-- The equations with the reconstructed reactions characterize exactly the ideal motions. -/
theorem motion_iff_reconstructed_newton {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ ∀ t,
      P.ambientMetric.flat ((P.constraint.mapHistory γ.history) t)
        (P.ambientMetric.leviCivita.acceleration (P.constraint.mapHistory γ.history) t) =
          (show Ambient.Covector ((P.constraint.mapHistory γ.history) t) from
            P.mechanicalModel.appliedAlong γ t) +
          (show Ambient.Covector ((P.constraint.mapHistory γ.history) t) from
            P.reaction (γ.stateHistory t)) :=
  (P.mechanicalModel.multiplier_reconstruction P.constraints γ).1

/-- A rod coefficient uses its displayed equation index, in chain order. -/
def rodCoefficient (z : P.domain.Point) (j : Fin 3) : ℝ :=
  P.multipliers z (![4, 5, 6] j)

/-- The rod force on its lower endpoint; the upper endpoint receives its negative. -/
def rodForce (z : P.domain.Point) (j : Fin 3) : V :=
  P.rodCoefficient z j • link j (P.position z)

/-- Positive signed tension pulls the lower endpoint toward its parent. -/
def tension (z : P.domain.Point) (j : Fin 3) : ℝ :=
  -P.rodCoefficient z j * P.length j

/-- The physical rod vector has its stipulated strictly positive length. -/
theorem link_length (z : P.domain.Point) (j : Fin 3) :
    ‖link j (P.position z)‖ = P.length j := by
  have h := congrArg (fun y : CSpace => y (![4, 5, 6] j)) (P.position_constraints z)
  rw [equations_component] at h
  have hs : scalar P.railSeparation P.length (![4, 5, 6] j) (P.position z) =
      (‖link j (P.position z)‖ ^ 2 - P.length j ^ 2) / 2 := by
    fin_cases j <;> rfl
  rw [hs] at h
  change (‖link j (P.position z)‖ ^ 2 - P.length j ^ 2) / 2 = 0 at h
  have hn := norm_nonneg (link j (P.position z))
  have hl := P.length_pos j
  nlinarith

/-- Dividing by the stipulated length really produces a unit vector. -/
theorem rod_direction_unit (z : P.domain.Point) (j : Fin 3) :
    ‖(P.length j)⁻¹ • link j (P.position z)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (P.length_pos j)), P.link_length]
  exact inv_mul_cancel₀ (ne_of_gt (P.length_pos j))

/-- The algebraic tension convention gives the expected opposite-to-link force direction. -/
theorem rodForce_eq_tension (z : P.domain.Point) (j : Fin 3) :
    P.rodForce z j = -P.tension z j • ((P.length j)⁻¹ • link j (P.position z)) := by
  unfold rodForce tension
  rw [smul_smul]
  congr 1
  field_simp [ne_of_gt (P.length_pos j)]

/-- Rod virtual work pairs its force with the relative displacement of its two endpoints. -/
theorem rod_reaction_work (z : P.domain.Point) (j : Fin 3) (w : E) :
    (P.multipliers z (![4, 5, 6] j) • scalarDerivative (P.position z) (![4, 5, 6] j)) w =
      inner ℝ (P.rodForce z j) (link j w) := by
  fin_cases j <;>
    simp [rodForce, rodCoefficient, scalarDerivative, real_inner_smul_left]

/-- The energy balance also holds as an actual time derivative along each ideal motion. -/
theorem energy_balance_on_motion {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (t : I.Point) :
    TimeInterval.scalarDeriv (P.energy ∘ γ.stateHistory) t =
      P.drive t.val * coord 0 0 (P.velocity (γ.stateHistory t)) -
        ∑ i, P.drag i * ‖pos i (P.velocity (γ.stateHistory t))‖ ^ 2 := by
  rw [P.model.law.observableRate_on_motion P.energy
    (P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric)
    γ ((P.mechanicalModel.ideal_iff_intrinsic γ).2.mp hγ), P.energy_balance]
  rfl

/-- In the conservative specialization, every ideal motion has constant mechanical energy. -/
theorem energy_constant_on_motion (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (s t : I.Point) :
    P.energy (γ.stateHistory s) = P.energy (γ.stateHistory t) :=
  (P.model.law.firstIntegral_iff_constant_on_motions P.energy
    (P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric)).mp
      (P.energy_conserved hA hη) I γ ((P.mechanicalModel.ideal_iff_intrinsic γ).2.mp hγ) s t

end AOCM.CartChainBenchmark.Parameters
