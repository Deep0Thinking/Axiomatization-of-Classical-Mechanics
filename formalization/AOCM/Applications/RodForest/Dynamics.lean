/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Model
public import AOCM.Constraints.MultiplierReconstruction

/-!
# Initial data and reactions of the constructed rod forest

Constraint preservation, unique maximal motion and reaction reconstruction
follow from the supplied geometry and forces. No motion or reaction is added
to the input specification.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

local instance : ChartedSpace (E r e) (Ambient r e).Carrier :=
  inferInstanceAs (ChartedSpace (Ambient r e).ModelSpace (Ambient r e).Carrier)

local instance : ChartedSpace (Ambient r e).ModelSpace (E r e) :=
  inferInstanceAs (ChartedSpace (E r e) (E r e))

/-- Every admitted configuration satisfies the supplied rail and rod equations. -/
theorem position_constraints (z : P.domain.Point) : P.geometry.equations (P.position z) = 0 := by
  have h := P.constraints.function_zero (P.domain.configuration z)
  rw [Geometry.constraintEquations_function] at h
  exact h

/-- The actual embedded velocity satisfies the differentiated combined constraints. -/
theorem velocity_constraints (z : P.domain.Point) :
    mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.geometry.equations
      (P.position z) (P.velocity z) = 0 := by
  have h := P.constraints.tangent_le_kernel (P.domain.configuration z)
    ⟨P.domain.velocity z, rfl⟩
  change mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.constraints.function
    (P.position z) (P.velocity z) = 0 at h
  rw [Geometry.constraintEquations_function] at h
  exact h

/-- Compatible admitted ambient initial data lift to an actual constrained state. -/
theorem exists_initialState (t : ℝ) (x u : E r e)
    (hc : P.geometry.equations x = 0) (hx : (t, x) ∈ P.ambientBaseDomain.openSet)
    (hu : mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.geometry.equations x u = 0) :
    ∃ z : P.domain.Point, P.domain.time z = t ∧ P.position z = x ∧ P.velocity z = u := by
  have hc' : P.constraints.function x = 0 := by
    rw [Geometry.constraintEquations_function]
    exact hc
  have hu' : mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.constraints.function x u = 0 := by
    rw [Geometry.constraintEquations_function]
    exact hu
  obtain ⟨z, hz⟩ := P.constraints.exists_admittedState P.ambientBaseDomain
    P.admitted_nonempty t x u hc' hx hu'
  exact ⟨z, congrArg Prod.fst hz,
    congrArg (fun s : (Ambient r e).EvolutionSpace => s.2.proj) hz,
    congrArg (fun s : (Ambient r e).EvolutionSpace => (show E r e from s.2.snd)) hz⟩

/-- Time, ambient position and ambient velocity identify the admitted state uniquely. -/
theorem state_ext (z w : P.domain.Point) (ht : P.domain.time z = P.domain.time w)
    (hx : P.position z = P.position w) (hv : P.velocity z = P.velocity w) : z = w := by
  apply Subtype.ext
  rcases z with ⟨⟨t, ⟨q, v⟩⟩, hz⟩
  rcases w with ⟨⟨s, ⟨p, u⟩⟩, hw⟩
  change t = s at ht
  change P.constraint.toFun q = P.constraint.toFun p at hx
  have hq := P.constraint.embedding.isEmbedding.injective hx
  subst s
  subst p
  change P.constraint.differential q v = P.constraint.differential q u at hv
  have hu := P.constraint.differential_injective q hv
  subst u
  rfl

/-- Constraint-compatible ambient initial data determine exactly one admitted state. -/
theorem existsUnique_initialState (t : ℝ) (x u : E r e)
    (hc : P.geometry.equations x = 0) (hx : (t, x) ∈ P.ambientBaseDomain.openSet)
    (hu : mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.geometry.equations x u = 0) :
    ∃! z : P.domain.Point, P.domain.time z = t ∧ P.position z = x ∧ P.velocity z = u := by
  obtain ⟨z, hz⟩ := P.exists_initialState t x u hc hx hu
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact P.state_ext w z (hw.1.trans hz.1.symm)
    (hw.2.1.trans hz.2.1.symm) (hw.2.2.trans hz.2.2.symm)

/-- Every admitted state belongs to exactly one maximal ideal constrained history. -/
theorem unique_maximal_ideal_motion (z₀ : P.domain.Point) :
    ∃! p : (I : TimeInterval) × AdmissibleHistory P.domain I,
      P.mechanicalModel.IsIdealMotion p.2 ∧ (∃ t, p.2.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : AdmissibleHistory P.domain J),
        P.mechanicalModel.IsIdealMotion δ → (∃ t, δ.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ p.1.openSet,
            ∀ t : J.Point, p.2.history (Set.inclusion h t) = δ.history t :=
  P.mechanicalModel.unique_maximal_ideal_motion z₀

/-- The rail and rod reaction coefficients are constructed by the inverse Gram formula. -/
def multipliers (z : P.domain.Point) : Fin (r * 2 + e) → ℝ :=
  P.mechanicalModel.multipliers P.constraints z

/-- Combined regularity and positive masses make the constraint Gram matrix positive definite. -/
theorem gram_positive (z : P.domain.Point) :
    (P.constraints.gram P.ambientMetric (P.domain.configuration z)).PosDef :=
  P.constraints.gram_positive P.ambientMetric (P.domain.configuration z)

/-- The reaction coefficients are fixed by applied force and constraint curvature. -/
theorem multipliers_formula (z : P.domain.Point) :
    P.multipliers z = -((P.constraints.gram P.ambientMetric (P.domain.configuration z))⁻¹.mulVec
      (P.mechanicalModel.multiplierRHS P.constraints z)) := rfl

/-- The resulting ambient reaction covector. -/
def reaction (z : P.domain.Point) : (Ambient r e).Covector (P.position z) :=
  P.mechanicalModel.reactionState P.constraints z

/-- The reaction is a determined linear combination of the actual constraint covectors. -/
theorem reaction_formula (z : P.domain.Point) :
    P.reaction z = ∑ a, P.multipliers z a • P.constraints.differential a (P.position z) := by
  simp only [reaction, HolonomicNewtonianModel.reactionState, multipliers, position]
  rfl

/-- Abstract constraint covectors are the derivatives of the supplied rail and rod formulas. -/
theorem constraint_differential (x : E r e) (a : Geometry.EquationIndex r e) :
    P.constraints.differential (Geometry.indexEquiv a) x =
      P.geometry.scalarDerivative x a := by
  ext w
  rw [P.constraints.differential_apply]
  change (show CSpace r e from mfderiv 𝓘(ℝ, E r e) 𝓘(ℝ, CSpace r e)
    P.constraints.function x w) (Geometry.indexEquiv a) = _
  rw [Geometry.constraintEquations_function]
  exact P.geometry.equations_derivative x w a

/-- The signed coefficient of the equation for one rod. -/
def rodCoefficient (z : P.domain.Point) (j : Fin e) : ℝ :=
  P.multipliers z (Geometry.indexEquiv (.inr j))

/-- Force exerted by the rod on its child endpoint. -/
def rodForce (z : P.domain.Point) (j : Fin e) : V :=
  P.rodCoefficient z j • P.geometry.link j (P.position z)

/-- Positive tension pulls the child toward its parent; negative tension is compression. -/
def tension (z : P.domain.Point) (j : Fin e) : ℝ :=
  -P.rodCoefficient z j * P.geometry.length j

/-- The rod-force convention agrees with the normalized parent–child direction. -/
theorem rodForce_eq_tension (z : P.domain.Point) (j : Fin e) :
    P.rodForce z j = -P.tension z j •
      ((P.geometry.length j)⁻¹ • P.geometry.link j (P.position z)) := by
  unfold rodForce tension
  rw [smul_smul]
  congr 1
  field_simp [ne_of_gt (P.geometry.length_pos j)]

/-- The normalized rod direction is a unit vector at every admitted state. -/
theorem rod_direction_unit (z : P.domain.Point) (j : Fin e) :
    ‖(P.geometry.length j)⁻¹ • P.geometry.link j (P.position z)‖ = 1 := by
  have hl := ((P.geometry.equations_eq_zero_iff (P.position z)).mp
    (P.position_constraints z)).2 j
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (P.geometry.length_pos j)), hl]
  exact inv_mul_cancel₀ (ne_of_gt (P.geometry.length_pos j))

/-- A rod reaction performs work against the relative displacement of its endpoints. -/
theorem rod_reaction_work (z : P.domain.Point) (j : Fin e) (w : E r e) :
    (P.multipliers z (Geometry.indexEquiv (.inr j)) •
      P.constraints.differential (Geometry.indexEquiv (.inr j)) (P.position z)) w =
      inner ℝ (P.rodForce z j) (P.geometry.link j w) := by
  rw [P.constraint_differential]
  simp only [Geometry.scalarDerivative, rodForce, rodCoefficient,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_smul_left]
  rfl

/-- Each rail coefficient is its transverse support-force component. -/
theorem rail_reaction_work (z : P.domain.Point) (i : Fin r) (a : Fin 2) (w : E r e) :
    (P.multipliers z (Geometry.indexEquiv (.inl (i, a))) •
      P.constraints.differential (Geometry.indexEquiv (.inl (i, a))) (P.position z)) w =
      P.multipliers z (Geometry.indexEquiv (.inl (i, a))) *
        Particles.coordinate (Fin.castAdd e i) (Geometry.transverse a) w := by
  rw [P.constraint_differential]
  rfl

/-- Ideal constraint reactions perform zero work on the actual embedded velocity. -/
theorem reaction_power_zero (z : P.domain.Point) : P.reaction z (P.velocity z) = 0 := by
  have h := P.mechanicalModel.reactionState_ideal P.constraints z
  exact congrArg (fun α : P.configuration.Covector (P.domain.configuration z) =>
    α (P.domain.velocity z)) h

/-- The reconstructed ambient Newton equation characterizes exactly the ideal motions. -/
theorem motion_iff_reconstructed_newton {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ ∀ t,
      P.ambientMetric.flat ((P.constraint.mapHistory γ.history) t)
        (P.ambientMetric.leviCivita.acceleration (P.constraint.mapHistory γ.history) t) =
          (show (Ambient r e).Covector ((P.constraint.mapHistory γ.history) t) from
            P.mechanicalModel.appliedAlong γ t) +
          (show (Ambient r e).Covector ((P.constraint.mapHistory γ.history) t) from
            P.reaction (γ.stateHistory t)) :=
  (P.mechanicalModel.multiplier_reconstruction P.constraints γ).1

end AOCM.RodForest.MechanicalData
