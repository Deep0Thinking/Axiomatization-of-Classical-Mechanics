/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Dynamics
public import AOCM.Particles.CartesianMetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Cartesian reaction formulas for rod forests

The Jacobian, its Euclidean adjoint, and the diagonal inverse mass operator
identify the intrinsic multiplier construction with the Cartesian formulas.
Rail and rod constraint curvature is calculated from the supplied equations.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Matrix
-- Ambient tangent and cotangent fibers use the native Cartesian space and its continuous dual.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.MechanicalData
variable {r e : ℕ} (P : MechanicalData r e)

local instance : ChartedSpace (E r e) (Ambient r e).Carrier :=
  inferInstanceAs (ChartedSpace (Ambient r e).ModelSpace (Ambient r e).Carrier)

local instance : ChartedSpace (Ambient r e).ModelSpace (E r e) :=
  inferInstanceAs (ChartedSpace (E r e) (E r e))

/-- The actual Cartesian derivative of the rail–rod constraint map. -/
def jacobian (x : E r e) : E r e →L[ℝ] CSpace r e :=
  mfderiv (Ambient r e).model 𝓘(ℝ, CSpace r e) P.geometry.equations x

/-- The Jacobian is the ordinary Fréchet derivative in the ambient Cartesian coordinates. -/
theorem jacobian_eq_fderiv (x : E r e) :
    P.jacobian x = fderiv ℝ P.geometry.equations x := by
  rw [jacobian, mfderiv_eq_fderiv]
  rfl

/-- Euclidean vector representing the applied force covector. -/
def appliedVector (z : P.domain.Point) : E r e :=
  (InnerProductSpace.toDual ℝ (E r e)).symm (P.mechanicalModel.applied z)

/-- The applied vector represents the whole prescribed force on arbitrary virtual displacements. -/
theorem appliedVector_pairing (z : P.domain.Point) (w : E r e) :
    inner ℝ (P.appliedVector z) w = P.mechanicalModel.applied z w :=
  InnerProductSpace.toDual_symm_apply

/-- Cartesian constraint curvature: zero for rails and squared relative speed for rods. -/
def curvature (u : E r e) (a : Fin (r * 2 + e)) : ℝ :=
  match Geometry.indexEquiv.symm a with
  | .inl _ => 0
  | .inr j => ‖P.geometry.link j u‖ ^ 2

/-- The abstract constraint component is exactly the supplied rail or rod polynomial. -/
theorem constraint_component (a : Geometry.EquationIndex r e) :
    P.constraints.component (Geometry.indexEquiv a) = P.geometry.scalar a := by
  apply DFunLike.ext
  intro x
  change P.constraints.function x (Geometry.indexEquiv a) = _
  rw [Geometry.constraintEquations_function]
  exact P.geometry.equations_component x a

/-- The metric Hessian of each supplied constraint gives its explicit Cartesian curvature. -/
theorem constraint_curvature (x u : E r e) (a : Fin (r * 2 + e)) :
    P.ambientMetric.hessian (P.constraints.component a) x u u = P.curvature u a := by
  obtain ⟨b, rfl⟩ := Geometry.indexEquiv.surjective a
  rw [P.constraint_component]
  cases b with
  | inl b =>
    change (Particles.massMetric (r + e) 3 P.mass P.mass_pos).hessian
      (Particles.rail _ _ _) x u u = _
    rw [Particles.massMetric_rail_hessian]
    simp [curvature]
  | inr j =>
    change (Particles.massMetric (r + e) 3 P.mass P.mass_pos).hessian
      (Particles.rod _ _) x u u = _
    rw [Particles.massMetric_rod_hessian, real_inner_self_eq_norm_sq]
    simp [curvature]

/-- The Jacobian rows are exactly the constraint covectors. -/
theorem jacobian_component (x w : E r e) (a : Fin (r * 2 + e)) :
    P.jacobian x w a = P.constraints.differential a x w := by
  rw [P.constraints.differential_apply, Geometry.constraintEquations_function]
  rfl

/-- Twice differentiating each constraint gives the same rail–rod curvature entries. -/
theorem jacobian_second_derivative (x u : E r e) (a : Fin (r * 2 + e)) :
    fderiv ℝ (fun y : E r e => P.jacobian y u a) x u = P.curvature u a := by
  have h := P.constraint_curvature x u a
  dsimp only [ambientMetric] at h
  rw [Particles.massMetric_hessian] at h
  have he : (fun y : E r e =>
      mfderiv (Ambient r e).model 𝓘(ℝ, ℝ) (P.constraints.component a) y u) =
      (fun y : E r e => P.jacobian y u a) := by
    funext y
    exact (P.jacobian_component y u a).symm
  rw [he] at h
  exact h

/-- The transpose Jacobian represents the corresponding linear combination of constraint covectors. -/
theorem transposeJacobian_pairing (x w : E r e) (c : Fin (r * 2 + e) → ℝ) :
    inner ℝ ((P.jacobian x).adjoint (WithLp.toLp 2 c)) w =
      (∑ a, c a • P.constraints.differential a x) w := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [P.jacobian_component]
  exact mul_comm _ _

/-- Raising the applied covector is multiplication by the diagonal inverse mass operator. -/
theorem applied_acceleration (z : P.domain.Point) :
    P.ambientMetric.sharp (P.position z) (P.mechanicalModel.applied z) =
      Particles.inverseMass P.mass (P.appliedVector z) := by
  have he : P.mechanicalModel.applied z = innerSL ℝ (P.appliedVector z) := by
    ext w
    exact (P.appliedVector_pairing z w).symm
  rw [he]
  exact Particles.massMetric_sharp_inner P.mass P.mass_pos _ _

/-- Each entry of the constraint Gram matrix is an entry of `J M⁻¹ Jᵀ`. -/
theorem gram_cartesian (z : P.domain.Point) (a b : Fin (r * 2 + e)) :
    P.constraints.gram P.ambientMetric (P.domain.configuration z) a b =
      P.jacobian (P.position z)
        (Particles.inverseMass P.mass
          ((P.jacobian (P.position z)).adjoint (EuclideanSpace.single b 1))) a := by
  have he : P.constraints.differential b (P.position z) =
      innerSL ℝ ((P.jacobian (P.position z)).adjoint (EuclideanSpace.single b 1)) := by
    ext w
    change _ = inner ℝ ((P.jacobian (P.position z)).adjoint (EuclideanSpace.single b 1)) w
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
    simpa using (P.jacobian_component (P.position z) w b).symm
  change P.constraints.differential a (P.position z)
    (P.ambientMetric.sharp (P.position z) (P.constraints.differential b (P.position z))) = _
  rw [he]
  dsimp only [ambientMetric]
  erw [Particles.massMetric_sharp_inner P.mass P.mass_pos]
  rw [P.jacobian_component]

/-- The multiplier right-hand side is the Jacobian applied to free acceleration plus curvature. -/
theorem multiplierRHS_cartesian (z : P.domain.Point) (a : Fin (r * 2 + e)) :
    P.mechanicalModel.multiplierRHS P.constraints z a =
      P.jacobian (P.position z) (Particles.inverseMass P.mass (P.appliedVector z)) a +
        P.curvature (P.velocity z) a := by
  change P.ambientMetric.hessian (P.constraints.component a) (P.position z)
    (P.velocity z) (P.velocity z) +
      P.constraints.differential a (P.position z)
        (P.ambientMetric.sharp (P.position z) (P.mechanicalModel.applied z)) = _
  rw [P.constraint_curvature, P.applied_acceleration, P.jacobian_component]
  exact add_comm _ _

/-- Explicit Cartesian inverse-Gram formula, with no acceleration or reaction supplied as input. -/
theorem multipliers_cartesian (z : P.domain.Point) :
    P.multipliers z = -((P.constraints.gram P.ambientMetric (P.domain.configuration z))⁻¹.mulVec
      (fun a => P.jacobian (P.position z)
        (Particles.inverseMass P.mass (P.appliedVector z)) a + P.curvature (P.velocity z) a)) := by
  rw [P.multipliers_formula]
  congr 2
  funext a
  exact P.multiplierRHS_cartesian z a

/-- The reconstructed reaction is exactly the transpose-Jacobian force. -/
theorem reaction_cartesian (z : P.domain.Point) (w : E r e) :
    P.reaction z w = inner ℝ ((P.jacobian (P.position z)).adjoint
      (WithLp.toLp 2 (P.multipliers z))) w := by
  rw [P.transposeJacobian_pairing, P.reaction_formula]

/-- Any reaction satisfying the Cartesian Newton equation along an ideal motion equals the reconstruction. -/
theorem reaction_unique_cartesian {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (hγ : P.mechanicalModel.IsIdealMotion γ)
    (ρ : I.Point → E r e →L[ℝ] ℝ)
    (hρ : ∀ t, Particles.forceCovector (fun i => P.mass i •
      Particles.component (r + e) 3 i
        (IntervalCoordinates.acceleration (P.constraint.mapHistory γ.history) t)) =
        (show E r e →L[ℝ] ℝ from P.mechanicalModel.applied (γ.stateHistory t)) + ρ t)
    (t : I.Point) : ρ t = P.reaction (γ.stateHistory t) := by
  have h := (P.motion_iff_reconstructed_newton γ).mp hγ t
  dsimp only [ambientMetric] at h
  rw [Particles.massMetric_acceleration, Particles.massMetric_flat] at h
  have he := (hρ t).symm.trans h
  exact add_left_cancel he

/-- The Cartesian Newton equation uses ordinary acceleration and the reconstructed transpose-Jacobian force. -/
theorem motion_iff_cartesian_newton {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔ ∀ t,
      IntervalCoordinates.acceleration (P.constraint.mapHistory γ.history) t =
        Particles.inverseMass P.mass
          (P.appliedVector (γ.stateHistory t) +
            (P.jacobian (P.position (γ.stateHistory t))).adjoint
              (WithLp.toLp 2 (P.multipliers (γ.stateHistory t)))) := by
  rw [P.motion_iff_reconstructed_newton]
  apply forall_congr'
  intro t
  let z := γ.stateHistory t
  change P.ambientMetric.flat (P.position z)
    (P.ambientMetric.leviCivita.acceleration (P.constraint.mapHistory γ.history) t) =
      (show (Ambient r e).Covector (P.position z) from P.mechanicalModel.applied z) +
        P.reaction z ↔ _
  dsimp only [ambientMetric]
  rw [Particles.massMetric_acceleration, MassMetric.flat_eq_iff]
  have he : (show E r e →L[ℝ] ℝ from P.mechanicalModel.applied z) +
      (show E r e →L[ℝ] ℝ from P.reaction z) =
      innerSL ℝ (P.appliedVector z + (P.jacobian (P.position z)).adjoint
        (WithLp.toLp 2 (P.multipliers z))) := by
    ext w
    change P.mechanicalModel.applied z w + P.reaction z w = inner ℝ _ w
    rw [inner_add_left, P.appliedVector_pairing, P.transposeJacobian_pairing,
      P.reaction_formula]
  rw [he, Particles.massMetric_sharp_inner]

end AOCM.RodForest.MechanicalData
