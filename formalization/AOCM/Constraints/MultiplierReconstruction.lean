/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Constraints.IdealMultipliers
public import AOCM.Constraints.MultiplierFields
public import AOCM.Kinematics.FullDomain

/-!
# Reconstruction of ideal reactions from the inverse Gram matrix

Twice differentiating the actual constraints along the original C² histories
identifies the unique reaction with the supplied inverse-Gram formula.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n) {k : ℕ} (f : ConstraintEquations C.constraint k)

omit [Fact (1 ≤ n)] in
/-- The embedded constraint history satisfies the twice-differentiated constraint for every original C² history. -/
theorem constraint_acceleration {I : TimeInterval} (γ : AdmissibleHistory C.domain I)
    (t : I.Point) (a : Fin k) :
    C.ambientMetric.hessian (f.component a) (C.constraint.toFun (γ.history t))
      (C.constraint.differential (γ.history t) (γ.history.velocity t))
      (C.constraint.differential (γ.history t) (γ.history.velocity t)) +
      f.differential a (C.constraint.toFun (γ.history t))
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) = 0 := by
  let δ : AdmissibleHistory (Examples.fullDomain C.ambient) I :=
    ⟨C.constraint.mapHistory γ.history, fun _ => Set.mem_univ _⟩
  have hc (s : I.Point) : f.component a (δ.history s) = 0 := by
    change f.function (C.constraint.toFun (γ.history s)) a = 0
    rw [f.function_zero]
    rfl
  have h := C.ambientMetric.hessian_acceleration_of_constant (f.component a) δ 0 hc t
  change C.ambientMetric.hessian (f.component a) (C.constraint.toFun (γ.history t))
      ((C.constraint.mapHistory γ.history).velocity t) ((C.constraint.mapHistory γ.history).velocity t) +
      f.differential a (C.constraint.toFun (γ.history t))
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) = 0 at h
  simpa only [C.constraint.mapHistory_velocity] using h

omit [Fact (1 ≤ n)] in
/-- The constructed reaction covector annihilates the actual embedded tangent space. -/
theorem reactionState_ideal (z : C.domain.Point) :
    C.constraint.IsIdealReaction (C.domain.configuration z) (C.reactionState f z) := by
  apply ContinuousLinearMap.ext
  intro u
  have hz := f.tangent_le_kernel (C.domain.configuration z) ⟨u, rfl⟩
  have hd (a : Fin k) : f.differential a (C.constraint.toFun (C.domain.configuration z))
      (C.constraint.differential (C.domain.configuration z) u) = 0 := by
    rw [f.differential_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v a) hz
  change (∑ a, C.multipliers f z a • f.differential a (C.constraint.toFun (C.domain.configuration z)))
    (C.constraint.differential (C.domain.configuration z) u) = 0
  simp only [sum_apply, smul_apply, smul_eq_mul, hd, mul_zero, Finset.sum_const_zero]

/-- Differentiating the constraints identifies the ideal reaction with the original inverse-Gram formula. -/
theorem reactionValue_eq_state_of_ideal {I : TimeInterval} (γ : AdmissibleHistory C.domain I)
    (hγ : C.IsIdealMotion γ) (t : I.Point) : C.reactionValue γ t = C.reactionStateAlong f γ t := by
  obtain ⟨c, hc, _⟩ := (f.ideal_iff_multipliers (γ.history t) (C.reactionValue γ t)).mp
    ((C.ideal_iff_intrinsic γ).1.mp hγ t)
  let x := C.constraint.toFun (γ.history t)
  let acc := C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t
  have he : C.ambientMetric.flat x acc = (show C.ambient.Covector x from C.appliedAlong γ t) + ∑ b, c b • f.differential b x := by
    change C.ambientMetric.flat x acc - (show C.ambient.Covector x from C.appliedAlong γ t) = ∑ b, c b • f.differential b x at hc
    rw [← hc]
    abel
  have hacc : acc = C.ambientMetric.sharp x (C.appliedAlong γ t) +
      ∑ b, c b • C.ambientMetric.sharp x (f.differential b x) := by
    have h := congrArg (C.ambientMetric.sharp x) he
    simpa only [C.ambientMetric.sharp_flat, map_add, map_sum, map_smul] using h
  let G := f.gram C.ambientMetric (γ.history t)
  let R := C.multiplierRHS f (γ.stateHistory t)
  have hG : G *ᵥ c = -R := by
    funext a
    have ha := C.constraint_acceleration f γ t a
    change C.ambientMetric.hessian (f.component a) x
        (C.constraint.differential (γ.history t) (γ.history.velocity t))
        (C.constraint.differential (γ.history t) (γ.history.velocity t)) +
      f.differential a x acc = 0 at ha
    rw [hacc] at ha
    simp only [map_add, map_sum, map_smul, smul_eq_mul] at ha
    have hs : (∑ b, c b * f.differential a x (C.ambientMetric.sharp x (f.differential b x))) =
        (G *ᵥ c) a := by
      change _ = ∑ b, f.differential a x (C.ambientMetric.sharp x (f.differential b x)) * c b
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hs] at ha
    change (G *ᵥ c) a = -(C.ambientMetric.hessian (f.component a) x
        (C.constraint.differential (γ.history t) (γ.history.velocity t))
        (C.constraint.differential (γ.history t) (γ.history.velocity t)) +
      f.differential a x (C.ambientMetric.sharp x (C.appliedAlong γ t)))
    linarith
  have hiG : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (f.gram_positive C.ambientMetric (γ.history t)).isUnit
  have hcoeff : c = C.multipliers f (γ.stateHistory t) := by
    have h := congrArg (fun v => G⁻¹ *ᵥ v) hG
    rw [Matrix.mulVec_mulVec, G.nonsing_inv_mul hiG, Matrix.one_mulVec, Matrix.mulVec_neg] at h
    exact h
  change C.reactionValue γ t = ∑ b, C.multipliers f (γ.stateHistory t) b • f.differential b x
  rw [← hcoeff]
  exact hc

/-- The explicit Gram-inverse formula reconstructs the unique reaction. -/
theorem multiplier_reconstruction {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    (C.IsIdealMotion γ ↔ ∀ t,
      C.ambientMetric.flat ((C.constraint.mapHistory γ.history) t)
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) =
          C.appliedAlong γ t + C.reactionStateAlong f γ t) ∧
    (C.IsIdealMotion γ → ∀ t, C.reactionValue γ t = C.reactionStateAlong f γ t) := by
  have hf := C.reactionValue_eq_state_of_ideal f γ
  refine ⟨⟨?_, ?_⟩, hf⟩
  · intro hγ t
    have h := hf hγ t
    unfold reactionValue at h
    rw [← h]
    abel
  · intro hγ
    apply (C.ideal_iff_intrinsic γ).1.mpr
    intro t
    have hr : C.reactionValue γ t = C.reactionStateAlong f γ t := by
      unfold reactionValue
      rw [hγ t]
      abel
    rw [hr]
    exact C.reactionState_ideal f (γ.stateHistory t)

end AOCM.HolonomicNewtonianModel
