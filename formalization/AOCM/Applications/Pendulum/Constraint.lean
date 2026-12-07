/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.SphericalConstraint.Model
public import AOCM.Constraints.EmbeddingLift
public import AOCM.Models.CircleKinematics

/-!
# Potential extrema and angular coordinates of the constrained pendulum

The actual ambient potential is smooth with nonzero vertical derivative for
positive parameters. Circle geometry gives strict height extrema, while the
embedding lift supplies a smooth angular map into the constructed manifold.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.ConstrainedPendulum
open Cartesian
variable {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration 2)}

/-- The ambient Euclidean plane of the constrained pendulum. -/
abbrev Plane := Space 2

/-- The constant ambient gravitational potential differential. -/
def verticalCovector (m g : ℝ) : Plane →L[ℝ] ℝ :=
  (m*g) • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-- The smooth ambient potential, equal to mass times gravity times height. -/
def potential (m g : ℝ) : SmoothScalar (configuration 2) :=
  ⟨verticalCovector m g, (verticalCovector m g).contMDiff⟩

/-- The ambient potential has the prescribed vertical coordinate formula. -/
theorem potential_apply (m g : ℝ) (x : Plane) : potential m g x = m*g*x 1 := rfl

/-- The actual differential of the ambient potential is its constant vertical covector. -/
theorem potential_differential (m g : ℝ) (x : Plane) :
    mfderiv (configuration 2).model 𝓘(ℝ, ℝ) (potential m g) x = verticalCovector m g := by
  rw [mfderiv_eq_fderiv]
  exact (verticalCovector m g).fderiv

/-- The vertical derivative of the ambient potential is mass times gravity. -/
theorem potential_vertical_derivative (m g : ℝ) (x : Plane) :
    (show ℝ from mfderiv (configuration 2).model 𝓘(ℝ, ℝ) (potential m g) x
      (EuclideanSpace.single (1 : Fin 2) 1)) = m*g := by
  rw [potential_differential]
  change m*g*1 = m*g
  ring

/-- A point on the vertical axis is the corresponding Euclidean coordinate vector. -/
theorem vertical_position (y : ℝ) :
    (WithLp.toLp 2 ![0,y] : Plane) = EuclideanSpace.single 1 y := by
  ext a
  fin_cases a <;> simp

/-- The norm of a point on the vertical axis is its absolute height. -/
theorem vertical_position_norm (y : ℝ) : ‖(WithLp.toLp 2 ![0,y] : Plane)‖ = |y| := by
  rw [vertical_position]
  simp

/-- The sum of the two squared coordinates is the squared Euclidean norm. -/
theorem coordinates_sq (x : Plane) : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  ring

/-- On a positive-radius circle, every point other than the bottom or top has strictly intermediate height. -/
theorem strict_vertical_bounds (r : ℝ) (hr : 0 < r) (x : Plane) (hx : ‖x‖ = r) :
    (x ≠ WithLp.toLp 2 ![0,-r] → -r < x 1) ∧
      (x ≠ WithLp.toLp 2 ![0,r] → x 1 < r) := by
  have hs := coordinates_sq x
  rw [hx] at hs
  have hlo : -r ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
  have hhi : x 1 ≤ r := by nlinarith [sq_nonneg (x 0)]
  constructor
  · intro hne
    have h : x 1 ≠ -r := by
      intro hy
      apply hne
      have hz : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      ext a
      fin_cases a <;> simp [hy, hz]
    exact lt_of_le_of_ne hlo h.symm
  · intro hne
    have h : x 1 ≠ r := by
      intro hy
      apply hne
      have hz : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      ext a
      fin_cases a <;> simp [hy, hz]
    exact lt_of_le_of_ne hhi h

/-- The sine-cosine position vector has unit norm. -/
theorem angular_position_norm (θ : ℝ) : ‖CircleKinematics.position θ‖ = 1 := by
  have hs := coordinates_sq (CircleKinematics.position θ)
  rw [CircleKinematics.position_eq] at hs
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hp := Real.sin_sq_add_cos_sq θ
  have hn := norm_nonneg (CircleKinematics.position θ)
  rw [CircleKinematics.position_eq] at hn ⊢
  nlinarith

/-- The ambient sine-cosine circle lifts smoothly into the actual embedded configuration manifold. -/
theorem exists_angular_parameterization (r : ℝ) (hr : 0 < r)
    (him : Set.range i.toFun = {x : Plane | ‖x‖ = r}) :
    ∃ s : ContMDiffMap 𝓘(ℝ, ℝ) Q.model ℝ Q.Carrier ∞,
      ∀ θ, i.toFun (s θ) = WithLp.toLp 2 ![r*Real.sin θ, -r*Real.cos θ] := by
  let α : ContMDiffMap 𝓘(ℝ, ℝ) (configuration 2).model ℝ (configuration 2).Carrier ∞ :=
    ⟨fun θ => r • CircleKinematics.position θ, (CircleKinematics.position_contDiff.const_smul r).contMDiff⟩
  have hα (θ : ℝ) : α θ ∈ Set.range i.toFun := by
    rw [him]
    change ‖r • CircleKinematics.position θ‖ = r
    rw [norm_smul, angular_position_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨s, hs⟩ := i.exists_smooth_lift α hα
  refine ⟨s, fun θ => (hs θ).trans ?_⟩
  change r • CircleKinematics.position θ = _
  rw [CircleKinematics.position_eq]
  ext a
  fin_cases a <;> simp [mul_neg]

/-- The lifted potential has the exact cosine formula and the stated first and second derivatives. -/
theorem angular_potential (m g r : ℝ)
    (s : ContMDiffMap 𝓘(ℝ, ℝ) Q.model ℝ Q.Carrier ∞)
    (hs : ∀ θ, i.toFun (s θ) = WithLp.toLp 2 ![r*Real.sin θ, -r*Real.cos θ]) :
    (∀ θ, potential m g (i.toFun (s θ)) = -m*g*r*Real.cos θ) ∧
    (∀ θ, deriv (fun a => potential m g (i.toFun (s a))) θ = m*g*r*Real.sin θ) ∧
    (∀ θ, deriv (deriv (fun a => potential m g (i.toFun (s a)))) θ = m*g*r*Real.cos θ) := by
  have hv (θ : ℝ) : potential m g (i.toFun (s θ)) = -m*g*r*Real.cos θ := by
    rw [hs θ, potential_apply]
    change m*g*(-r*Real.cos θ) = -m*g*r*Real.cos θ
    ring
  have hd (θ : ℝ) : deriv (fun a => potential m g (i.toFun (s a))) θ = m*g*r*Real.sin θ := by
    rw [show (fun a => potential m g (i.toFun (s a))) = (fun a => -m*g*r*Real.cos a) from funext hv]
    rw [((Real.hasDerivAt_cos θ).const_mul (-m*g*r)).deriv]
    ring
  refine ⟨hv, hd, ?_⟩
  intro θ
  rw [show deriv (fun a => potential m g (i.toFun (s a))) = (fun a => m*g*r*Real.sin a) from funext hd]
  exact ((Real.hasDerivAt_sin θ).const_mul (m*g*r)).deriv

end AOCM.ConstrainedPendulum
