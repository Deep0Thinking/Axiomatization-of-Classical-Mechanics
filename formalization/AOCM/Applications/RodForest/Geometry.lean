/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Construction
public import AOCM.Models.ParticleComponents

/-!
# Rail-supported forests of rigid rods

Roots move on parallel affine lines. Every other particle has one earlier
parent and one positive-length rod. The ordering records a finite rooted
forest and permits a recursive right inverse of the combined derivative.
No rank hypothesis is supplied by the caller.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest

abbrev V := Particles.Space 3
abbrev E (r e : ℕ) := Particles.ConfigurationSpace (r + e) 3
abbrev Ambient (r e : ℕ) := Particles.Configuration (r + e) 3
abbrev CSpace (r e : ℕ) := Cartesian.Space (r * 2 + e)

/-- Roots occupy the first `r` labels; each remaining particle has one earlier parent.
Only roots carry rail constraints, and every rod has positive length. -/
structure Geometry (r e : ℕ) where
  roots_pos : 0 < r
  parent : Fin e → Fin (r + e)
  parent_lt : ∀ j, (parent j).val < r + j.val
  length : Fin e → ℝ
  length_pos : ∀ j, 0 < length j
  offset : Fin r → Fin 2 → ℝ

namespace Geometry
variable {r e : ℕ} (G : Geometry r e)

abbrev EquationIndex (r e : ℕ) := (Fin r × Fin 2) ⊕ Fin e

/-- Rail equations are followed by rod equations. -/
def indexEquiv : EquationIndex r e ≃ Fin (r * 2 + e) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin e))).trans finSumFinEquiv

/-- One of the two transverse coordinates of a spatial rail. -/
def transverse (a : Fin 2) : Fin 3 := ⟨a.val + 1, by omega⟩

/-- Relative displacement along the rod ending at child `j`. -/
def link (j : Fin e) : E r e →L[ℝ] V :=
  Particles.separation (Fin.natAdd r j) (G.parent j)

/-- The scalar rail or rod equation attached to an equation label. -/
def scalar : EquationIndex r e → SmoothScalar (Ambient r e)
  | .inl (i, a) => Particles.rail (Fin.castAdd e i) (transverse a) (G.offset i a)
  | .inr j => Particles.rod (G.link j) (G.length j)

/-- The actual differential of a rail or rod equation. -/
def scalarDerivative (x : E r e) : EquationIndex r e → E r e →L[ℝ] ℝ
  | .inl (i, a) => Particles.coordinate (Fin.castAdd e i) (transverse a)
  | .inr j => (innerSL ℝ (G.link j x)).comp (G.link j)

theorem scalar_hasFDerivAt (a : EquationIndex r e) (x : E r e) :
    HasFDerivAt (fun y : E r e => G.scalar a y) (G.scalarDerivative x a) x := by
  cases a with
  | inl a => exact Particles.rail_hasFDerivAt _ _ _ _
  | inr j => exact Interaction.rod_hasFDerivAt _ _ _

/-- All rail and rod equations as a single smooth map. -/
def equations : ContMDiffMap 𝓘(ℝ, E r e) 𝓘(ℝ, CSpace r e) (E r e) (CSpace r e) ∞ :=
  ⟨fun x => ∑ a : Fin (r * 2 + e),
      G.scalar (indexEquiv.symm a) x • EuclideanSpace.single a 1,
    ContMDiff.sum (fun a _ => (G.scalar (indexEquiv.symm a)).contMDiff.smul contMDiff_const)⟩

@[simp] theorem equations_component (x : E r e) (a : EquationIndex r e) :
    G.equations x (indexEquiv a) = G.scalar a x := by
  simp [equations, Pi.single_apply]

/-- The combined zero level imposes exactly the stated rails and rod lengths. -/
theorem equations_eq_zero_iff (x : E r e) :
    G.equations x = 0 ↔
      (∀ (i : Fin r) (a : Fin 2),
        Particles.coordinate (Fin.castAdd e i) (transverse a) x = G.offset i a) ∧
      (∀ j : Fin e, ‖G.link j x‖ = G.length j) := by
  constructor
  · intro hx
    constructor
    · intro i a
      have h := congrArg (fun y : CSpace r e => y (indexEquiv (.inl (i, a)))) hx
      rw [equations_component] at h
      change Particles.coordinate (Fin.castAdd e i) (transverse a) x - G.offset i a = 0 at h
      exact sub_eq_zero.mp h
    · intro j
      have h := congrArg (fun y : CSpace r e => y (indexEquiv (.inr j))) hx
      rw [equations_component] at h
      change (‖G.link j x‖ ^ 2 - G.length j ^ 2) / 2 = 0 at h
      have hp := G.length_pos j
      have hn := norm_nonneg (G.link j x)
      nlinarith
  · rintro ⟨hr, hl⟩
    ext b
    obtain ⟨a, rfl⟩ := indexEquiv.surjective b
    rw [equations_component]
    cases a with
    | inl a =>
      rcases a with ⟨i, a⟩
      change Particles.coordinate (Fin.castAdd e i) (transverse a) x - G.offset i a = 0
      exact sub_eq_zero.mpr (hr i a)
    | inr j =>
      change (‖G.link j x‖ ^ 2 - G.length j ^ 2) / 2 = 0
      rw [hl j]
      ring

theorem equations_derivative (x w : E r e) (a : EquationIndex r e) :
    (show CSpace r e from
      mfderiv 𝓘(ℝ, E r e) 𝓘(ℝ, CSpace r e) G.equations x w) (indexEquiv a) =
      G.scalarDerivative x a w := by
  rw [mfderiv_eq_fderiv]
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (G.scalar_hasFDerivAt (indexEquiv.symm j) x).smul_const
      (EuclideanSpace.single j (1 : ℝ)))
  change fderiv ℝ (fun y : E r e => ∑ j : Fin (r * 2 + e),
    G.scalar (indexEquiv.symm j) y • EuclideanSpace.single j (1 : ℝ)) x w (indexEquiv a) = _
  rw [h.fderiv]
  simp [Pi.single_apply]

/-- Recursively solve the transverse root equations and then each new rod equation. -/
def rightInverseComponent (x : E r e) (y : CSpace r e) (i : Fin (r + e)) : V :=
  if h : i.val < r then
    WithLp.toLp 2 ![0, y (indexEquiv (.inl (⟨i.val, h⟩, 0))),
      y (indexEquiv (.inl (⟨i.val, h⟩, 1)))]
  else
    let j : Fin e := ⟨i.val - r, by have := i.isLt; omega⟩
    rightInverseComponent x y (G.parent j) +
      (y (indexEquiv (.inr j)) / ‖G.link j x‖ ^ 2) • G.link j x
termination_by i.val
decreasing_by
  have hparent := G.parent_lt ⟨i.val - r, by have := i.isLt; omega⟩
  simp only at hparent
  omega

@[simp] theorem rightInverseComponent_root (x : E r e) (y : CSpace r e) (i : Fin r) :
    G.rightInverseComponent x y (Fin.castAdd e i) =
      WithLp.toLp 2 ![0, y (indexEquiv (.inl (i, 0))), y (indexEquiv (.inl (i, 1)))] := by
  rw [rightInverseComponent]
  simp [i.isLt]

@[simp] theorem rightInverseComponent_child (x : E r e) (y : CSpace r e) (j : Fin e) :
    G.rightInverseComponent x y (Fin.natAdd r j) =
      G.rightInverseComponent x y (G.parent j) +
      (y (indexEquiv (.inr j)) / ‖G.link j x‖ ^ 2) • G.link j x := by
  rw [rightInverseComponent]
  simp

/-- A right inverse assembled from the recursively determined particle vectors. -/
def rightInverse (x : E r e) (y : CSpace r e) : E r e :=
  Particles.assemble (r + e) 3 (G.rightInverseComponent x y)

@[simp] theorem link_rightInverse (x : E r e) (y : CSpace r e) (j : Fin e) :
    G.link j (G.rightInverse x y) =
      (y (indexEquiv (.inr j)) / ‖G.link j x‖ ^ 2) • G.link j x := by
  simp [link, rightInverse]

theorem link_norm_sq_ne_zero (x : E r e) (hx : G.equations x = 0) (j : Fin e) :
    ‖G.link j x‖ ^ 2 ≠ 0 := by
  have he := congrArg (fun y : CSpace r e => y (indexEquiv (.inr j))) hx
  rw [equations_component] at he
  change (‖G.link j x‖ ^ 2 - G.length j ^ 2) / 2 = 0 at he
  have hp := G.length_pos j
  intro hz
  rw [hz] at he
  nlinarith

/-- The derivative of all constraints is surjective at every constrained configuration. -/
theorem equations_regular (x : E r e) (hx : G.equations x = 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, E r e) 𝓘(ℝ, CSpace r e) G.equations x) := by
  intro y
  change CSpace r e at y
  refine ⟨G.rightInverse x y, ?_⟩
  change (show CSpace r e from mfderiv 𝓘(ℝ, E r e) 𝓘(ℝ, CSpace r e)
    G.equations x (G.rightInverse x y)) = y
  ext b
  obtain ⟨a, rfl⟩ := indexEquiv.surjective b
  rw [equations_derivative]
  cases a with
  | inl a =>
    rcases a with ⟨i, a⟩
    fin_cases a <;> simp [scalarDerivative, Particles.coordinate, rightInverse, transverse]
  | inr j =>
    change inner ℝ (G.link j x) (G.link j (G.rightInverse x y)) = _
    rw [link_rightInverse, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (G.link_norm_sq_ne_zero x hx j)

/-- The supplied compatible position witnesses a nonempty regular constraint manifold. -/
theorem exists_configuration (x₀ : E r e) (hx₀ : G.equations x₀ = 0) :
    ∃ (Q : ConfigurationManifold.{0}) (i : HolonomicConstraint Q (Ambient r e))
      (f : ConstraintEquations i (r * 2 + e)),
      Q.dim = r + 2 * e ∧ f.function = G.equations := by
  have hpos := G.roots_pos
  obtain ⟨Q, i, f, hdim, hf⟩ := exists_regular_constraint (Ambient r e) (r * 2 + e)
    (by omega) (by change r * 2 + e ≤ (r + e) * 3; omega)
    G.equations ⟨x₀, hx₀⟩ G.equations_regular
  refine ⟨Q, i, f, ?_, hf⟩
  change Q.dim = (r + e) * 3 - (r * 2 + e) at hdim
  omega

/-- The configuration manifold determined by the forest equations. -/
abbrev configuration (x₀ : E r e) (hx₀ : G.equations x₀ = 0) : ConfigurationManifold.{0} :=
  (G.exists_configuration x₀ hx₀).choose

/-- Inclusion of the regular-level configuration into ambient particle space. -/
abbrev constraint (x₀ : E r e) (hx₀ : G.equations x₀ = 0) :=
  (G.exists_configuration x₀ hx₀).choose_spec.choose

/-- The rail and rod equations associated with the selected configuration manifold. -/
abbrev constraintEquations (x₀ : E r e) (hx₀ : G.equations x₀ = 0) :=
  (G.exists_configuration x₀ hx₀).choose_spec.choose_spec.choose

@[simp] theorem configuration_dim (x₀ : E r e) (hx₀ : G.equations x₀ = 0) :
    (G.configuration x₀ hx₀).dim = r + 2 * e :=
  (G.exists_configuration x₀ hx₀).choose_spec.choose_spec.choose_spec.1

@[simp] theorem constraintEquations_function (x₀ : E r e) (hx₀ : G.equations x₀ = 0) :
    (G.constraintEquations x₀ hx₀).function = G.equations :=
  (G.exists_configuration x₀ hx₀).choose_spec.choose_spec.choose_spec.2

/-- Every compatible ambient configuration has a preimage under the constraint inclusion. -/
theorem exists_configuration_of_equations (x₀ : E r e) (hx₀ : G.equations x₀ = 0)
    (x : E r e) (hx : G.equations x = 0) :
    ∃ q, (G.constraint x₀ hx₀).toFun q = x := by
  have h : x ∈ {y | (G.constraintEquations x₀ hx₀).function y = 0} := by
    change (G.constraintEquations x₀ hx₀).function x = 0
    rw [constraintEquations_function]
    exact hx
  rw [← (G.constraintEquations x₀ hx₀).realizes] at h
  exact h

end Geometry
end AOCM.RodForest
