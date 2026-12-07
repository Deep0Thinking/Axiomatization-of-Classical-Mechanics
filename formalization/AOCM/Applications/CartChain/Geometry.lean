/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Construction
public import AOCM.Models.ParticleComponents

/-!
# Geometry of two carts and a spatial three-link chain

Seven regular equations define the eight-dimensional configuration manifold.
The right inverse proves rank even at collinear links. A hanging configuration
provides a collision-free witness when rail separation and rod lengths are positive.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
-- Unfold the packaged Cartesian carrier in finite coordinate calculations.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.CartChainBenchmark

abbrev V := Particles.Space 3
abbrev E := Particles.ConfigurationSpace 5 3
abbrev Ambient := Particles.Configuration 5 3
abbrev CSpace := Cartesian.Space 7

/-- The position of one of the five particles. -/
def pos (i : Fin 5) : E →L[ℝ] V := Particles.component 5 3 i

/-- One Cartesian component of a particle position. -/
def coord (i : Fin 5) (j : Fin 3) : E →L[ℝ] ℝ :=
  Particles.coordinate i j

/-- The three oriented rods, following the chain 0–2–3–4. -/
def link (j : Fin 3) : E →L[ℝ] V :=
  ![pos 2 - pos 0, pos 3 - pos 2, pos 4 - pos 3] j

/-- A scalar rail constraint with prescribed transverse offset. -/
def rail (i : Fin 5) (j : Fin 3) (offset : ℝ) : SmoothScalar Ambient :=
  Particles.rail i j offset

/-- A squared-distance rod constraint, divided by two. -/
def rod (j : Fin 3) (length : ℝ) : SmoothScalar Ambient :=
  Particles.rod (link j) length

/-- The four rail equations followed by the three rod equations. -/
def scalar (b : ℝ) (length : Fin 3 → ℝ) : Fin 7 → SmoothScalar Ambient :=
  ![rail 0 1 0, rail 0 2 0, rail 1 1 b, rail 1 2 0,
    rod 0 (length 0), rod 1 (length 1), rod 2 (length 2)]

/-- The actual seven constraint covectors at an ambient position. -/
def scalarDerivative (x : E) : Fin 7 → E →L[ℝ] ℝ :=
  ![coord 0 1, coord 0 2, coord 1 1, coord 1 2,
    (innerSL ℝ (link 0 x)).comp (link 0),
    (innerSL ℝ (link 1 x)).comp (link 1),
    (innerSL ℝ (link 2 x)).comp (link 2)]

theorem rail_hasFDerivAt (i : Fin 5) (j : Fin 3) (offset : ℝ) (x : E) :
    HasFDerivAt (fun y : E => rail i j offset y) (coord i j) x :=
  (coord i j).hasFDerivAt.sub_const offset

theorem rod_hasFDerivAt (j : Fin 3) (length : ℝ) (x : E) :
    HasFDerivAt (fun y : E => rod j length y) ((innerSL ℝ (link j x)).comp (link j)) x :=
  Interaction.rod_hasFDerivAt (link j) length x

theorem scalar_hasFDerivAt (b : ℝ) (length : Fin 3 → ℝ) (a : Fin 7) (x : E) :
    HasFDerivAt (fun y : E => scalar b length a y) (scalarDerivative x a) x := by
  fin_cases a
  all_goals first | exact rail_hasFDerivAt _ _ _ _ | exact rod_hasFDerivAt _ _ _

/-- The seven rail and rod equations as one smooth map. -/
def equations (b : ℝ) (length : Fin 3 → ℝ) :
    ContMDiffMap 𝓘(ℝ, E) 𝓘(ℝ, CSpace) E CSpace ∞ :=
  ⟨fun x => ∑ a, scalar b length a x • EuclideanSpace.single a 1,
    ContMDiff.sum (fun a _ => (scalar b length a).contMDiff.smul contMDiff_const)⟩

@[simp] theorem equations_component (b : ℝ) (length : Fin 3 → ℝ) (x : E) (a : Fin 7) :
    equations b length x a = scalar b length a x := by
  simp [equations, Pi.single_apply]

theorem equations_derivative (b : ℝ) (length : Fin 3 → ℝ) (x w : E) (a : Fin 7) :
    (show CSpace from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CSpace) (equations b length) x w) a =
      scalarDerivative x a w := by
  rw [mfderiv_eq_fderiv]
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (scalar_hasFDerivAt b length j x).smul_const (EuclideanSpace.single j (1 : ℝ)))
  change fderiv ℝ (fun y : E => ∑ j, scalar b length j y • EuclideanSpace.single j (1 : ℝ)) x w a = _
  rw [h.fderiv]
  simp [Pi.single_apply]

/-- An explicit right inverse of the constraint derivative on the zero level. -/
def rightInverse (x : E) (y : CSpace) : E :=
  let w0 : V := WithLp.toLp 2 ![0, y 0, y 1]
  let w1 : V := WithLp.toLp 2 ![0, y 2, y 3]
  let w2 := w0 + (y 4 / ‖link 0 x‖ ^ 2) • link 0 x
  let w3 := w2 + (y 5 / ‖link 1 x‖ ^ 2) • link 1 x
  let w4 := w3 + (y 6 / ‖link 2 x‖ ^ 2) • link 2 x
  Particles.assemble 5 3 ![w0, w1, w2, w3, w4]

theorem link_rightInverse (x : E) (y : CSpace) (j : Fin 3) :
    link j (rightInverse x y) =
      (y (![4, 5, 6] j) / ‖link j x‖ ^ 2) • link j x := by
  fin_cases j <;> simp [link, rightInverse, pos]

theorem equations_regular (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) (x : E) (hx : equations b length x = 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CSpace) (equations b length) x) := by
  have hn (j : Fin 3) : ‖link j x‖ ^ 2 ≠ 0 := by
    have he := congrArg (fun y : CSpace => y (![4, 5, 6] j)) hx
    rw [equations_component] at he
    have hs : scalar b length (![4, 5, 6] j) x =
        (‖link j x‖ ^ 2 - length j ^ 2) / 2 := by
      fin_cases j <;> rfl
    rw [hs] at he
    have hp := hl j
    intro hz
    change (‖link j x‖ ^ 2 - length j ^ 2) / 2 = 0 at he
    rw [hz] at he
    nlinarith
  intro y
  change CSpace at y
  refine ⟨rightInverse x y, ?_⟩
  change (show CSpace from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CSpace)
    (equations b length) x (rightInverse x y)) = y
  ext a
  rw [equations_derivative]
  fin_cases a
  · simp [scalarDerivative, coord, Particles.coordinate, rightInverse]
  · simp [scalarDerivative, coord, Particles.coordinate, rightInverse]
  · simp [scalarDerivative, coord, Particles.coordinate, rightInverse]
  · simp [scalarDerivative, coord, Particles.coordinate, rightInverse]
  all_goals
    change inner ℝ (link _ x) (link _ (rightInverse x y)) = _
    rw [link_rightInverse, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (hn _)

/-- Both carts at longitudinal zero and all three rods pointing down. -/
def restingPosition (b : ℝ) (length : Fin 3 → ℝ) : E :=
  let down (s : ℝ) : V := EuclideanSpace.single 2 (-s)
  Particles.assemble 5 3
    ![0, EuclideanSpace.single 1 b, down (length 0),
      down (length 0) + down (length 1),
      down (length 0) + down (length 1) + down (length 2)]

theorem equations_nonempty (b : ℝ) (length : Fin 3 → ℝ) :
    {x : E | equations b length x = 0}.Nonempty := by
  refine ⟨restingPosition b length, ?_⟩
  ext a
  rw [equations_component]
  fin_cases a <;>
    simp [scalar, rail, rod, Particles.rail, Particles.rod, Interaction.rod,
      Particles.coordinate, link, pos, restingPosition, Real.norm_eq_abs,
      sq_abs]

/-- The hanging witness satisfies all seven equations exactly. -/
theorem restingPosition_equations (b : ℝ) (length : Fin 3 → ℝ) :
    equations b length (restingPosition b length) = 0 := by
  ext a
  rw [equations_component]
  fin_cases a <;>
    simp [scalar, rail, rod, Particles.rail, Particles.rod, Interaction.rod,
      Particles.coordinate, link, pos, restingPosition, Real.norm_eq_abs, sq_abs]

/-- A witness for a nonempty collision-free admitted domain, without numerical assumptions. -/
theorem resting_collisionFree (b : ℝ) (hb : 0 < b) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) (i j : Fin 5) (hij : i ≠ j) :
    pos i (restingPosition b length) ≠ pos j (restingPosition b length) := by
  intro h
  have hy := congrArg (fun v : V => v 1) h
  have hz := congrArg (fun v : V => v 2) h
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  fin_cases i <;> fin_cases j
  all_goals try exact hij rfl
  all_goals simp [pos, restingPosition] at hy hz
  all_goals linarith

/-- The concrete seven equations give an actual eight-dimensional AOCM configuration. -/
theorem exists_configuration (b : ℝ) (length : Fin 3 → ℝ) (hl : ∀ j, 0 < length j) :
    ∃ (Q : ConfigurationManifold) (i : HolonomicConstraint Q Ambient)
      (f : ConstraintEquations i 7), Q.dim = 8 ∧ f.function = equations b length := by
  exact exists_regular_constraint Ambient 7 (by decide) (by decide)
    (equations b length) (equations_nonempty b length) (equations_regular b length hl)

/-- The actual configuration manifold obtained from the seven regular equations. -/
abbrev configuration (b : ℝ) (length : Fin 3 → ℝ) (hl : ∀ j, 0 < length j) :=
  (exists_configuration b length hl).choose

/-- Inclusion of the selected regular-level manifold into ambient particle space. -/
abbrev constraint (b : ℝ) (length : Fin 3 → ℝ) (hl : ∀ j, 0 < length j) :=
  (exists_configuration b length hl).choose_spec.choose

/-- The concrete constraint equations on the selected manifold. -/
abbrev constraintEquations (b : ℝ) (length : Fin 3 → ℝ) (hl : ∀ j, 0 < length j) :=
  (exists_configuration b length hl).choose_spec.choose_spec.choose

@[simp] theorem configuration_dim (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) : (configuration b length hl).dim = 8 :=
  (exists_configuration b length hl).choose_spec.choose_spec.choose_spec.1

@[simp] theorem constraintEquations_function (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) :
    (constraintEquations b length hl).function = equations b length :=
  (exists_configuration b length hl).choose_spec.choose_spec.choose_spec.2

/-- Every constrained ambient position has a preimage in the selected manifold. -/
theorem exists_configuration_of_equations (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) (x : E) (hx : equations b length x = 0) :
    ∃ q, (constraint b length hl).toFun q = x := by
  have h : x ∈ {y | (constraintEquations b length hl).function y = 0} := by
    change (constraintEquations b length hl).function x = 0
    rw [constraintEquations_function]
    exact hx
  rw [← (constraintEquations b length hl).realizes] at h
  exact h

end AOCM.CartChainBenchmark
