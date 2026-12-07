/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Equations
public import AOCM.Constraints.RegularLevel
public import AOCM.Lagrangian.MetricHessian
public import AOCM.Models.EuclideanMetric

/-!
# Positive-radius spheres as regular holonomic constraints

The configuration manifold is constructed from the actual regular level set.
The constraint differential, metric Hessian and Gram matrix are computed from
the original definitions, rather than supplied as additional assumptions.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.SphericalConstraint
open Cartesian

/-- The smooth scalar equation whose zero level is the sphere of positive radius. -/
def scalar (d : ℕ) (r : ℝ) : SmoothScalar (configuration d) :=
  ⟨fun x : Space d => (‖x‖ ^ 2 - r ^ 2) / 2,
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2).contMDiff⟩

/-- The actual differential of the scalar sphere equation is pairing with position. -/
theorem scalar_differential (d : ℕ) (r : ℝ) (x : Space d) :
    mfderiv (configuration d).model 𝓘(ℝ, ℝ) (scalar d r) x = innerSL ℝ x := by
  rw [mfderiv_eq_fderiv]
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (r ^ 2)).mul_const (1 / 2 : ℝ)
  change fderiv ℝ (fun x : Space d => (‖x‖ ^ 2 - r ^ 2) / 2) x = _
  simp only [div_eq_mul_inv, one_mul] at hd ⊢
  rw [hd.fderiv]
  ext v
  simp only [two_smul, smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The one-component smooth constraint map for a sphere. -/
def function (d : ℕ) (r : ℝ) :
    ContMDiffMap 𝓘(ℝ, Space d) 𝓘(ℝ, Space 1) (Space d) (Space 1) ∞ :=
  ⟨fun x => scalar d r x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    (scalar d r).contMDiff.smul contMDiff_const⟩

/-- The constraint map has the stated one-component coordinate expression. -/
theorem function_apply (d : ℕ) (r : ℝ) (x : Space d) :
    function d r x = WithLp.toLp 2 ![(‖x‖ ^ 2 - r ^ 2) / 2] := by
  ext a
  fin_cases a
  simp [function, scalar]

/-- For positive radius, the zero level is precisely the sphere. -/
theorem function_zero_iff (d : ℕ) (r : ℝ) (hr : 0 < r) (x : Space d) :
    function d r x = 0 ↔ ‖x‖ = r := by
  rw [function_apply]
  constructor
  · intro h
    have he := congrArg (fun y : Space 1 => y 0) h
    have hn := norm_nonneg x
    simp at he
    nlinarith
  · intro h
    ext a
    fin_cases a
    simp [h]

/-- The actual differential of the constraint map pairs velocity with position. -/
theorem function_differential (d : ℕ) (r : ℝ) (x v : Space d) :
    mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space 1) (function d r) x v =
      inner ℝ x v • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [mfderiv_eq_fderiv]
  have hs : HasFDerivAt (fun y : Space d => scalar d r y) (innerSL ℝ x) x := by
    have hc : ContDiff ℝ ∞ (fun y : Space d => scalar d r y) :=
      ((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2
    have he := scalar_differential d r x
    rw [mfderiv_eq_fderiv] at he
    exact he ▸ (hc.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun A => A v) (hs.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).fderiv

/-- The constraint differential is surjective at every point of the positive-radius sphere. -/
theorem function_regular (d : ℕ) (r : ℝ) (hr : 0 < r) (x : Space d)
    (hx : function d r x = 0) :
    Function.Surjective (mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, Space 1) (function d r) x) := by
  intro y
  change Space 1 at y
  have hn := (function_zero_iff d r hr x).mp hx
  refine ⟨(y 0 / r ^ 2) • x, ?_⟩
  rw [function_differential, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  change ((y 0 / r ^ 2) * r ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = y
  ext a
  fin_cases a
  simp [ne_of_gt hr]

/-- A positive-dimensional ambient space contains a point of every positive-radius sphere. -/
theorem function_level_nonempty (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    {x : Space d | function d r x = 0}.Nonempty := by
  let a : Fin d := ⟨0, hd⟩
  refine ⟨EuclideanSpace.single a r, (function_zero_iff d r hr _).mpr ?_⟩
  simp [abs_of_pos hr]

/-- The regular level theorem constructs the actual embedded sphere and its regular constraint equations. -/
theorem exists_constraint (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    ∃ (Q : ConfigurationManifold) (i : HolonomicConstraint Q (configuration d))
      (f : ConstraintEquations i 1),
      Q.dim = d - 1 ∧ Set.range i.toFun = {x : Space d | ‖x‖ = r} ∧
      f.function = function d r := by
  obtain ⟨Q, i, hdim, him⟩ := exists_regular_level_embedding (configuration d) 1 hd
    (function d r) (function_level_nonempty d hd r hr) (function_regular d r hr)
  let f : ConstraintEquations i 1 := ⟨by norm_num, hd, function d r,
    function_regular d r hr, him⟩
  refine ⟨Q, i, f, hdim, ?_, rfl⟩
  rw [him]
  ext x
  exact function_zero_iff d r hr x

/-- The metric Hessian of the sphere equation is the Euclidean inner product. -/
theorem scalar_hessian (d : ℕ) (m r : ℝ) (hm : 0 < m) (q u v : Space d) :
    (scalarMassMetric d m hm).hessian (scalar d r) q u v = inner ℝ u v := by
  let h := scalarMassMetric d m hm
  have hg : (fun x : Space d => h.sharp x (mfderiv (configuration d).model 𝓘(ℝ, ℝ) (scalar d r) x)) =
      fun x : Space d => m⁻¹ • x := by
    funext x
    rw [scalar_differential, scalarMassMetric_sharp_inner]
  unfold MassMetric.hessian
  rw [scalarMassMetric_cov d m hm _ q u
    ((h.scalarGradient_smooth (scalar d r)).mdifferentiable (by simp) q)]
  rw [hg, scalarMassMetric_apply]
  have hd : HasFDerivAt (fun x : Space d => m⁻¹ • x)
      (m⁻¹ • ContinuousLinearMap.id ℝ (Space d)) q := (hasFDerivAt_id q).const_smul m⁻¹
  rw [hd.fderiv]
  simp [real_inner_smul_left, ne_of_gt hm]

variable {d : ℕ} {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration d)}
  (f : ConstraintEquations i 1) {r : ℝ} (hf : f.function = function d r)
include hf

/-- Any constraint model with the sphere equation has the same scalar component. -/
theorem component_eq : f.component 0 = scalar d r := by
  apply DFunLike.ext
  intro x
  change f.function x 0 = _
  rw [hf]
  change scalar d r x * 1 = scalar d r x
  exact mul_one _

/-- Its constraint covector is the ambient inner-product covector of position. -/
theorem differential_eq (x : Space d) : f.differential 0 x = innerSL ℝ x := by
  unfold ConstraintEquations.differential
  rw [component_eq f hf, scalar_differential]

/-- Every point of the embedded constraint manifold has the prescribed radius. -/
theorem norm_position (hr : 0 < r) (q : Q.Carrier) : ‖(show Space d from i.toFun q)‖ = r := by
  apply (function_zero_iff d r hr _).mp
  rw [← hf]
  exact f.function_zero q

/-- The one-entry inverse-metric Gram matrix is the squared radius divided by mass. -/
theorem gram_eq (m : ℝ) (hm : 0 < m) (hr : 0 < r) (q : Q.Carrier) :
    f.gram (scalarMassMetric d m hm) q 0 0 = r ^ 2 / m := by
  unfold ConstraintEquations.gram
  rw [differential_eq f hf, scalarMassMetric_sharp_inner]
  change inner ℝ (show Space d from i.toFun q) (m⁻¹ • (show Space d from i.toFun q)) = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_position f hf hr]
  ring

end AOCM.SphericalConstraint
