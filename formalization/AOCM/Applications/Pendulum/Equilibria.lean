/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Pendulum.Constraint
public import AOCM.Applications.Pendulum.Model
public import AOCM.Applications.SphericalConstraint.Model
public import AOCM.Constraints.StandardModels

/-!
# Spherical reactions and constrained pendulum equilibria
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.ConstrainedPendulum
open Cartesian HolonomicExamples
variable {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration 2)}

/-- A nonzero point on the vertical axis is a constrained equilibrium of the vertical potential. -/
theorem vertical_equilibrium (h : MassMetric (configuration 2))
    (f : ConstraintEquations i 1) (r : ℝ) (hf : f.function = SphericalConstraint.function 2 r)
    (m g : ℝ) (q : Q.Carrier) (y : ℝ) (hy : y ≠ 0)
    (hq : i.toFun q = WithLp.toLp 2 ![0,y]) :
    (potentialModel h i (potential m g)).IsEquilibrium q := by
  let C := potentialModel h i (potential m g)
  apply (C.equilibrium_iff_critical rfl (potential m g) (fun _ => rfl) q).mpr
  rw [C.pullScalar_differential]
  change (mfderiv (configuration 2).model 𝓘(ℝ, ℝ) (potential m g) (i.toFun q)).comp
    (i.differential q) = 0
  rw [potential_differential]
  apply ContinuousLinearMap.ext
  intro v
  let u : Plane := i.differential q v
  have hz := f.tangent_le_kernel q ⟨v, rfl⟩
  have hp : f.differential 0 (i.toFun q) (i.differential q v) = 0 := by
    rw [f.differential_apply]
    exact congrArg (fun a : Space 1 => a 0) hz
  rw [SphericalConstraint.differential_eq f hf] at hp
  change inner ℝ (show Plane from i.toFun q) u = 0 at hp
  rw [hq, vertical_position] at hp
  have he : y * u 1 = 0 := by simpa [EuclideanSpace.inner_single_left] using hp
  have hu : u 1 = 0 := (mul_eq_zero.mp he).resolve_left hy
  change m*g*u 1 = 0
  rw [hu, mul_zero]

end AOCM.ConstrainedPendulum

namespace AOCM.HolonomicExamples

/-- An arbitrary-radius circle has two vertical equilibria, strict potential extrema, and no ambient potential critical point. -/
theorem pendulum_equilibria (m r g : ℝ) (hm : 0 < m) (hr : 0 < r) (hg : 0 < g) :
    ∃ (h : MassMetric (Cartesian.configuration 2)) (Q : ConfigurationManifold)
      (i : HolonomicConstraint Q (Cartesian.configuration 2))
      (V : SmoothScalar (Cartesian.configuration 2)),
      (∀ (x u v : Cartesian.Space 2), h.form x u v = m * inner ℝ u v) ∧
      Q.dim = 1 ∧ Set.range i.toFun = {x : Cartesian.Space 2 | ‖x‖ = r} ∧
      (∀ x : Cartesian.Space 2, V x = m*g*x 1) ∧
      (∀ x : Cartesian.Space 2,
        (show ℝ from mfderiv (Cartesian.configuration 2).model 𝓘(ℝ, ℝ) V x
          (EuclideanSpace.single (1 : Fin 2) 1)) = m*g) ∧
      let C := potentialModel h i V
      ∃ bottom top : Q.Carrier,
        i.toFun bottom = WithLp.toLp 2 ![0,-r] ∧ i.toFun top = WithLp.toLp 2 ![0,r] ∧
        C.IsEquilibrium bottom ∧ C.IsEquilibrium top ∧
        (∀ q, q ≠ bottom → V (i.toFun bottom) < V (i.toFun q)) ∧
        (∀ q, q ≠ top → V (i.toFun q) < V (i.toFun top)) ∧
        ∃ s : ContMDiffMap 𝓘(ℝ, ℝ) Q.model ℝ Q.Carrier ∞,
          (∀ θ, i.toFun (s θ) = WithLp.toLp 2 ![r*Real.sin θ, -r*Real.cos θ]) ∧
          (∀ θ, V (i.toFun (s θ)) = -m*g*r*Real.cos θ) ∧
          (∀ θ, deriv (fun a => V (i.toFun (s a))) θ = m*g*r*Real.sin θ) ∧
          (∀ θ, deriv (deriv (fun a => V (i.toFun (s a)))) θ = m*g*r*Real.cos θ) := by
  obtain ⟨Q, i, f, hdim, him, hf⟩ := SphericalConstraint.exists_constraint 2 (by norm_num) r hr
  let h := Cartesian.scalarMassMetric 2 m hm
  let V := ConstrainedPendulum.potential m g
  refine ⟨h, Q, i, V, Cartesian.scalarMassMetric_apply 2 m hm, hdim, him,
    ConstrainedPendulum.potential_apply m g, ConstrainedPendulum.potential_vertical_derivative m g, ?_⟩
  have hbottom : (WithLp.toLp 2 ![0,-r] : Cartesian.Space 2) ∈ Set.range i.toFun := by
    rw [him]
    change ‖(WithLp.toLp 2 ![0,-r] : Cartesian.Space 2)‖ = r
    rw [ConstrainedPendulum.vertical_position_norm]
    simp [abs_of_pos hr]
  have htop : (WithLp.toLp 2 ![0,r] : Cartesian.Space 2) ∈ Set.range i.toFun := by
    rw [him]
    change ‖(WithLp.toLp 2 ![0,r] : Cartesian.Space 2)‖ = r
    rw [ConstrainedPendulum.vertical_position_norm, abs_of_pos hr]
  obtain ⟨bottom, hb⟩ := hbottom
  obtain ⟨top, ht⟩ := htop
  refine ⟨bottom, top, hb, ht,
    ConstrainedPendulum.vertical_equilibrium h f r hf m g bottom (-r) (neg_ne_zero.mpr (ne_of_gt hr)) hb,
    ConstrainedPendulum.vertical_equilibrium h f r hf m g top r (ne_of_gt hr) ht, ?_, ?_, ?_⟩
  · intro q hq
    have hn := SphericalConstraint.norm_position f hf hr q
    have he : (show Cartesian.Space 2 from i.toFun q) ≠ WithLp.toLp 2 ![0,-r] := by
      intro hq'
      exact hq (i.embedding.isEmbedding.injective (hq'.trans hb.symm))
    have hs := (ConstrainedPendulum.strict_vertical_bounds r hr _ hn).1 he
    change ConstrainedPendulum.potential m g (i.toFun bottom) < ConstrainedPendulum.potential m g (i.toFun q)
    rw [hb, ConstrainedPendulum.potential_apply, ConstrainedPendulum.potential_apply]
    exact mul_lt_mul_of_pos_left hs (mul_pos hm hg)
  · intro q hq
    have hn := SphericalConstraint.norm_position f hf hr q
    have he : (show Cartesian.Space 2 from i.toFun q) ≠ WithLp.toLp 2 ![0,r] := by
      intro hq'
      exact hq (i.embedding.isEmbedding.injective (hq'.trans ht.symm))
    have hs := (ConstrainedPendulum.strict_vertical_bounds r hr _ hn).2 he
    change ConstrainedPendulum.potential m g (i.toFun q) < ConstrainedPendulum.potential m g (i.toFun top)
    rw [ht, ConstrainedPendulum.potential_apply, ConstrainedPendulum.potential_apply]
    exact mul_lt_mul_of_pos_left hs (mul_pos hm hg)
  · obtain ⟨s, hs⟩ := ConstrainedPendulum.exists_angular_parameterization r hr him
    exact ⟨s, hs, ConstrainedPendulum.angular_potential m g r s hs⟩
end AOCM.HolonomicExamples

namespace AOCM.Pendulum

/-- The lower vertical configuration of the unit-circle pendulum. -/
def bottom : configuration.Carrier :=
  ⟨EuclideanSpace.single (1 : Fin 2) (-1), by simp⟩

/-- The upper vertical configuration of the unit-circle pendulum. -/
def top : configuration.Carrier :=
  ⟨EuclideanSpace.single (1 : Fin 2) 1, by simp⟩

namespace Parameters
variable (P : Parameters)

/-- Both vertical configurations are rest motions of the original pendulum model. -/
theorem vertical_rest_motion (I : TimeInterval) (q : configuration.Carrier)
    (hq : q = bottom ∨ q = top) :
    (Examples.stationaryHistory configuration I q).IsMotion P.model.law := by
  apply (P.intrinsic_equation _).mpr
  intro t
  rw [circleMetric.leviCivita.acceleration_eq_zero_of_constant _ q (fun _ => rfl) t]
  have hp : projection q e₂ = 0 := by
    apply tangent_representation_injective q
    rw [projection_apply]
    rw [show ambientVelocity q 0 = 0 by exact map_zero (inclusion.differential q)]
    change ambientProjection q e₂ = 0
    rcases hq with rfl | rfl
    · simp [ambientProjection, position, bottom, e₂,
        EuclideanSpace.inner_single_left]
      ext j
      fin_cases j <;> simp
    · simp [ambientProjection, position, top, e₂]
  change 0 = (-(P.gravity / P.length)) • projection q e₂
  rw [hp, smul_zero]

/-- The lower and upper configurations are the strict global potential extrema. -/
theorem potential_strict_extrema (t : ℝ) :
    (∀ q : configuration.Carrier, q ≠ bottom →
      P.potential (t, bottom) < P.potential (t, q)) ∧
    (∀ q : configuration.Carrier, q ≠ top →
      P.potential (t, q) < P.potential (t, top)) := by
  have hc : 0 < P.mass * P.gravity * P.length :=
    mul_pos (mul_pos P.mass_positive P.gravity_positive) P.length_positive
  have hn (q : configuration.Carrier) : ‖position q‖ = 1 := by
    simp [position]
  constructor
  · intro q hq
    have hne : position q ≠ WithLp.toLp 2 ![0, -(1 : ℝ)] := by
      intro h
      apply hq
      apply Subtype.ext
      exact h.trans (ConstrainedPendulum.vertical_position (-1))
    have hs := (ConstrainedPendulum.strict_vertical_bounds 1 (by norm_num) _ (hn q)).1 hne
    change (P.mass * P.gravity * P.length) * (-1) <
      (P.mass * P.gravity * P.length) * position q 1
    exact mul_lt_mul_of_pos_left hs hc
  · intro q hq
    have hne : position q ≠ WithLp.toLp 2 ![0, (1 : ℝ)] := by
      intro h
      apply hq
      apply Subtype.ext
      exact h.trans (ConstrainedPendulum.vertical_position 1)
    have hs := (ConstrainedPendulum.strict_vertical_bounds 1 (by norm_num) _ (hn q)).2 hne
    change (P.mass * P.gravity * P.length) * position q 1 <
      (P.mass * P.gravity * P.length) * 1
    exact mul_lt_mul_of_pos_left hs hc

end Parameters
end AOCM.Pendulum
