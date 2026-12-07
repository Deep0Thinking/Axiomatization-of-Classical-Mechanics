/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.ParticleComponents
public import AOCM.Particles.MassMetricDual
public import AOCM.Reference.AccelerationComparison

/-!
# Cartesian derivatives of the particle mass metric

Constant positive particle masses identify Levi–Civita acceleration with the
ordinary second derivative, and the metric Hessian with its Cartesian form.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Identify the packaged Cartesian tangent fibers with their Euclidean representatives.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

variable {N d : ℕ} (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)

/-- Flattening particle coordinates preserves their product Euclidean inner product. -/
theorem inner_eq_sum_components (x y : ConfigurationSpace N d) :
    inner ℝ x y = ∑ i, inner ℝ (component N d i x) (component N d i y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  change (∑ k, y k * x k) =
    ∑ i : Fin N, ∑ j : Fin d, y (finProdFinEquiv (i, j)) * x (finProdFinEquiv (i, j))
  simpa only [Fintype.sum_prod_type] using
    (Equiv.sum_comp (finProdFinEquiv : Fin N × Fin d ≃ Fin (N * d))
      (fun k => y k * x k)).symm

/-- The diagonal inverse mass matrix acts separately on every particle vector. -/
def inverseMass : ConfigurationSpace N d →L[ℝ] ConfigurationSpace N d :=
  (show ConfigurationSpace N d →ₗ[ℝ] ConfigurationSpace N d from
    { toFun := fun v => assemble N d (fun i => (m i)⁻¹ • component N d i v)
      map_add' := by
        intro u v
        ext k
        simp [assemble, map_add, smul_add]
      map_smul' := by
        intro c v
        ext k
        simp [assemble, map_smul, smul_smul, mul_comm, mul_assoc] }).toContinuousLinearMap

/-- Each block of the inverse mass operator is scalar multiplication by the reciprocal mass. -/
theorem inverseMass_component (v : ConfigurationSpace N d) (i : Fin N) :
    component N d i (inverseMass m v) = (m i)⁻¹ • component N d i v := by
  change component N d i (assemble N d (fun j => (m j)⁻¹ • component N d j v)) = _
  rw [component_assemble]

/-- Raising a Euclidean force covector applies precisely the diagonal inverse mass matrix. -/
theorem massMetric_sharp_inner (q f : ConfigurationSpace N d) :
    (massMetric N d m hm).sharp q (innerSL ℝ f) = inverseMass m f := by
  have he : innerSL ℝ f = forceCovector (fun i => component N d i f) := by
    ext w
    simpa only [innerSL_apply_apply, forceCovector_apply] using inner_eq_sum_components f w
  rw [he, massMetric_sharp_forceCovector]
  rfl

/-- A constant particle mass metric gives ordinary Cartesian acceleration. -/
theorem massMetric_acceleration {I : TimeInterval}
    (γ : ConfigurationHistory (Configuration N d) I) (t : I.Point) :
    (massMetric N d m hm).leviCivita.acceleration γ t =
      IntervalCoordinates.acceleration γ t := by
  have he := (massMetric N d m hm).leviCivita_unique (Cartesian.flatConnection (N * d))
    (massMetric_compatible N d m hm)
  rw [ReferenceConnection.acceleration_eq_of_difference_eq_zero _ _ γ t
    (he (γ t) (Set.mem_univ _)), Cartesian.flatConnection_acceleration]

/-- On differentiable fields the same connection is the Cartesian derivative. -/
theorem massMetric_cov (Y : VectorField (Configuration N d))
    (q u : ConfigurationSpace N d)
    (hY : MDifferentiableAt (Configuration N d).model (Configuration N d).model.tangent
      (fun x => (⟨x, Y x⟩ : (Configuration N d).KinematicState)) q) :
    (massMetric N d m hm).leviCivita.cov Y q u =
      fderiv ℝ (fun x : ConfigurationSpace N d =>
        (show ConfigurationSpace N d from Y x)) q u := by
  have hd := (massMetric N d m hm).leviCivita.difference_apply
    (Cartesian.flatConnection (N * d)) (fun _ => u) Y q hY
  have he := (massMetric N d m hm).leviCivita_unique
    (Cartesian.flatConnection (N * d)) (massMetric_compatible N d m hm) q (Set.mem_univ _)
  rw [he] at hd
  have hcov : (massMetric N d m hm).leviCivita.cov Y q u =
      (Cartesian.flatConnection (N * d)).cov Y q u :=
    (sub_eq_zero.mp hd.symm).symm
  rw [hcov, Cartesian.flatConnection_cov]
  rfl

/-- The metric Hessian differentiates the scalar's Cartesian directional derivative. -/
theorem massMetric_hessian (f : SmoothScalar (Configuration N d))
    (q u v : ConfigurationSpace N d) :
    (massMetric N d m hm).hessian f q u v =
      fderiv ℝ (fun x : ConfigurationSpace N d =>
        mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) f x v) q u := by
  let g := massMetric N d m hm
  let X : VectorField (Configuration N d) :=
    fun x => g.sharp x (mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) f x)
  let Y : VectorField (Configuration N d) := fun _ => v
  have hX := (g.scalarGradient_smooth f).mdifferentiable (by simp) q
  have hY : MDifferentiableAt (Configuration N d).model (Configuration N d).model.tangent
      (fun x => (⟨x, Y x⟩ : (Configuration N d).KinematicState)) q := by
    exact (modelConstantField_smooth (Configuration N d) v).mdifferentiable (by simp) q
  have h := g.leviCivita_compatible X Y q hX hY u
  have he : (fun x => g.form x (X x) (Y x)) =
      (fun x => (show ℝ from mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) f x v)) := by
    funext x
    change g.flat x (g.sharp x (mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) f x)) v = _
    rw [g.flat_sharp]
    rfl
  rw [he, massMetric_cov m hm Y q u hY] at h
  have hz : fderiv ℝ (fun _ : ConfigurationSpace N d => v) q = 0 :=
    (hasFDerivAt_const v q).fderiv
  simp only [Y, hz, zero_apply, map_zero, add_zero] at h
  rw [mfderiv_eq_fderiv] at h
  exact h.symm

/-- Affine rail equations have zero constraint curvature. -/
theorem massMetric_rail_hessian (i : Fin N) (a : Fin d) (offset : ℝ)
    (q u v : ConfigurationSpace N d) :
    (massMetric N d m hm).hessian (rail i a offset) q u v = 0 := by
  rw [massMetric_hessian]
  have he (x : ConfigurationSpace N d) :
      mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) (rail i a offset) x = coordinate i a := by
    rw [mfderiv_eq_fderiv]
    exact (rail_hasFDerivAt i a offset x).fderiv
  simp_rw [he]
  exact congrArg (fun L : ConfigurationSpace N d →L[ℝ] ℝ => L u)
    (hasFDerivAt_const (𝕜 := ℝ) (coordinate i a v) q).fderiv

/-- A squared-length rod equation has the relative-velocity inner product as Hessian. -/
theorem massMetric_rod_hessian (A : ConfigurationSpace N d →L[ℝ] Space d) (length : ℝ)
    (q u v : ConfigurationSpace N d) :
    (massMetric N d m hm).hessian (rod A length) q u v = inner ℝ (A u) (A v) := by
  rw [massMetric_hessian]
  have he : (fun x : ConfigurationSpace N d =>
      mfderiv (Configuration N d).model 𝓘(ℝ, ℝ) (rod A length) x v) =
      (innerSL ℝ (A v)).comp A := by
    funext x
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun x => Interaction.rod A length x) x v = _
    rw [(Interaction.rod_hasFDerivAt A length x).fderiv]
    change inner ℝ (A x) (A v) = inner ℝ (A v) (A x)
    rw [real_inner_comm]
  rw [he, ((innerSL ℝ (A v)).comp A).fderiv]
  change inner ℝ (A v) (A u) = inner ℝ (A u) (A v)
  rw [real_inner_comm]

end AOCM.Particles
