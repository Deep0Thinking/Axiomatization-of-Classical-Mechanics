/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Cotangent types and mass metrics

The cotangent bundle is the actual Hom bundle from TQ to the trivial real line.
The metric is supplied independently of the dynamics and of a connection.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

namespace ConfigurationManifold

/-- A covector is a continuous linear functional on the specified tangent fiber. -/
abbrev Covector (Q : ConfigurationManifold) (q : Q.Carrier) := Q.Velocity q →L[ℝ] ℝ

abbrev CotangentModelSpace (Q : ConfigurationManifold) := Q.ModelSpace →L[ℝ] ℝ

/-- The Hom bundle supplies both the topology and the smooth cotangent charts. -/
abbrev CotangentBundle (Q : ConfigurationManifold) :=
  Bundle.TotalSpace Q.CotangentModelSpace Q.Covector

abbrev cotangentModel (Q : ConfigurationManifold) := Q.model.prod 𝓘(ℝ, Q.CotangentModelSpace)

instance velocityFiniteDimensional (Q : ConfigurationManifold) (q : Q.Carrier) :
    FiniteDimensional ℝ (Q.Velocity q) :=
  VectorBundle.finiteDimensional ℝ Q.ModelSpace (TangentSpace Q.model) q

instance covectorFiniteDimensional (Q : ConfigurationManifold) (q : Q.Carrier) :
    FiniteDimensional ℝ (Q.Covector q) :=
  VectorBundle.finiteDimensional ℝ Q.CotangentModelSpace Q.Covector q

instance velocityT2 (Q : ConfigurationManifold) (q : Q.Carrier) : T2Space (Q.Velocity q) :=
  (VectorBundle.continuousLinearEquivAt ℝ Q.ModelSpace (TangentSpace Q.model) q).symm.toHomeomorph.t2Space

end ConfigurationManifold

/-- Mass metric: a smooth, symmetric, positive-definite bilinear field on TQ. -/
structure MassMetric (Q : ConfigurationManifold) where
  form : (q : Q.Carrier) → Q.Velocity q →L[ℝ] Q.Covector q
  symmetric : ∀ q v w, form q v w = form q w v
  positive : ∀ q v, v ≠ 0 → 0 < form q v v
  regular : ContMDiff Q.model
    (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.CotangentModelSpace)) ∞
    (fun q => (⟨q, form q⟩ : Bundle.TotalSpace
      (Q.ModelSpace →L[ℝ] Q.CotangentModelSpace) (fun q => Q.Velocity q →L[ℝ] Q.Covector q)))

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q)

omit g in
/-- A standard mathlib smooth Riemannian metric supplies exactly the mass-metric data. -/
def ofRiemannianMetric
    (g : Bundle.ContMDiffRiemannianMetric Q.model ∞ Q.ModelSpace
      (TangentSpace Q.model : Q.Carrier → Type _)) :
    MassMetric Q where
  form := g.inner
  symmetric := g.symm
  positive := g.pos
  regular := g.contMDiff

/-- Lowering an index uses the supplied mass metric, not a chart's inner product. -/
def flat (q : Q.Carrier) : Q.Velocity q →L[ℝ] Q.Covector q := g.form q

@[simp] theorem flat_apply (q : Q.Carrier) (v w : Q.Velocity q) :
    g.flat q v w = g.form q v w := rfl

theorem nonnegative (q : Q.Carrier) (v : Q.Velocity q) : 0 ≤ g.form q v v := by
  by_cases h : v = 0
  · simp [h]
  · exact le_of_lt (g.positive q v h)

theorem self_eq_zero_iff (q : Q.Carrier) (v : Q.Velocity q) :
    g.form q v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (ne_of_gt (g.positive q v hv)) h
  · rintro rfl
    simp

theorem flat_injective (q : Q.Carrier) : Function.Injective (g.flat q) := by
  apply (g.flat q).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  apply (g.self_eq_zero_iff q v).mp
  exact congrArg (fun f : Q.Covector q => f v) hv

/-- Finite dimension and positive definiteness make index lowering bijective. -/
theorem flat_bijective (q : Q.Carrier) : Function.Bijective (g.flat q) := by
  have hd : Module.finrank ℝ (Q.Velocity q) = Module.finrank ℝ (Q.Covector q) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (Q.Velocity q →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Q.Covector q).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨g.flat_injective q,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (g.flat_injective q)⟩

/-- The inverse is constructed from the proved bijectivity, not supplied as data. -/
def flatEquiv (q : Q.Carrier) : Q.Velocity q ≃L[ℝ] Q.Covector q :=
  (LinearEquiv.ofBijective (g.flat q).toLinearMap (g.flat_bijective q)).toContinuousLinearEquiv

@[simp] theorem flatEquiv_apply (q : Q.Carrier) (v : Q.Velocity q) :
    g.flatEquiv q v = g.flat q v := rfl

/-- Raising an index is the inverse of the mass metric's index-lowering map. -/
def sharp (q : Q.Carrier) : Q.Covector q →L[ℝ] Q.Velocity q := (g.flatEquiv q).symm

@[simp] theorem sharp_flat (q : Q.Carrier) (v : Q.Velocity q) :
    g.sharp q (g.flat q v) = v := (g.flatEquiv q).symm_apply_apply v

@[simp] theorem flat_sharp (q : Q.Carrier) (f : Q.Covector q) :
    g.flat q (g.sharp q f) = f := (g.flatEquiv q).apply_symm_apply f

/-- Pointwise Newton equations may be written with either index lowered or raised. -/
theorem flat_eq_iff (q : Q.Carrier) (a : Q.Velocity q) (f : Q.Covector q) :
    g.flat q a = f ↔ a = g.sharp q f := by
  constructor
  · intro h
    rw [← h, g.sharp_flat]
  · rintro rfl
    exact g.flat_sharp q f

end MassMetric

end AOCM
