/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Local smoothness of the supplied connection

Smoothness of a connection is given on globally smooth fields in mathlib.
Smooth cutoffs and locality recover the corresponding statement on open sets.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM

variable {Q : ConfigurationManifold}

/-- A locally smooth field agrees near an interior point with a globally smooth field. -/
theorem exists_smooth_field_agree_near (Y : VectorField Q) (s : Set Q.Carrier)
    (hs : IsOpen s)
    (hY : ContMDiffOn Q.model Q.model.tangent ∞
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) s) (q : Q.Carrier) (hq : q ∈ s) :
    ∃ Z : VectorField Q,
      ContMDiff Q.model Q.model.tangent ∞ (fun x => (⟨x, Z x⟩ : Q.KinematicState)) ∧
      Z =ᶠ[𝓝 q] Y := by
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := Q.model) q).mem_iff.mp
    (hs.mem_nhds hq)
  refine ⟨(f : Q.Carrier → ℝ) • Y,
    f.contMDiff.contMDiffOn.smul_section_of_tsupport hs hf hY, ?_⟩
  filter_upwards [f.eventuallyEq_one] with x hx
  change f x • Y x = Y x
  rw [hx]
  exact one_smul ℝ (Y x)

namespace ReferenceConnection

variable (conn : ReferenceConnection Q)

/-- The connection sends a field smooth on an open set to a smooth local Hom section. -/
theorem cov_contMDiffOn (Y : VectorField Q) (s : Set Q.Carrier) (hs : IsOpen s)
    (hY : ContMDiffOn Q.model Q.model.tangent ∞
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) s) :
    ContMDiffOn Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.ModelSpace)) ∞
      (fun x => (⟨x, conn.cov Y x⟩ : Bundle.TotalSpace (Q.ModelSpace →L[ℝ] Q.ModelSpace)
        (fun x => Q.Velocity x →L[ℝ] Q.Velocity x))) s := by
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  obtain ⟨Z, hZ, he⟩ := exists_smooth_field_agree_near Y s hs hY q hq
  have hz := conn.regular.contMDiff.contMDiff (σ := Z) (by simpa using hZ.contMDiffOn)
  apply (contMDiffOn_univ.mp hz q).congr_of_eventuallyEq
  filter_upwards [he.eventually_nhds, hs.mem_nhds hq] with x hx hxs
  apply congrArg (fun L => (⟨x, L⟩ : Bundle.TotalSpace (Q.ModelSpace →L[ℝ] Q.ModelSpace)
    (fun x => Q.Velocity x →L[ℝ] Q.Velocity x)))
  exact conn.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY x hxs).contMDiffAt (hs.mem_nhds hxs) |>.mdifferentiableAt (by simp))
    (hZ.mdifferentiable (by simp) x) (by simp)
    (Filter.EventuallyEq.symm (show Z =ᶠ[𝓝 x] Y from hx))

/-- The usual local operation on smooth vector fields needs no global extension hypothesis. -/
theorem apply_contMDiffOn (X Y : VectorField Q) (s : Set Q.Carrier) (hs : IsOpen s)
    (hX : ContMDiffOn Q.model Q.model.tangent ∞
      (fun x => (⟨x, X x⟩ : Q.KinematicState)) s)
    (hY : ContMDiffOn Q.model Q.model.tangent ∞
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) s) :
    ContMDiffOn Q.model Q.model.tangent ∞
      (fun x => (⟨x, conn.apply X Y x⟩ : Q.KinematicState)) s :=
  (conn.cov_contMDiffOn Y s hs hY).clm_bundle_apply hX

end ReferenceConnection

end AOCM
