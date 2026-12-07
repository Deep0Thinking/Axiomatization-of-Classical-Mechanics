/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Reference connections

The reference connection uses mathlib's actual Koszul connection and torsion tensor.
No metric compatibility or existence of a particular connection is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

/-- A tangent vector field, without an implicit regularity restriction. -/
abbrev VectorField (Q : ConfigurationManifold) := (q : Q.Carrier) → Q.Velocity q

/-- Reference connection: a smooth torsion-free affine connection on TQ. -/
structure ReferenceConnection (Q : ConfigurationManifold) where
  cov : CovariantDerivative Q.model Q.ModelSpace (TangentSpace Q.model : Q.Carrier → Type _)
  regular : CovariantDerivative.ContMDiffCovariantDerivative cov ∞
  torsion_free : cov.torsion = 0

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)

/-- Standard argument order: derivative of Y in direction X. -/
def apply (X Y : VectorField Q) (q : Q.Carrier) : Q.Velocity q := conn.cov Y q (X q)

theorem add_left (X X' Y : VectorField Q) : conn.apply (X + X') Y = conn.apply X Y + conn.apply X' Y := by
  funext q
  exact map_add (conn.cov Y q) (X q) (X' q)

theorem smul_left (f : Q.Carrier → ℝ) (X Y : VectorField Q) :
    conn.apply (f • X) Y = f • conn.apply X Y := by
  funext q
  exact map_smul (conn.cov Y q) (f q) (X q)

theorem add_right (X Y Z : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, Y q⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, Z q⟩ : Q.KinematicState)) q) :
    conn.apply X (Y + Z) q = conn.apply X Y q + conn.apply X Z q := by
  exact congrArg (fun L => L (X q)) (conn.cov.isCovariantDerivativeOnUniv.add hY hZ)

set_option backward.isDefEq.respectTransparency false in
theorem leibniz (X Y : VectorField Q) (f : Q.Carrier → ℝ) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, Y q⟩ : Q.KinematicState)) q)
    (hf : MDifferentiableAt Q.model 𝓘(ℝ, ℝ) f q) :
    conn.apply X (f • Y) q = f q • conn.apply X Y q +
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f q (X q)) • Y q := by
  exact congrArg (fun L => L (X q)) (conn.cov.isCovariantDerivativeOnUniv.leibniz hY hf)

theorem torsion_identity (X Y : VectorField Q) (q : Q.Carrier)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, X q⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, Y q⟩ : Q.KinematicState)) q) :
    conn.apply X Y q - conn.apply Y X q = _root_.VectorField.mlieBracket Q.model X Y q :=
  conn.cov.torsion_eq_zero_iff.mp conn.torsion_free hX hY

/-- The operation on smooth vector fields has the smoothness required in the paper. -/
theorem apply_smooth (X Y : VectorField Q)
    (hX : ContMDiff Q.model Q.model.tangent ∞ (fun q => (⟨q, X q⟩ : Q.KinematicState)))
    (hY : ContMDiff Q.model Q.model.tangent ∞ (fun q => (⟨q, Y q⟩ : Q.KinematicState))) :
    ContMDiff Q.model Q.model.tangent ∞
      (fun q => (⟨q, conn.apply X Y q⟩ : Q.KinematicState)) := by
  have h := conn.regular.contMDiff.contMDiff (σ := Y) (by simpa using hY.contMDiffOn)
  exact (contMDiffOn_univ.mp h).clm_bundle_apply hX

/-- The difference conn'−conn is a genuine bilinear tensor. As in mathlib,
the differentiated vector is the first argument and the direction is second. -/
def difference (conn' : ReferenceConnection Q) (q : Q.Carrier) :
    Q.Velocity q →L[ℝ] Q.Velocity q →L[ℝ] Q.Velocity q :=
  conn'.cov.difference conn.cov q

theorem difference_apply (conn' : ReferenceConnection Q) (X Y : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun q => (⟨q, Y q⟩ : Q.KinematicState)) q) :
    conn.difference conn' q (Y q) (X q) = conn'.apply X Y q - conn.apply X Y q := by
  exact congrArg (fun L => L (X q))
    (conn'.cov.isCovariantDerivativeOnUniv.difference_apply conn.cov.isCovariantDerivativeOnUniv
      (by trivial) hY)

/-- Torsion-freeness makes the difference tensor symmetric. -/
theorem difference_symmetric (conn' : ReferenceConnection Q) (q : Q.Carrier)
    (u v : Q.Velocity q) : conn.difference conn' q u v = conn.difference conn' q v u := by
  let X := FiberBundle.extend Q.ModelSpace u
  let Y := FiberBundle.extend Q.ModelSpace v
  have hX := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u
  have hY := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace v
  have h := conn.torsion_identity X Y q hX hY
  have h' := conn'.torsion_identity X Y q hX hY
  have hd := conn.difference_apply conn' Y X q hX
  have hd' := conn.difference_apply conn' X Y q hY
  simp only [X, Y, FiberBundle.extend_apply_self] at hd hd'
  rw [hd, hd']
  linear_combination (norm := module) h - h'

end ReferenceConnection

end AOCM
