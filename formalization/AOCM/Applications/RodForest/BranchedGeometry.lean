/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.Geometry

/-!
# A branched, collinear rod forest

The two children of the root lie on opposite sides; one child has its own
child. This is not a chain. All rods are collinear, but the five combined
constraints remain independent and define a seven-dimensional manifold.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace AOCM.RodForest.BranchedGeometry
open AOCM AOCM.RodForest

def geometry : Geometry 1 3 where
  roots_pos := by decide
  parent := ![0, 0, 1]
  parent_lt := by intro j; fin_cases j <;> decide
  length := fun _ => 1
  length_pos := by intro j; norm_num
  offset := fun _ _ => 0

def down : V := EuclideanSpace.single 2 (-1)

def position : E 1 3 :=
  Particles.assemble 4 3 ![0, down, -down, down + down]

theorem compatible : geometry.equations position = 0 := by
  rw [geometry.equations_eq_zero_iff]
  constructor
  · intro i a
    fin_cases i
    fin_cases a <;>
      simp [position, geometry, Geometry.transverse, Particles.coordinate]
  · intro j
    fin_cases j <;>
      simp [Geometry.link, geometry, position, down]

theorem configuration_dim : (geometry.configuration position compatible).dim = 7 := by
  simp

theorem equations_surjective : Function.Surjective
    (mfderiv 𝓘(ℝ, E 1 3) 𝓘(ℝ, CSpace 1 3) geometry.equations position) :=
  geometry.equations_regular position compatible

theorem position_lifts : ∃ q, (geometry.constraint position compatible).toFun q = position :=
  geometry.exists_configuration_of_equations position compatible position compatible

/-- No-rod systems of independently supported carts are included. -/
def carts : Geometry 2 0 where
  roots_pos := by decide
  parent := Fin.elim0
  parent_lt := by intro j; exact Fin.elim0 j
  length := Fin.elim0
  length_pos := by intro j; exact Fin.elim0 j
  offset := fun i a => if i = 1 ∧ a = 0 then 2 else 0

def cartsPosition : E 2 0 :=
  Particles.assemble 2 3 ![0, EuclideanSpace.single 1 2]

theorem cartsCompatible : carts.equations cartsPosition = 0 := by
  rw [carts.equations_eq_zero_iff]
  constructor
  · intro i a
    fin_cases i <;> fin_cases a <;>
      simp [cartsPosition, carts, Geometry.transverse, Particles.coordinate]
  · intro j
    exact Fin.elim0 j

theorem carts_configuration_dim : (carts.configuration cartsPosition cartsCompatible).dim = 2 := by
  simp

end AOCM.RodForest.BranchedGeometry
