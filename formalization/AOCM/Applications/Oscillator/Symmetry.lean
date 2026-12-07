/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Oscillator.Noether

/-!
# Rotational and broken translational symmetry

The rotation generator varies with position. A nonzero spring potential
breaks translation symmetry, exhibiting the content of Noether invariance.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.NoetherOscillator

/-- The rotational test is not a renamed cyclic-coordinate generator. -/
theorem rotationField_nonconstant : NoetherOscillator.rotationField
    (EuclideanSpace.single 0 1 : Space) ≠
    NoetherOscillator.rotationField (0 : Space) := by
  intro h
  have he := congrArg (fun q : Space => q 1) h
  norm_num [NoetherOscillator.rotationField, NoetherOscillator.rotation_one] at he
/-- A spring breaks translation symmetry: the invariance hypothesis has content. -/
theorem spring_breaks_translation_symmetry : ∃ z : NoetherOscillator.domain.Point,
    (NoetherOscillator.lagrangian 1 1).noetherVariation
      (NoetherOscillator.translationField (EuclideanSpace.single 0 1))
      (Cartesian.chart 2) z ≠ 0 := by
  let u : Space := EuclideanSpace.single 0 1
  let z : NoetherOscillator.domain.Point :=
    ⟨NoetherOscillator.configuration.state 0 u
      (show NoetherOscillator.configuration.Velocity u from
        (0 : Space)), Set.mem_univ _⟩
  refine ⟨z, ?_⟩
  have h : (NoetherOscillator.lagrangian 1 1).noetherVariation
      (NoetherOscillator.translationField u) (Cartesian.chart 2) z = -1 := by
    simp only [Lagrangian.noetherVariation, NoetherOscillator.lagrangian,
      Cartesian.lagrangian_inChart, NoetherOscillator.translationField_inChart,
      Cartesian.stateChart_apply]
    change fderiv ℝ (NoetherOscillator.formula 1 1) (0, (u, 0))
      (0, (u, fderiv ℝ (fun _ : Space => u) u 0)) = -1
    rw [fderiv_const_apply, NoetherOscillator.formula_fderiv]
    simp [u]
  rw [h]
  norm_num

end AOCM.NoetherOscillator
