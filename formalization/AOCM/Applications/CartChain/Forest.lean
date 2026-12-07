/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Geometry
public import AOCM.Applications.RodForest.Geometry

/-!
# The cart–pendulum geometry as a rod forest

The two roots are the carts, and the three child edges are 0–2, 2–3 and 3–4.
The generic forest equations are exactly the original seven equations, in the
same order. Existing manifolds and declarations are retained.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.CartChainBenchmark

/-- The physical two-cart chain, supplied to the general forest constructor. -/
def forestGeometry (b : ℝ) (length : Fin 3 → ℝ) (hl : ∀ j, 0 < length j) :
    RodForest.Geometry 2 3 where
  roots_pos := by decide
  parent := ![0, 2, 3]
  parent_lt j := by fin_cases j <;> decide
  length := length
  length_pos := hl
  offset := ![![0, 0], ![b, 0]]

/-- Every generic rod displacement agrees with the original chain displacement. -/
theorem forestGeometry_link (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) (j : Fin 3) :
    (forestGeometry b length hl).link j = link j := by
  fin_cases j <;> rfl

/-- The generic and original constraint maps coincide, including equation order. -/
theorem forestGeometry_equations (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) :
    (forestGeometry b length hl).equations = equations b length := by
  ext x a
  rw [equations_component]
  fin_cases a
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, finProdFinEquiv, RodForest.Geometry.scalar, RodForest.Geometry.transverse, forestGeometry,
      scalar, rail] using
      (forestGeometry b length hl).equations_component x (.inl (0, 0))
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, finProdFinEquiv, RodForest.Geometry.scalar, RodForest.Geometry.transverse, forestGeometry,
      scalar, rail] using
      (forestGeometry b length hl).equations_component x (.inl (0, 1))
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, finProdFinEquiv, RodForest.Geometry.scalar, RodForest.Geometry.transverse, forestGeometry,
      scalar, rail] using
      (forestGeometry b length hl).equations_component x (.inl (1, 0))
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, finProdFinEquiv, RodForest.Geometry.scalar, RodForest.Geometry.transverse, forestGeometry,
      scalar, rail] using
      (forestGeometry b length hl).equations_component x (.inl (1, 1))
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, RodForest.Geometry.scalar, forestGeometry_link, scalar, rod, forestGeometry, RodForest.Geometry.link, Particles.separation, link, pos] using
      (forestGeometry b length hl).equations_component x (.inr 0)
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, RodForest.Geometry.scalar, forestGeometry_link, scalar, rod, forestGeometry, RodForest.Geometry.link, Particles.separation, link, pos] using
      (forestGeometry b length hl).equations_component x (.inr 1)
  · simpa [RodForest.Geometry.indexEquiv, finSumFinEquiv, RodForest.Geometry.scalar, forestGeometry_link, scalar, rod, forestGeometry, RodForest.Geometry.link, Particles.separation, link, pos] using
      (forestGeometry b length hl).equations_component x (.inr 2)

/-- The existing hanging point supplies the general constructor's compatibility witness. -/
theorem forestGeometry_restingPosition (b : ℝ) (length : Fin 3 → ℝ)
    (hl : ∀ j, 0 < length j) :
    (forestGeometry b length hl).equations (restingPosition b length) = 0 := by
  rw [forestGeometry_equations]
  exact restingPosition_equations b length

end AOCM.CartChainBenchmark
