/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.BranchedGeometry

/-!
# Branched forest interface contracts

The exported collinear and zero-rod constructions exercise both supported geometries.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest.RodForest
open AOCM AOCM.RodForest AOCM.RodForest.BranchedGeometry

example : (geometry.configuration position compatible).dim = 7 := configuration_dim

example : Function.Surjective
    (mfderiv 𝓘(ℝ, E 1 3) 𝓘(ℝ, CSpace 1 3) geometry.equations position) :=
  geometry.equations_regular position compatible

example : (carts.configuration cartsPosition cartsCompatible).dim = 2 := carts_configuration_dim

end AOCMTest.RodForest
