/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# State manifolds

`StateManifold` records finite-dimensional smooth state geometry without selecting
a configuration projection, velocity interpretation, or symplectic structure.
The chart model is retained explicitly, so product and bundle state spaces do not
require a change of coordinates to a chosen Euclidean model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

universe u

/-- A finite-dimensional smooth Hausdorff, second-countable manifold without boundary.
Nonemptiness is imposed on an admitted evolution domain, rather than on this geometry. -/
structure StateManifold where
  ModelSpace : Type
  normedAddCommGroup : NormedAddCommGroup ModelSpace
  normedSpace : NormedSpace ℝ ModelSpace
  finiteDimensional : FiniteDimensional ℝ ModelSpace
  ChartSpace : Type
  chartTopology : TopologicalSpace ChartSpace
  model : ModelWithCorners ℝ ModelSpace ChartSpace
  boundaryless : model.Boundaryless
  Carrier : Type u
  topology : TopologicalSpace Carrier
  chartedSpace : ChartedSpace ChartSpace Carrier
  smooth : IsManifold model ∞ Carrier
  hausdorff : T2Space Carrier
  secondCountable : SecondCountableTopology Carrier

attribute [instance] StateManifold.normedAddCommGroup StateManifold.normedSpace
  StateManifold.finiteDimensional StateManifold.topology StateManifold.chartedSpace
  StateManifold.smooth StateManifold.hausdorff StateManifold.secondCountable
  StateManifold.chartTopology StateManifold.boundaryless

namespace StateManifold

/-- Time together with a state. -/
abbrev ExtendedSpace (S : StateManifold) := ℝ × S.Carrier

/-- The product manifold model for time and state. -/
abbrev extendedModel (S : StateManifold) := 𝓘(ℝ, ℝ).prod S.model

end StateManifold

end AOCM
