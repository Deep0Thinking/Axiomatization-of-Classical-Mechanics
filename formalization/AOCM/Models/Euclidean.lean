/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration

/-!
# Euclidean configuration manifolds
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.Examples

/-- Cartesian configurations are one instance of the manifold definition. -/
def cartesian (n : ℕ) : ConfigurationManifold where
  dim := n
  Carrier := EuclideanSpace ℝ (Fin n)
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  nonempty := inferInstance

end AOCM.Examples
