module

public import AOCM.Kinematics.Configuration
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The circle as a configuration manifold
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.Examples

/-- A pendulum's configuration circle, using mathlib's genuine manifold atlas. -/
def circle : ConfigurationManifold where
  dim := 1
  Carrier := Circle
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  nonempty := inferInstance

end AOCM.Examples
