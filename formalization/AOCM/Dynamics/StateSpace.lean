/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.BundleTopology
public import AOCM.Kinematics.Configuration
public import AOCM.Kinematics.StateManifold

/-!
# Tangent bundles as state manifolds

The tangent-state adapter retains the existing carrier, topology, and bundle
charts. It supplies the common state manifold while keeping the chosen
configuration geometry available for the second-order hypothesis.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.ConfigurationManifold

/-- The position–velocity bundle, regarded as a finite-dimensional state manifold. -/
abbrev tangentStateSpace (Q : ConfigurationManifold) : StateManifold where
  ModelSpace := Q.ModelSpace × Q.ModelSpace
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  ChartSpace := ModelProd Q.ModelSpace Q.ModelSpace
  chartTopology := inferInstance
  model := Q.model.tangent
  boundaryless := inferInstance
  Carrier := Q.KinematicState
  topology := inferInstance
  chartedSpace := inferInstanceAs
    (ChartedSpace (ModelProd Q.ModelSpace Q.ModelSpace) Q.KinematicState)
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := BundleTopology.secondCountableTopology_totalSpace

/-- The state adapter retains the existing tangent model. -/
theorem tangentStateSpace_model (Q : ConfigurationManifold) :
    Q.tangentStateSpace.model = Q.model.tangent := rfl

/-- The extended adapter preserves the mechanical evolution-space model. -/
theorem tangentStateSpace_extendedModel (Q : ConfigurationManifold) :
    Q.tangentStateSpace.extendedModel = Q.evolutionModel := rfl

end AOCM.ConfigurationManifold
