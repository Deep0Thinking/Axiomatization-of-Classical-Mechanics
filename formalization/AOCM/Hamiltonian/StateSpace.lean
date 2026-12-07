/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Cotangent
public import AOCM.Kinematics.BundleTopology
public import AOCM.Kinematics.StateManifold

/-!
# Cotangent bundles as state manifolds

The phase-state adapter retains the existing cotangent bundle and its charts.
It supplies the finite-dimensional manifold structure used by first-order
evolution, independently of any force or Lagrangian model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.ConfigurationManifold

/-- The cotangent bundle, regarded as a finite-dimensional state manifold. -/
def phaseStateSpace (Q : ConfigurationManifold) : StateManifold where
  ModelSpace := Q.PhaseModelSpace
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  finiteDimensional := inferInstance
  ChartSpace := ModelProd Q.ModelSpace Q.CotangentModelSpace
  chartTopology := inferInstance
  model := Q.cotangentModel
  boundaryless := inferInstance
  Carrier := Q.PhaseSpace
  topology := inferInstance
  chartedSpace := inferInstanceAs
    (ChartedSpace (ModelProd Q.ModelSpace Q.CotangentModelSpace) Q.PhaseSpace)
  smooth := inferInstance
  hausdorff := BundleTopology.t2Space_totalSpace
  secondCountable := BundleTopology.secondCountableTopology_totalSpace

/-- The phase-state adapter preserves the cotangent model. -/
theorem phaseStateSpace_model (Q : ConfigurationManifold) :
    Q.phaseStateSpace.model = Q.cotangentModel :=
  rfl

/-- The extended phase-state adapter preserves the existing time–phase model. -/
theorem phaseStateSpace_extendedModel (Q : ConfigurationManifold) :
    Q.phaseStateSpace.extendedModel = Q.extendedPhaseModel := rfl

end AOCM.ConfigurationManifold
