/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.EvolutionModel
public import AOCM.Evolution.MotionSpecification

/-!
# Native history adapters

This module adapts an admitted configuration history and its fixed mechanical
principle to the internal `MotionSpecification` interface. The actual
time-position-velocity lift retains the history; the principle selects the
permitted motions without adding an independent motion family to a model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

universe u

namespace AdmissibleHistory

variable {Q : ConfigurationManifold.{u}} {D : EvolutionDomain Q}

/-- The actual time-position-velocity lift determines an admitted configuration history. -/
theorem evolutionHistory_injective (I : TimeInterval) :
    Function.Injective (evolutionHistory (D := D) (I := I)) := by
  intro γ δ h
  apply AdmissibleHistory.ext
  intro t
  exact congrArg D.configuration (congrArg (fun f => f t) h)

/-- A native law for admitted configuration histories, with its actual tangent-state lift. -/
def motionSpecification (law : {I : TimeInterval} → AdmissibleHistory D I → Prop) :
    MotionSpecification Q.tangentStateSpace D.toStateDomain where
  History := AdmissibleHistory D
  law := law
  lift := evolutionHistory
  lift_time := fun γ => γ.stateHistory_time
  lift_injective := evolutionHistory_injective

end AdmissibleHistory

end AOCM
