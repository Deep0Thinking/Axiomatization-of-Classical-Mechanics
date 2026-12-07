/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Basic
public import AOCM.Models.CartesianLagrangian

/-!
# Shared notation for the manuscript's variational examples

The original coordinate observations are retained unchanged. Linear coordinate
evaluations support the derivative calculations in the separate examples.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples

def position (n : ℕ) (z : (Cartesian.domain n).Point) : Cartesian.Space n := z.val.2.proj
def velocity (n : ℕ) (z : (Cartesian.domain n).Point) : Cartesian.Space n := z.val.2.snd

def oscillatorEnergy (m k : ℝ) (z : (Cartesian.domain 1).Point) : ℝ :=
  m / 2 * (velocity 1 z 0)^2 + k / 2 * (position 1 z 0)^2

def phasePosition (ζ : (Cartesian.configuration 1).PhaseSpace) : ℝ :=
  (show Cartesian.Space 1 from ζ.proj) 0

def phaseMomentum (ζ : (Cartesian.configuration 1).PhaseSpace) : ℝ :=
  ζ.snd (show (Cartesian.configuration 1).Velocity ζ.proj from EuclideanSpace.single (0 : Fin 1) 1)

/-- Evaluation of a Cartesian coordinate as a continuous linear map. -/
def evaluation {n : ℕ} (i : Fin n) : Cartesian.Space n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

/-- The position coordinate viewed as a linear functional on a full coordinate state. -/
def positionEvaluation {n : ℕ} (i : Fin n) : Coordinates.State (Cartesian.Space n) →L[ℝ] ℝ :=
  (evaluation i).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

end AOCM.VariationalExamples
