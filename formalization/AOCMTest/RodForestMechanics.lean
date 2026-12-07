/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.RodForest.BranchedMechanics

/-!
# Branched mechanics interface contracts

The supplied component data construct initial states and exact forced histories.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest.RodForestMechanics
open AOCM AOCM.RodForest.BranchedMechanics

/-- Compatible ambient rest data lift uniquely without choosing any dynamical field. -/
example : ∃! z : system.domain.Point,
    system.domain.time z = 0 ∧ system.position z = seed ∧ system.velocity z = 0 :=
  system.existsUnique_initialState 0 seed 0 seed_constraint seed_admitted (map_zero _)

/-- The full driven and damped system also has the proved forced variational description. -/
example {I : TimeInterval} (γ : AdmissibleHistory system.domain I) :
    system.mechanicalModel.IsIdealMotion γ ↔
      system.lagrangian.SatisfiesLagrangeDAlembert system.residual γ :=
  system.ideal_iff_lagrangeDAlembert γ


end AOCMTest.RodForestMechanics
