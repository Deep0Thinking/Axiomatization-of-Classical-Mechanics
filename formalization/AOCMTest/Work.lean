/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.WorkAccounting
public import AOCM.Evolution.Work

/-!
# Work-accounting regression contracts

The diagnostics are exported named results; general balance and cyclic bounds
are tested in WorkContracts and MechanicalWork.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

open AOCM

example :
    TimeInterval.all.integral (fun _ => (1 : ℝ))
      ⟨0, Set.mem_univ _⟩ ⟨1, Set.mem_univ _⟩ = 1 :=
  WorkCounterexamples.positive_output_work_with_equal_input.1
