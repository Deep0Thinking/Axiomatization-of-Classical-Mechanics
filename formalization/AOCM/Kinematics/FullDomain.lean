/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.History

/-!
# Full evolution domains and constant histories
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.Examples

/-- The entire evolution space is an allowed domain. -/
def fullDomain (Q : ConfigurationManifold) : EvolutionDomain Q where
  openSet := ⊤
  nonempty := by
    obtain ⟨q⟩ := Q.nonempty
    exact ⟨Q.state 0 q 0, Set.mem_univ _⟩

/-- A stationary admissible history exists on every configuration manifold
when the full evolution domain is used. It is not asserted to be a motion
of an arbitrary prescribed law. -/
def stationaryHistory (Q : ConfigurationManifold) (I : TimeInterval) (q : Q.Carrier) :
    AdmissibleHistory (fullDomain Q) I where
  history := ContMDiffMap.const q
  admissible := fun _ => Set.mem_univ _

@[simp] theorem stationaryHistory_velocity (Q : ConfigurationManifold) (I : TimeInterval)
    (q : Q.Carrier) (t : I.Point) : (stationaryHistory Q I q).history.velocity t = 0 := by
  simp only [stationaryHistory, ConfigurationHistory.velocity, ContMDiffMap.coeFn_mk,
    ContMDiffMap.const, mfderiv_const]
  rfl

end AOCM.Examples

namespace AOCM.EvolutionDomain
variable {Q : ConfigurationManifold} (D : EvolutionDomain Q)

/-- The constant configuration history is admitted on any full domain. -/
def constantHistory (hfull : D.openSet = ⊤) (I : TimeInterval) (q : Q.Carrier) :
    AdmissibleHistory D I where
  history := ContMDiffMap.const q
  admissible := by
    intro t
    rw [hfull]
    exact Set.mem_univ _

end AOCM.EvolutionDomain
