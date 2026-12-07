/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.FullDomain

/-!
# Rest histories on admitted domains

A zero velocity is a tangent vector, but the corresponding state need not
belong to the evolution domain. These constructors require that membership.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.EvolutionDomain
variable {Q : ConfigurationManifold} (D : EvolutionDomain Q)

/-- A rest state at a specified admitted time and configuration. -/
def restStateAt (t : ℝ) (q : Q.Carrier) (h : Q.state t q 0 ∈ D.openSet) : D.Point :=
  ⟨Q.state t q 0, h⟩

/-- A constant history on an interval whose rest states are all admitted. -/
def restHistory (I : TimeInterval) (q : Q.Carrier)
    (h : ∀ t : I.Point, Q.state t.val q 0 ∈ D.openSet) : AdmissibleHistory D I where
  history := ContMDiffMap.const q
  admissible := by
    intro t
    change Q.state t.val q
      (ConfigurationHistory.velocity (ContMDiffMap.const q : ConfigurationHistory Q I) t) ∈ _
    rw [ConfigurationHistory.velocity_eq_zero_of_constant _ q (fun _ => rfl) t]
    exact h t

/-- The lifted history is the admitted zero-velocity state at each time. -/
@[simp] theorem restHistory_stateHistory (I : TimeInterval) (q : Q.Carrier)
    (h : ∀ t : I.Point, Q.state t.val q 0 ∈ D.openSet) (t : I.Point) :
    (D.restHistory I q h).stateHistory t = D.restStateAt t.val q (h t) := by
  apply Subtype.ext
  change Q.state t.val q ((D.restHistory I q h).history.velocity t) = _
  rw [(D.restHistory I q h).history.velocity_eq_zero_of_constant q (fun _ => rfl) t]
  rfl

end AOCM.EvolutionDomain
