/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Equilibrium
public import AOCM.Energy.PotentialDomain
public import AOCM.Kinematics.RestHistory

/-!
# Equilibrium on admitted time intervals

Rest on an interval is distinct from equilibrium for all real times. Admission
is explicit. A single-time force test requires constancy of the rest force;
it does not require velocity-dependent damping to be absent away from rest.

## Usage and hypotheses

Rest must be admitted by the domain. `D.restStateAt` and `D.restHistory`
record this admission. `C.IsEquilibriumOn I q` is an admitted constant ideal
motion on `I`; `C.IsEquilibrium q` requires all real times.

`equilibriumOn_iff_virtualWork` and `equilibriumOn_iff_force` check every
admitted time. Their single-time criteria require constancy of the relevant
rest force. `equilibriumOn_iff_potentialCritical` additionally requires the
residual covector to vanish at rest. Zero residual power at rest is insufficient.

`B.configurationSlice t` may be empty; a witness supplies
`B.sliceConfiguration` and `U.slice t hne`.
At a critical point, `slice_minimum_test` gives the usual second-variation
criteria. Under `dU = ∑ λₐ dfₐ`, `i.second_variationOn` uses the Hessian of
the augmented potential `U − ∑ λₐ fₐ`, restricted to tangent displacements.
The Hessian of `U` alone would omit the constraint term.

These results establish equilibrium and potential-variation criteria, without
asserting stability or attraction. See
`AOCM.Applications.CartChain.Reduction`.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Rest-state projections retain the same dependent configuration fiber.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)

/-- An admitted constant ideal motion on the stated interval. -/
def IsEquilibriumOn (I : TimeInterval) (q : C.configuration.Carrier) : Prop :=
  ∃ γ : AdmissibleHistory C.domain I, (∀ t, γ.history t = q) ∧ C.IsIdealMotion γ

omit [Fact (1 ≤ n)] in
/-- The original equilibrium definition is exactly the all-real-time case. -/
@[simp] theorem isEquilibriumOn_all (q : C.configuration.Carrier) :
    C.IsEquilibriumOn TimeInterval.all q ↔ C.IsEquilibrium q := Iff.rfl

/-- On an admitted rest history, equilibrium means zero virtual work at every time. -/
theorem equilibriumOn_iff_virtualWork (I : TimeInterval) (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet) :
    C.IsEquilibriumOn I q ↔ ∀ t : I.Point,
      C.constraint.IsIdealReaction q (C.applied (C.domain.restStateAt t.val q (h t))) := by
  let δ := C.domain.restHistory I q h
  have he : C.IsEquilibriumOn I q ↔ C.IsIdealMotion δ := by
    constructor
    · rintro ⟨γ, hγ, hi⟩
      have hγδ : γ = δ := AdmissibleHistory.ext (fun t => hγ t)
      exact hγδ ▸ hi
    · exact fun hi => ⟨δ, (fun _ => rfl), hi⟩
  rw [he, C.constant_ideal_iff δ q (fun _ => rfl)]
  apply forall_congr'
  intro t
  change C.constraint.IsIdealReaction q (C.applied (δ.stateHistory t)) ↔ _
  rw [EvolutionDomain.restHistory_stateHistory]

/-- The intrinsic force must vanish at every admitted rest time. -/
theorem equilibriumOn_iff_force (I : TimeInterval) (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet) :
    C.IsEquilibriumOn I q ↔ ∀ t : I.Point,
      C.inducedForce.toFun (C.domain.restStateAt t.val q (h t)) = 0 :=
  C.equilibriumOn_iff_virtualWork I q h

/-- A single-time test is valid when the applied rest force is constant on the interval. -/
theorem equilibriumOn_iff_virtualWork_at (I : TimeInterval) (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet)
    (t₀ : I.Point)
    (ht : ∀ t : I.Point, C.applied (C.domain.restStateAt t.val q (h t)) =
      C.applied (C.domain.restStateAt t₀.val q (h t₀))) :
    C.IsEquilibriumOn I q ↔ C.constraint.IsIdealReaction q
      (C.applied (C.domain.restStateAt t₀.val q (h t₀))) := by
  rw [C.equilibriumOn_iff_virtualWork I q h]
  constructor
  · exact fun hq => hq t₀
  · intro hq t
    rw [ht t]
    exact hq

/-- Time independence supplies the rest-force hypothesis without requiring a full domain. -/
theorem equilibriumOn_iff_virtualWork_of_timeIndependent (I : TimeInterval)
    (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet)
    (t₀ : I.Point) (ht : C.TimeIndependent) :
    C.IsEquilibriumOn I q ↔ C.constraint.IsIdealReaction q
      (C.applied (C.domain.restStateAt t₀.val q (h t₀))) :=
  C.equilibriumOn_iff_virtualWork_at I q h t₀
    (fun t => ht t.val t₀.val q 0 (h t) (h t₀))

/-- A potential plus a residual vanishing at rest gives criticality at each admitted time.
The residual may be nonzero at moving states, as for viscous damping. -/
theorem equilibriumOn_iff_potentialCritical (V : PotentialDecompositionOn C.inducedForce)
    (I : TimeInterval) (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet)
    (hr : ∀ t : I.Point, V.residual.toFun (C.domain.restStateAt t.val q (h t)) = 0) :
    C.IsEquilibriumOn I q ↔ ∀ t : I.Point,
      V.potential.configurationDifferential t.val q = 0 := by
  rw [C.equilibriumOn_iff_force I q h]
  apply forall_congr'
  intro t
  rw [V.equation, hr t, add_zero]
  exact neg_eq_zero

/-- Testing a single potential differential requires its constancy along the rest history. -/
theorem equilibriumOn_iff_potentialCritical_at
    (V : PotentialDecompositionOn C.inducedForce) (I : TimeInterval)
    (q : C.configuration.Carrier)
    (h : ∀ t : I.Point, C.configuration.state t.val q 0 ∈ C.domain.openSet)
    (hr : ∀ t : I.Point, V.residual.toFun (C.domain.restStateAt t.val q (h t)) = 0)
    (t₀ : I.Point)
    (ht : ∀ t : I.Point, V.potential.configurationDifferential t.val q =
      V.potential.configurationDifferential t₀.val q) :
    C.IsEquilibriumOn I q ↔ V.potential.configurationDifferential t₀.val q = 0 := by
  rw [C.equilibriumOn_iff_potentialCritical V I q h hr]
  constructor
  · exact fun hq => hq t₀
  · intro hq t
    rw [ht t]
    exact hq

end AOCM.HolonomicNewtonianModel
