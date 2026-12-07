/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Particles.Identification
public import AOCM.Particles.CenterOfMass

/-!
# Contracts for the obstruction to internal propulsion

The first contract starts with individual Newton equations and the explicit
mass-weighted position. The second applies the result to an existing dissipative
pair, allowing opposite nonzero particle velocities and decreasing relative kinetic energy.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.CenterOfMass
open AOCM AOCM.Particles

/-- Only the total external force along the observed motion must vanish. -/
example {N d : ℕ} (P : Model N d) (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hNewton : ∀ t i, P.mass i • component N d i
      (IntervalCoordinates.acceleration γ.history t) = P.force i (γ.stateHistory t))
    (hext : ∀ t, ∑ i, F.external i (γ.stateHistory t) = 0)
    (s : I.Point) (hp : ∑ i, P.mass i • P.velocity i (γ.stateHistory s) = 0)
    (t : I.Point) :
    (∑ i, P.mass i)⁻¹ • (∑ i, P.mass i • component N d i (γ.history t)) =
      (∑ i, P.mass i)⁻¹ • (∑ i, P.mass i • component N d i (γ.history s)) := by
  have h := P.centerOfMass_constant_of_initial_momentum_zero F hF γ
    ((P.newton_second_law γ).mpr hNewton) hext s hp t
  simpa [Model.centerOfMass, Model.totalMass] using h

end AOCMTest.CenterOfMass
