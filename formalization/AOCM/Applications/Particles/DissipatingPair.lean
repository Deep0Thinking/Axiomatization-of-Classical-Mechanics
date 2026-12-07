/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Particles.Identification
public import AOCM.Particles.CenterOfMass

/-!
# Internal damping without propulsion

Opposite nonzero particle velocities can dissipate relative kinetic energy
while a zero-momentum center of mass stays fixed. Positive masses and reciprocal
internal forces are retained.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles.Examples

/-- Internal viscous dissipation cannot propel the center from rest, even though the two
particles may have nonzero opposite initial velocities and lose relative kinetic energy. -/
theorem internal_damping_fixed_centerOfMass (m b : ℝ) (hm : 0 < m) (hb : 0 < b) :
    ∃ P : Model 2 1, (∀ i, P.mass i = m) ∧
      ∃ F : Interaction P, F.Reciprocal ∧ (∀ z, F.resultant z = 0) ∧
        (∀ z, F.pair 0 1 z = (-b) • (P.velocity 0 z - P.velocity 1 z)) ∧
        ∀ (I : TimeInterval) (γ : AdmissibleHistory P.domain I),
          γ.IsMotion P.model.law → ∀ s : I.Point,
          P.velocity 0 (γ.stateHistory s) = -P.velocity 1 (γ.stateHistory s) →
          (∀ t, P.centerOfMass (γ.history t) = P.centerOfMass (γ.history s)) ∧
          (∀ t, I.scalarDeriv (P.relativeKineticEnergy ∘ γ.stateHistory) t =
            -b * ((P.velocity 0 (γ.stateHistory t)) 0 -
              (P.velocity 1 (γ.stateHistory t)) 0) ^ 2) := by
  obtain ⟨P, _, hmass, F, hF, _, hext, hpair, hdamp⟩ :=
    Particles.Examples.internal_damping m b hm hb
  have hresult (z : P.domain.Point) : F.resultant z = 0 := by
    simp [Interaction.resultant, hext]
  refine ⟨P, hmass, F, hF, hresult, hpair, ?_⟩
  intro I γ hγ s hv
  have hp : P.linearMomentum (γ.stateHistory s) = 0 := by
    simp [Model.linearMomentum, Fin.sum_univ_succ, hmass, hv]
  exact ⟨fun t => P.centerOfMass_constant_of_initial_momentum_zero F hF γ hγ
    (fun _ => hresult _) s hp t, (hdamp I γ hγ).2.2⟩

end AOCM.Particles.Examples
