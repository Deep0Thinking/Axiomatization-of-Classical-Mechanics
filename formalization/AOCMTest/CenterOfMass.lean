module

public import AOCM.Examples.Particles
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

/-- Internal viscous dissipation cannot propel the center from rest, even though the two
particles may have nonzero opposite initial velocities and lose relative kinetic energy. -/
example (m b : ℝ) (hm : 0 < m) (hb : 0 < b) :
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

end AOCMTest.CenterOfMass
