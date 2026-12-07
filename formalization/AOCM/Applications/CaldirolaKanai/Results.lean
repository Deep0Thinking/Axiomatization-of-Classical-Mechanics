/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CaldirolaKanai.Hamiltonian

/-!
# Caldirola–Kanai correspondence and energies
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples

/-- Caldirola–Kanai oscillator: smooth objects with the prescribed formulas,
regularity, canonical momentum, both equations and the distinction between energies. -/
theorem caldirola_kanai (m k β : ℝ) (hm : 0 < m) (hk : 0 < k) (hβ : 0 < β) :
    ∃ L : Lagrangian (Cartesian.domain 1),
      (∀ z, L z = Real.exp (β * z.val.1) *
        (m / 2 * (velocity 1 z 0)^2 - k / 2 * (position 1 z 0)^2)) ∧
      L.IsRegular ∧ L.IsHyperregular ∧
      (∀ z (w : Cartesian.Space 1), L.momentum z w = m * Real.exp (β*z.val.1) * velocity 1 z 0 * w 0) ∧
      (∀ z (u w : Cartesian.Space 1), L.velocityHessian z u w = m * Real.exp (β*z.val.1) * u 0 * w 0) ∧
      (∀ z, L.energy z = Real.exp (β*z.val.1) * oscillatorEnergy m k z) ∧
      (∀ (I : TimeInterval) (γ : AdmissibleHistory (Cartesian.domain 1) I),
        (L.IsStationary γ ↔ ∀ t,
          m * (show Cartesian.Space 1 from IntervalCoordinates.acceleration γ.history t) 0 +
          m * β * (show Cartesian.Space 1 from γ.history.velocity t) 0 +
          k * (show Cartesian.Space 1 from γ.history t) 0 = 0) ∧
        (L.IsStationary γ → ∀ t,
          I.scalarDeriv (oscillatorEnergy m k ∘ γ.stateHistory) t =
            -m * β * ((show Cartesian.Space 1 from γ.history.velocity t) 0)^2)) ∧
      ∃ H : Hamiltonian (PhaseDomain.full (Cartesian.configuration 1)),
        (∀ z, H z = Real.exp (-β*z.val.1) * (phaseMomentum z.val.2)^2 / (2*m) +
          k / 2 * Real.exp (β*z.val.1) * (phasePosition z.val.2)^2) ∧
        (∀ z, H ⟨L.legendre z, Set.mem_univ _⟩ = L.energy z) ∧
        (∀ (I : TimeInterval) (σ : Hamiltonian.History (Cartesian.configuration 1) I),
          H.IsMotion σ ↔ ∀ t,
            I.scalarDeriv (phasePosition ∘ σ) t = Real.exp (-β*t.val) * phaseMomentum (σ t) / m ∧
            I.scalarDeriv (phaseMomentum ∘ σ) t = -k * Real.exp (β*t.val) * phasePosition (σ t)) := by
  -- The original physical parameter restrictions are retained; the identities hold more generally.
  have _ := And.intro hk hβ
  refine ⟨CaldirolaKanai.lagrangian m k β, CaldirolaKanai.lagrangian_apply m k β,
    CaldirolaKanai.regular m k β hm, CaldirolaKanai.hyperregular m k β hm, ?_,
    CaldirolaKanai.hessian m k β, CaldirolaKanai.energy m k β, ?_,
    CaldirolaKanai.hamiltonian m k β, CaldirolaKanai.hamiltonian_apply m k β,
    CaldirolaKanai.hamiltonian_legendre_energy m k β, ?_⟩
  · intro z w
    rw [CaldirolaKanai.momentum]
    rfl
  · intro I γ
    exact ⟨CaldirolaKanai.stationary m k β γ, CaldirolaKanai.mechanicalEnergy_decay m k β γ⟩
  · intro I σ
    exact CaldirolaKanai.hamiltonian_motion m k β hm σ


end AOCM.VariationalExamples
