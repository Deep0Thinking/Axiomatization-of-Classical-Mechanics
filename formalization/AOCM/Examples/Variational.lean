module

public import AOCM.Examples.CaldirolaKanaiHamiltonian
public import AOCM.Examples.VariationalRegular
public import AOCM.Examples.VariationalSingular

/-!
# Explicit Lagrangian and Hamiltonian examples from the manuscript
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


/-- Singular Lagrangian: the stationary histories are exactly the constant zero histories. -/
theorem singular_unique_history : ∃ L : Lagrangian (Cartesian.domain 2),
    (∀ z, L z = position 2 z 0 * position 2 z 1) ∧
    (∀ z, L.velocityHessian z = 0) ∧ L.IsSingular ∧
    (∀ (I : TimeInterval) (γ : AdmissibleHistory (Cartesian.domain 2) I),
      L.IsStationary γ ↔ ∀ t, γ.history t = (0 : Cartesian.Space 2)) := by
  refine ⟨singularLagrangian, singularLagrangian_apply, singularLagrangian_hessian, ?_,
    fun _ γ => singularLagrangian_stationary γ⟩
  intro hr
  let z : (Cartesian.domain 2).Point :=
    ⟨(Cartesian.configuration 2).state 0 (0 : Cartesian.Space 2) (0 : Cartesian.Space 2), Set.mem_univ _⟩
  have h := (hr z).1 (show singularLagrangian.velocityHessian z
      (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1) =
      singularLagrangian.velocityHessian z 0 by rw [singularLagrangian_hessian]; rfl)
  have he := congrArg (fun v : Cartesian.Space 2 => v 0) h
  norm_num [PiLp.single_apply] at he

/-- Regularity need not give global Legendre invertibility. -/
theorem regular_not_hyperregular : ∃ L : Lagrangian (Cartesian.domain 2),
    (∀ z, L z = Real.exp (velocity 2 z 0) * Real.cos (velocity 2 z 1)) ∧
    (∀ z (w : Cartesian.Space 2), L.momentum z w =
      Real.exp (velocity 2 z 0) * (Real.cos (velocity 2 z 1) * w 0 - Real.sin (velocity 2 z 1) * w 1)) ∧
    (∀ z, Matrix.det (fun i j : Fin 2 =>
      L.velocityHessian z (show Cartesian.Space 2 from EuclideanSpace.single i 1)
        (show Cartesian.Space 2 from EuclideanSpace.single j 1)) = -Real.exp (2 * velocity 2 z 0)) ∧
    L.IsRegular ∧ ¬ L.IsHyperregular ∧ ¬ Function.Injective L.legendre ∧
    (∀ z, L.momentum z ≠ 0) ∧
    (∀ (t : ℝ) (q v : Cartesian.Space 2),
      L.legendre ⟨(Cartesian.configuration 2).state t q v, Set.mem_univ _⟩ =
        L.legendre ⟨(Cartesian.configuration 2).state t q (v + (2*Real.pi) • EuclideanSpace.single 1 1), Set.mem_univ _⟩) := by
  refine ⟨expCosLagrangian, expCosLagrangian_apply, ?_, expCosLagrangian_det,
    expCosLagrangian_regular, expCosLagrangian_not_hyperregular, expCosLagrangian_not_injective,
    expCosLagrangian_momentum_ne_zero, expCosLagrangian_periodic⟩
  intro z w
  rw [expCosLagrangian_momentum]
  exact expCosGradient_apply _ _
end AOCM.VariationalExamples
