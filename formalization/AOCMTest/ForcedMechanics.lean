module

public import AOCM.Examples.CartChain.Forced
public import AOCM.Examples.QuadraticDragVariational
public import AOCMTest.CartChain

/-!
# Independent contracts for forced variational mechanics

The contracts retain arbitrary C¹ external forces, actual fixed-endpoint
action variations, an open potential domain, reverse phase reconstruction,
and nonzero damping and drive. They do not assume a motion correspondence or
an energy identity as additional data.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Interval

namespace AOCMTest.ForcedMechanics
open AOCM

-- This checks the integral principle itself, not only two differential predicates.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}
    (L : Lagrangian D) (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) :
    (∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet →
      ∀ V : Lagrangian.Variation γ a b,
        deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 +
          (∫ t in a..b, V.externalWork F (0, t)) = 0) ↔
      L.SatisfiesForcedEulerLagrange F γ :=
  L.lagrangeDAlembert_iff_forcedEulerLagrange F γ

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}
    (L : Lagrangian D) (γ : AdmissibleHistory D I) :
    L.SatisfiesLagrangeDAlembert (GeneralizedForceLaw.zero D) γ ↔ L.IsStationary γ :=
  L.lagrangeDAlembert_zero γ

-- The covering potential domain may differ from the admitted velocity domain.
example {Q : ConfigurationManifold} {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (g : MassMetric Q) (U : SmoothPotentialOn B) (hD : B.Covers D)
    (F : GeneralizedForceLaw D) {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalLagrangianOn U hD).SatisfiesLagrangeDAlembert F γ ↔
      ∀ t, g.flat (γ.history t) (g.leviCivita.acceleration γ.history t) =
        -U.configurationDifferential t.val (γ.history t) +
          (show Q.Covector (γ.history t) from F.toFun (γ.stateHistory t)) :=
  ((g.naturalLagrangianOn U hD).lagrangeDAlembert_iff_forcedEulerLagrange F γ).trans
    (g.naturalOn_forced_iff_Newton U hD F γ)

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
    (B : L.Branch) (F : GeneralizedForceLaw B.domain) {I : TimeInterval}
    (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) :
    ∃! γ : AdmissibleHistory B.domain I,
      B.restrictedLagrangian.SatisfiesForcedEulerLagrange F γ ∧ B.phaseLift γ = σ ∧
        ∀ t, γ.history t = Q.phaseProjection (σ t) :=
  B.forced_reconstruct_unique F σ hσ

-- No strictly positive damping is required: the quadratic form may be degenerate.
example {N d : ℕ} (D : EvolutionDomain (Particles.Configuration N d))
    (η : Fin N → ℝ) (hη : ∀ i, 0 ≤ η i) (z : D.Point) :
    0 ≤ Particles.rayleighPotential D η z ∧
      (Particles.dragLaw D η).power z = -2 * Particles.rayleighPotential D η z :=
  ⟨Particles.rayleighPotential_nonnegative D η hη z,
    Particles.dragLaw_rayleigh_power D η z⟩

example {N d : ℕ} (D : EvolutionDomain (Particles.Configuration N d))
    (η : Fin N → ℝ) :
    (Particles.rayleighPotential D η).force = Particles.dragLaw D η :=
  Particles.rayleighPotential_force D η

-- The concrete driven benchmark supplies existence; the correspondence applies to that motion.
example : ∃ (I : TimeInterval) (γ : AdmissibleHistory CartChain.sample.domain I),
    CartChain.sample.lagrangian.SatisfiesLagrangeDAlembert CartChain.sample.residual γ ∧
      ∃ t, γ.stateHistory t = CartChain.sample.restingState 0 := by
  obtain ⟨⟨I, γ⟩, ⟨hγ, hinit, _⟩, _⟩ :=
    CartChain.sample.unique_maximal_ideal_motion (CartChain.sample.restingState 0)
  exact ⟨I, γ, (CartChain.sample.ideal_iff_lagrangeDAlembert γ).mp hγ, hinit⟩

example : CartChain.sample.driveAmplitude ≠ 0 ∧ ∀ i, 0 < CartChain.sample.drag i := by
  constructor
  · norm_num [CartChain.sample]
  · intro i
    fin_cases i <;> norm_num [CartChain.sample]

example (P : CartChainBenchmark.Parameters) (z : P.domain.Point) :
    P.model.law.observableRate P.energy z =
      P.drive (P.domain.time z) * CartChainBenchmark.coord 0 0 (P.velocity z) -
        2 * P.rayleigh z := P.energy_balance_rayleigh z

-- A positive quadratic-drag coefficient is genuinely outside the C² force interface.
example : ¬ ContDiff ℝ 2 (QuadraticDrag.force 2) :=
  QuadraticDrag.force_not_contDiff_two 2 (by norm_num)

example {I : TimeInterval} (γ : AdmissibleHistory Pendulum.domain I) :
    (QuadraticDragPendulum.mechanicalModel 10 2).IsIdealMotion γ ↔
      (QuadraticDragPendulum.lagrangian 10 2).SatisfiesLagrangeDAlembert
        (QuadraticDragPendulum.dragModel 2).inducedForce γ :=
  QuadraticDragPendulum.ideal_iff_lagrangeDAlembert 10 2 γ

example {I : TimeInterval} (γ : AdmissibleHistory Pendulum.domain I)
    (hγ : (QuadraticDragPendulum.lagrangian 10 2).SatisfiesLagrangeDAlembert
      (QuadraticDragPendulum.dragModel 2).inducedForce γ) (t : I.Point) :
    I.scalarDeriv (QuadraticDragPendulum.energy 10 2 ∘ γ.stateHistory) t =
      -2 * |QuadraticDragPendulum.angularRate (γ.stateHistory t)| ^ 3 :=
  QuadraticDragPendulum.variational_energy_balance 10 2 γ hγ t

end AOCMTest.ForcedMechanics
