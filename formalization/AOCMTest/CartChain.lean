module

public import AOCM.Examples.CartChain.Dynamics

/-!
# Independent contracts for the constrained multibody application

These checks require only the physical parameters and compatible initial data,
not an assumed Newtonian model, existence witness or energy identity. The
numeric parameter instance uses exact rationals matching the benchmark's stated
nondimensional parameters; it does not certify its floating-point trajectories.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.CartChain
open AOCM AOCM.CartChainBenchmark

def sample : Parameters where
  railSeparation := 2
  railSeparation_pos := by norm_num
  length := ![1, 6 / 5, 4 / 5]
  length_pos j := by fin_cases j <;> norm_num
  mass := ![3, 2, 1, 3 / 2, 4 / 5]
  mass_pos i := by fin_cases i <;> norm_num
  uniformGravity := 1
  uniformGravity_nonneg := by norm_num
  gravitationalConstant := 1 / 50
  gravitationalConstant_pos := by norm_num
  groundStiffness := ![2, 3]
  groundStiffness_pos i := by fin_cases i <;> norm_num
  groundCenter := ![-1 / 2, 3 / 4]
  springStiffness := 4
  springStiffness_pos := by norm_num
  springLength := 1
  springLength_pos := by norm_num
  drag := ![1 / 5, 3 / 10, 1 / 10, 3 / 20, 3 / 25]
  drag_nonneg i := by fin_cases i <;> norm_num
  driveAmplitude := 6 / 5
  driveFrequency := 13 / 10
  driveFrequency_pos := by norm_num

example : pairs.card = 10 := by decide

example (P : Parameters) : P.configuration.dim = 8 :=
  configuration_dim P.railSeparation P.length P.length_pos

/-- The physical constraints suffice to construct a state with the requested position and velocity. -/
example (P : Parameters) (t : ℝ) (x u : E)
    (hc : equations P.railSeparation P.length x = 0)
    (hx : ∀ i j : Fin 5, i ≠ j → pos i x ≠ pos j x)
    (hu : ∀ a, scalarDerivative x a u = 0) :
    ∃ z : P.model.domain.Point,
      P.domain.time z = t ∧ P.position z = x ∧ P.velocity z = u := by
  exact P.exists_initialState t x u hc
    (fun i j hij => sub_ne_zero.mpr (hx i j hij)) hu

/-- There is an actual maximal motion for the fully specified parameter instance. -/
example : ∃ (I : TimeInterval) (γ : AdmissibleHistory sample.domain I),
    sample.mechanicalModel.IsIdealMotion γ ∧
      ∃ t, γ.stateHistory t = sample.restingState 0 := by
  obtain ⟨⟨I, γ⟩, ⟨hγ, hinit, _⟩, _⟩ :=
    sample.unique_maximal_ideal_motion (sample.restingState 0)
  exact ⟨I, γ, hγ, hinit⟩

/-- The model's energy rate includes the prescribed drive and every particle's drag loss. -/
example (P : Parameters) (z : P.domain.Point) :
    P.model.law.observableRate P.energy z =
      (P.driveAmplitude * Real.cos (P.driveFrequency * P.domain.time z)) *
        coord 0 0 (P.velocity z) - ∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2 :=
  P.energy_balance z

/-- Ideal reactions contribute no power, independently of a selected solution. -/
example (P : Parameters) (z : P.domain.Point) :
    P.reaction z (P.constraint.differential (P.domain.configuration z) (P.domain.velocity z)) = 0 :=
  P.reaction_power_zero z

/-- The conservative specialization requires no separate existence or force hypotheses. -/
example (P : Parameters) (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0)
    (I : TimeInterval) (γ : AdmissibleHistory P.domain I)
    (hγ : P.mechanicalModel.IsIdealMotion γ) (s t : I.Point) :
    P.energy (γ.stateHistory s) = P.energy (γ.stateHistory t) :=
  P.energy_constant_on_motion hA hη γ hγ s t

end AOCMTest.CartChain
