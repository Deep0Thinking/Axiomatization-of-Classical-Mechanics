/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Pendulum.QuadraticDrag
public import AOCM.Constraints.MultiplierReconstruction
public import AOCM.Constraints.NaturalDomain

/-!
# Contracts for finite-regularity constrained mechanics

The C¹ contracts cannot be discharged by silently reverting the model
to smooth forces. Separate contracts retain the original smooth conclusions.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest.ConstraintRegularity
open AOCM

example (C : HolonomicNewtonianModel 1) :
    ContMDiff C.configuration.evolutionModel C.configuration.cotangentModel 1
      (fun z => (⟨C.domain.configuration z, C.inducedForceValue z⟩ :
        C.configuration.CotangentBundle)) := C.inducedForce_regular

example (C : HolonomicNewtonianModel 1) {k : ℕ} (f : ConstraintEquations C.constraint k) :
    ContMDiff C.configuration.evolutionModel 𝓘(ℝ, Fin k → ℝ) 1 (C.multipliers f) :=
  C.multipliers_regular f

example (C : HolonomicNewtonianModel 1) {k : ℕ} (f : ConstraintEquations C.constraint k) :
    ContMDiff C.configuration.evolutionModel C.ambient.cotangentModel 1
      (fun z => (⟨C.constraint.toFun (C.domain.configuration z), C.reactionState f z⟩ :
        C.ambient.CotangentBundle)) := C.reactionState_regular f

example (C : HolonomicNewtonianModel 1) {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔ γ.IsMotion C.model.law := (C.ideal_iff_intrinsic γ).2

example (C : HolonomicNewtonianModel 1) {k : ℕ} (f : ConstraintEquations C.constraint k)
    {I : TimeInterval} (γ : AdmissibleHistory C.domain I) (hγ : C.IsIdealMotion γ)
    (t : I.Point) : C.reactionValue γ t = C.reactionStateAlong f γ t :=
  (C.multiplier_reconstruction f γ).2 hγ t

example (C : HolonomicNewtonianModel 1) (z₀ : C.domain.Point) :
    ∃! p : (I : TimeInterval) × AdmissibleHistory C.domain I,
      C.IsIdealMotion p.2 ∧ (∃ t, p.2.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : AdmissibleHistory C.domain J),
        C.IsIdealMotion δ → (∃ t, δ.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ p.1.openSet,
            ∀ t : J.Point, p.2.history (Set.inclusion h t) = δ.history t :=
  C.unique_maximal_ideal_motion z₀

-- The smooth default retains smooth induced force, multipliers and reaction fields.
example (C : HolonomicNewtonianModel) :
    ContMDiff C.configuration.evolutionModel C.configuration.cotangentModel ∞
      (fun z => (⟨C.domain.configuration z, C.inducedForceValue z⟩ :
        C.configuration.CotangentBundle)) := C.inducedForce_regular

example (C : HolonomicNewtonianModel) {k : ℕ} (f : ConstraintEquations C.constraint k) :
    ContMDiff C.configuration.evolutionModel 𝓘(ℝ, Fin k → ℝ) ∞ (C.multipliers f) :=
  C.multipliers_regular f

example (C : HolonomicNewtonianModel) {k : ℕ} (f : ConstraintEquations C.constraint k) :
    ContMDiff C.configuration.evolutionModel C.ambient.cotangentModel ∞
      (fun z => (⟨C.constraint.toFun (C.domain.configuration z), C.reactionState f z⟩ :
        C.ambient.CotangentBundle)) := C.reactionState_regular f

example (C : HolonomicNewtonianModel) : (C.ofLE (show (1 : ℕ∞) ≤ ⊤ from le_top)).model =
    C.model := C.ofLE_model_eq le_top

-- The example uses actual drag at rest, without excluding zero velocity from its domain.
example : ContDiff ℝ 1 (QuadraticDrag.force 2) := QuadraticDrag.force_contDiff 2

example : ¬ ContDiff ℝ 2 (QuadraticDrag.force 2) :=
  QuadraticDrag.force_not_contDiff_two 2 (by norm_num)

example (z : Pendulum.domain.Point) :
    (QuadraticDragPendulum.model 10 2).law.observableRate
      (QuadraticDragPendulum.energy 10 2) z =
        -2 * |QuadraticDragPendulum.angularRate z| ^ 3 :=
  QuadraticDragPendulum.energy_balance 10 2 z

example (z : Pendulum.domain.Point) :
    QuadraticDragPendulum.energy 10 2 z =
      (1 / 2 : ℝ) * ‖Pendulum.ambientVelocity (Pendulum.domain.configuration z)
        (Pendulum.domain.velocity z)‖ ^ 2 +
          10 * Pendulum.position (Pendulum.domain.configuration z) 1 :=
  QuadraticDragPendulum.energy_eq 10 2 z

example (z : Pendulum.domain.Point) :
    (QuadraticDragPendulum.mechanicalModel 10 2).IsIdealMotion
      (MaximalMotion.motion (QuadraticDragPendulum.model 10 2) z).admissibleHistory :=
  QuadraticDragPendulum.maximal_motion_ideal 10 2 z

end AOCMTest.ConstraintRegularity
