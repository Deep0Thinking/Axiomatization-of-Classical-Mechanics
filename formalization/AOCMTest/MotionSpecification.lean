/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.DeterministicRealization
public import AOCM.Models.Realization

/-!
# Native-law and faithful-realization contract tests

These checks keep singular specifications available without a regularity proof,
retain C¹ constrained forces, and exercise actual reconstruction, fixed-domain
uniqueness, local-potential correspondence and the branch-specific state map.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.MotionSpecification

open AOCM

-- A law can be specified even when no full-domain evolution realizes it.
example : MotionSpecification (Cartesian.configuration 2).tangentStateSpace
    (Cartesian.domain 2).toStateDomain :=
  VariationalExamples.singularModel.motionSpecification

example (Γ : EvolutionField (Cartesian.domain 2).toStateDomain) [Γ.HasLocalExistence] :
    ¬ VariationalExamples.singularModel.motionSpecification.Realizes Γ :=
  VariationalExamples.singularModel_not_realizes Γ

-- Faithfulness determines the field, without separately assuming it is second order.
example (P : NewtonianModel) (Γ : EvolutionField P.domain.toStateDomain)
    (h : P.motionSpecification.Realizes Γ) : Γ = P.toEvolutionModel.field :=
  (P.realizes.field_unique (Γ := P.toEvolutionModel.field) h).symm

-- Every state motion really reconstructs one native configuration history.
example (P : NewtonianModel) {I : TimeInterval} (η : P.toEvolutionModel.Motion I) :
    ∃! γ : AdmissibleHistory P.domain I,
      P.IsMotion γ ∧ γ.evolutionHistory = η.curve :=
  P.realizes.existsUnique_history η.toFieldMotion

-- The canonical same-specification correspondence is the identity, not an arbitrary bijection.
example {S : StateManifold} {D : StateDomain S} (P : MotionSpecification S D)
    (Γ : EvolutionField D) (h : P.Realizes Γ) (I : TimeInterval) :
    h.motionEquivTo h I = Equiv.refl (P.Motion I) :=
  (h.motionEquivTo_unique h I (Equiv.refl _) (fun _ => rfl)).symm

-- Lagrangian regularity is needed for realization, not for the specification itself.
example (P : LagrangianModel) :
    MotionSpecification P.configuration.tangentStateSpace P.domain.toStateDomain :=
  P.motionSpecification

example (C : HolonomicNewtonianModel 1) :
    C.motionSpecification.Realizes C.toEvolutionModel.field := C.realizes

example {N d : ℕ} (P : Particles.Model N d) :
    P.motionSpecification.Realizes P.toEvolutionModel.field := P.realizes

-- A covering open potential domain suffices; no globally defined potential is supplied.
example {Q : ConfigurationManifold} (g : MassMetric Q) {B : PotentialDomain Q}
    {D : EvolutionDomain Q} (U : SmoothPotentialOn B) (hD : B.Covers D) :
    (g.naturalNewtonianModelOn U hD).motionSpecification.DynamicallyEquivalent
      (g.naturalLagrangianModelOn U hD).motionSpecification :=
  g.naturalOn_dynamicallyEquivalent U hD

-- Hamiltonian specification keeps the native symplectic equation, not the derived clock field.
example (P : CotangentHamiltonianModel) {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    P.motionSpecification.law σ ↔ HamiltonianPrinciple P.hamiltonian σ :=
  Iff.rfl

-- Legendre comparison changes state space through its actual supplied inverse branch.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
    (B : L.Branch) {I : TimeInterval}
    (γ : {γ : AdmissibleHistory B.domain I // B.restrictedLagrangian.IsStationary γ})
    (t : I.Point) :
    (B.diffeo (γ.val.stateHistory t)).val = (t.val, (B.nativeMotionEquiv I γ).val t) :=
  B.nativeMotionEquiv_state γ t

end AOCMTest.MotionSpecification

namespace AOCMTest.RealizationNotation

open AOCM
open scoped AOCM

-- Every concrete model family is the right operand directly; no specification is exposed.
example (P : NewtonianModel) : P.toEvolutionModel ⤇ P := P.realizesModel
example (P : LagrangianModel) (hP : P.IsRegular) : P.toEvolutionModel hP ⤇ P :=
  P.realizesModel hP
example (P : CotangentHamiltonianModel) : P.toEvolutionModel ⤇ P := P.realizesModel
example (C : HolonomicNewtonianModel 1) : C.toEvolutionModel ⤇ C := C.realizesModel
example {N d : ℕ} (P : Particles.Model N d) : P.toEvolutionModel ⤇ P := P.realizesModel

-- A competing realizing model must have the same field, state space and original domain.
example (P : NewtonianModel) (E : EvolutionModel) (h : E ⤇ P) :
    E = P.toEvolutionModel := P.realization_unique h

-- This statement supplies existence as well as uniqueness of the associated model.
example (P : LagrangianModel) (hP : P.IsRegular) : ∃! E : EvolutionModel, E ⤇ P :=
  P.existsUnique_realization hP

-- Model data and principle remain meaningful without the hypothesis for realization.
example (E : EvolutionModel) : ¬ (E ⤇ VariationalExamples.singularModel) :=
  VariationalExamples.singularModel_not_realizedBy E

-- The named principles are the native motion conditions, not extra tuple components.
example (P : NewtonianModel) {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    P.IsMotion γ ↔ NewtonianPrinciple P.massMetric P.connection P.force γ := Iff.rfl
example (P : LagrangianModel) {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    P.IsMotion γ ↔ LagrangianPrinciple P.lagrangian γ := Iff.rfl
example (P : CotangentHamiltonianModel) {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    P.IsMotion σ ↔ HamiltonianPrinciple P.hamiltonian σ := Iff.rfl
example (C : HolonomicNewtonianModel 1) {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsMotion γ ↔ HolonomicNewtonianPrinciple C.constraint C.ambientMetric C.applied γ := Iff.rfl

-- Configuration motion is defined by membership of its lift in the model's motions.
example {Q : ConfigurationManifold} (E : EvolutionModelOn Q.tangentStateSpace)
    {I : TimeInterval} (γ : AdmissibleHistory E.domain.toEvolutionDomain I) :
    E.IsConfigurationMotion γ ↔ E.toEvolutionModel.IsMotion γ.evolutionHistory := Iff.rfl

end AOCMTest.RealizationNotation
