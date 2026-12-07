/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.RealizationTransport

/-! Contracts for native restriction, initial states and maximality. -/

@[expose] public section

namespace AOCMTest.RealizationTransport

open AOCM

-- The general transport theorem does not require a C¹ evolution field.
example (E : EvolutionModel)
    (P : MotionSpecification E.stateSpace E.domain) (r : E.Realizes P)
    (z : E.domain.Point) :
    ∃ (I : TimeInterval) (γ : P.Motion I),
      MotionSpecification.Motion.HasInitialState γ z ∧
      MotionSpecification.Motion.IsMaximal γ ∧
      ∀ (J : TimeInterval) (δ : P.Motion J),
        MotionSpecification.Motion.HasInitialState δ z →
          MotionSpecification.Motion.Extends γ δ :=
  r.exists_maximal_native_motion_extending_all z

-- Native configuration agreement includes derivative agreement, without a law hypothesis.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I J : TimeInterval}
    (δ : AdmissibleHistory D J) (γ : AdmissibleHistory D I)
    (h : I.openSet ≤ J.openSet)
    (hh : ∀ t : I.Point,
      δ.history (TopologicalSpace.Opens.inclusion h t) = γ.history t) :
    ∀ t : I.Point,
      δ.stateHistory (TopologicalSpace.Opens.inclusion h t) = γ.stateHistory t :=
  (AdmissibleHistory.stateHistory_eq_on_subinterval_iff δ γ h).mpr hh

example (P : NewtonianModel) {I J : TimeInterval} (γ : P.Motion J)
    (h : I.openSet ≤ J.openSet) (t : I.Point) :
    (P.restrictMotion γ h).val.history t =
      γ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  P.restrictMotion_history γ h t

example (P : NewtonianModel) {I : TimeInterval} (γ : P.Motion I) :
    (P.motionEquiv I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : P.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  P.motionEquiv_isMaximal_iff γ

example (P : LagrangianModel) (hP : P.IsRegular) {I J : TimeInterval}
    (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    P.motionEquiv hP I (P.restrictMotion hP γ h) =
      (P.motionEquiv hP J γ).restrict h :=
  P.motionEquiv_restrict hP γ h

example (P : LagrangianModel) (hP : P.IsRegular) {I : TimeInterval} (γ : P.Motion I) :
    (P.motionEquiv hP I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : P.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  P.motionEquiv_isMaximal_iff hP γ

example {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)
    {I J : TimeInterval} (δ : C.Motion J) (γ : C.Motion I) :
    (C.motionEquiv J δ).Extends (C.motionEquiv I γ) ↔ δ.val.Extends γ.val :=
  C.motionEquiv_extends_iff δ γ

example {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)
    {I : TimeInterval} (γ : C.Motion I) :
    (C.motionEquiv I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : C.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  C.motionEquiv_isMaximal_iff γ

example (P : CotangentHamiltonianModel) {I J : TimeInterval} (σ : P.Motion J)
    (h : I.openSet ≤ J.openSet) (t : I.Point) :
    (P.restrictMotion σ h).val.history t =
      σ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  P.restrictMotion_history σ h t

example (P : CotangentHamiltonianModel) {I : TimeInterval} (σ : P.Motion I) :
    (P.motionEquiv I σ).IsMaximal ↔
      ∀ (J : TimeInterval) (τ : P.Motion J),
        τ.val.Extends σ.val → J.openSet = I.openSet :=
  P.motionEquiv_isMaximal_iff σ

example (P : CotangentHamiltonianModel) {I : TimeInterval} (σ : P.Motion I)
    (z : P.domain.Point) :
    (P.motionEquiv I σ).HasInitialState z ↔
      ∃ t : I.Point, (t.val, σ.val.history t) = z.val :=
  P.motionEquiv_hasInitialState_iff σ z

-- Both branch domains remain fixed in the extension and maximality statements.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
    (B : L.Branch) {I J : TimeInterval} (δ : B.lagrangianModel.Motion J)
    (γ : B.lagrangianModel.Motion I) :
    (B.modelMotionEquiv J δ).val.Extends (B.modelMotionEquiv I γ).val ↔
      δ.val.Extends γ.val :=
  B.modelMotionEquiv_extends_iff δ γ

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
    (B : L.Branch) {I : TimeInterval} (γ : B.lagrangianModel.Motion I) :
    (∀ (J : TimeInterval) (τ : B.hamiltonianModel.Motion J),
      τ.val.Extends (B.modelMotionEquiv I γ).val → J.openSet = I.openSet) ↔
    (∀ (J : TimeInterval) (δ : B.lagrangianModel.Motion J),
      δ.val.Extends γ.val → J.openSet = I.openSet) :=
  B.modelMotionEquiv_isMaximal_iff γ

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
    (B : L.Branch) {I J : TimeInterval} (γ : B.lagrangianModel.Motion J)
    (h : I.openSet ≤ J.openSet) :
    B.modelMotionEquiv I (B.lagrangianModel.restrictMotion B.restricted_isRegular γ h) =
      B.hamiltonianModel.restrictMotion (B.modelMotionEquiv J γ) h :=
  B.modelMotionEquiv_restrict γ h

end AOCMTest.RealizationTransport
