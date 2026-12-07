/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.RealizationTransport
public import AOCM.Models.Realization

/-!
# Native extensions and mechanical correspondence

For configuration histories, agreement on an open subinterval also gives
agreement of velocities. Thus the generic state-lift transport theorems apply
to extensions of the original histories. For Hamiltonian histories, projection
from the normalized time–phase lift gives the same result directly.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

namespace AdmissibleHistory

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I J : TimeInterval}

/-- One admitted configuration history extends another when their
configuration maps agree on the smaller interval. -/
def Extends (δ : AdmissibleHistory D J) (γ : AdmissibleHistory D I) : Prop :=
  ∃ h : I.openSet ≤ J.openSet, ∀ t : I.Point,
    δ.history (TopologicalSpace.Opens.inclusion h t) = γ.history t

set_option backward.isDefEq.respectTransparency false in
/-- Equality of configurations on an open subinterval forces equality of
their derivatives, so it is equivalent to equality of the full state lifts. -/
theorem stateHistory_eq_on_subinterval_iff (δ : AdmissibleHistory D J)
    (γ : AdmissibleHistory D I) (h : I.openSet ≤ J.openSet) :
    (∀ t : I.Point, δ.stateHistory (TopologicalSpace.Opens.inclusion h t) =
      γ.stateHistory t) ↔
    (∀ t : I.Point, δ.history (TopologicalSpace.Opens.inclusion h t) = γ.history t) := by
  constructor
  · intro he t
    exact congrArg D.configuration (he t)
  · intro hh t
    have he : I.extend γ.history =ᶠ[nhds (t : ℝ)] J.extend δ.history := by
      filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
      change I.extend γ.history (⟨s, hs⟩ : I.Point) =
        J.extend δ.history (⟨s, h hs⟩ : J.Point)
      rw [TimeInterval.extend_apply, TimeInterval.extend_apply]
      exact (hh ⟨s, hs⟩).symm
    have hv := congrArg (fun f => f (1 : ℝ))
      (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := Q.model))
    rw [I.mfderiv_extend _ t (γ.history.contMDiff.of_le (by norm_num) t),
      J.mfderiv_extend _ (TopologicalSpace.Opens.inclusion h t)
        (δ.history.contMDiff.of_le (by norm_num) _)] at hv
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Bundle.TotalSpace.ext (hh t)
      exact heq_of_eq hv.symm

/-- Lifted extension is precisely extension of the native configuration history. -/
theorem motionSpecification_extends_iff
    {law : {I : TimeInterval} → AdmissibleHistory D I → Prop}
    (δ : (motionSpecification law).Motion J) (γ : (motionSpecification law).Motion I) :
    MotionSpecification.Motion.Extends δ γ ↔ δ.val.Extends γ.val := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, (stateHistory_eq_on_subinterval_iff δ.val γ.val h).mp hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, (stateHistory_eq_on_subinterval_iff δ.val γ.val h).mpr hh⟩

/-- Native maximality refers to all extensions of the original configuration map. -/
theorem motionSpecification_isMaximal_iff
    {law : {I : TimeInterval} → AdmissibleHistory D I → Prop}
    (γ : (motionSpecification law).Motion I) :
    MotionSpecification.Motion.IsMaximal γ ↔
      ∀ (J : TimeInterval) (δ : (motionSpecification law).Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet := by
  simp only [MotionSpecification.Motion.IsMaximal, motionSpecification_extends_iff]

end AdmissibleHistory

namespace NewtonianModel

variable (P : NewtonianModel) {I J : TimeInterval}

/-- Newtonian realization preserves and reflects native configuration extensions. -/
theorem motionEquiv_extends_iff (δ : P.Motion J) (γ : P.Motion I) :
    (P.motionEquiv J δ).Extends (P.motionEquiv I γ) ↔ δ.val.Extends γ.val :=
  AdmissibleHistory.motionSpecification_extends_iff (law := P.IsMotion) δ γ

/-- Newtonian realization preserves and reflects native maximality. -/
theorem motionEquiv_isMaximal_iff (γ : P.Motion I) :
    (P.motionEquiv I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : P.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  (EvolutionModel.Realizes.motionEquiv_isMaximal_iff (E := (P.toEvolutionModel))
      (P := P.motionSpecification) P.realizes γ).trans
    (AdmissibleHistory.motionSpecification_isMaximal_iff (law := P.IsMotion) γ)


/-- Restrict the native motion by its faithful evolution realization. -/
def restrictMotion (γ : P.Motion J) (h : I.openSet ≤ J.openSet) : P.Motion I :=
  EvolutionModel.Realizes.restrict (E := (P.toEvolutionModel))
    (P := P.motionSpecification) (P.realizes) γ h

/-- The reconstructed restriction is the original configuration history on
the smaller interval. -/
@[simp] theorem restrictMotion_history (γ : P.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    (P.restrictMotion γ h).val.history t =
      γ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  congrArg P.domain.configuration
    (EvolutionModel.Realizes.lift_restrict (E := (P.toEvolutionModel))
      (P := P.motionSpecification) (P.realizes) γ h t)

/-- Native restriction commutes with the concrete motion correspondence. -/
theorem motionEquiv_restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    P.motionEquiv I (P.restrictMotion γ h) = (P.motionEquiv J γ).restrict h := by
  apply EvolutionModel.Motion.ext
  intro t
  exact (EvolutionModel.Realizes.lift_restrict (E := (P.toEvolutionModel))
    (P := P.motionSpecification) (P.realizes) γ h t).trans
    ((P.motionEquiv J γ).restrict_curve h t).symm

/-- Native and evolution motions reach exactly the same admitted time–states. -/
theorem motionEquiv_hasInitialState_iff (γ : P.Motion I) (z : P.domain.Point) :
    (P.motionEquiv I γ).HasInitialState z ↔
      ∃ t : I.Point, γ.val.stateHistory t = z := Iff.rfl

end NewtonianModel

namespace LagrangianModel

variable (P : LagrangianModel) (hP : P.IsRegular) {I J : TimeInterval}

/-- Regular Lagrangian realization preserves and reflects native extensions. -/
theorem motionEquiv_extends_iff (δ : P.Motion J) (γ : P.Motion I) :
    (P.motionEquiv hP J δ).Extends (P.motionEquiv hP I γ) ↔ δ.val.Extends γ.val :=
  AdmissibleHistory.motionSpecification_extends_iff (law := P.IsMotion) δ γ

/-- Regular Lagrangian realization preserves and reflects native maximality. -/
theorem motionEquiv_isMaximal_iff (γ : P.Motion I) :
    (P.motionEquiv hP I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : P.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  (EvolutionModel.Realizes.motionEquiv_isMaximal_iff (E := (P.toEvolutionModel hP))
      (P := P.motionSpecification) (P.realizes hP) γ).trans
    (AdmissibleHistory.motionSpecification_isMaximal_iff (law := P.IsMotion) γ)


/-- Restrict the native motion by its faithful evolution realization. -/
def restrictMotion (γ : P.Motion J) (h : I.openSet ≤ J.openSet) : P.Motion I :=
  EvolutionModel.Realizes.restrict (E := (P.toEvolutionModel hP))
    (P := P.motionSpecification) (P.realizes hP) γ h

/-- The reconstructed restriction is the original configuration history on
the smaller interval. -/
@[simp] theorem restrictMotion_history (γ : P.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    (P.restrictMotion hP γ h).val.history t =
      γ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  congrArg P.domain.configuration
    (EvolutionModel.Realizes.lift_restrict (E := (P.toEvolutionModel hP))
      (P := P.motionSpecification) (P.realizes hP) γ h t)

/-- Native restriction commutes with the concrete motion correspondence. -/
theorem motionEquiv_restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    P.motionEquiv hP I (P.restrictMotion hP γ h) = (P.motionEquiv hP J γ).restrict h := by
  apply EvolutionModel.Motion.ext
  intro t
  exact (EvolutionModel.Realizes.lift_restrict (E := (P.toEvolutionModel hP))
    (P := P.motionSpecification) (P.realizes hP) γ h t).trans
    ((P.motionEquiv hP J γ).restrict_curve h t).symm

/-- Native and evolution motions reach exactly the same admitted time–states. -/
theorem motionEquiv_hasInitialState_iff (γ : P.Motion I) (z : P.domain.Point) :
    (P.motionEquiv hP I γ).HasInitialState z ↔
      ∃ t : I.Point, γ.val.stateHistory t = z := Iff.rfl

end LagrangianModel

namespace HolonomicNewtonianModel

variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n) {I J : TimeInterval}

/-- Holonomic realization preserves and reflects the original native extensions. -/
theorem motionEquiv_extends_iff (δ : C.Motion J) (γ : C.Motion I) :
    (C.motionEquiv J δ).Extends (C.motionEquiv I γ) ↔ δ.val.Extends γ.val :=
  AdmissibleHistory.motionSpecification_extends_iff (law := C.IsMotion) δ γ

/-- Holonomic realization preserves and reflects native maximality. -/
theorem motionEquiv_isMaximal_iff (γ : C.Motion I) :
    (C.motionEquiv I γ).IsMaximal ↔
      ∀ (J : TimeInterval) (δ : C.Motion J),
        δ.val.Extends γ.val → J.openSet = I.openSet :=
  (EvolutionModel.Realizes.motionEquiv_isMaximal_iff (E := (C.toEvolutionModel))
      (P := C.motionSpecification) C.realizes γ).trans
    (AdmissibleHistory.motionSpecification_isMaximal_iff (law := C.IsMotion) γ)


/-- Restrict the native motion by its faithful evolution realization. -/
def restrictMotion (γ : C.Motion J) (h : I.openSet ≤ J.openSet) : C.Motion I :=
  EvolutionModel.Realizes.restrict (E := (C.toEvolutionModel))
    (P := C.motionSpecification) (C.realizes) γ h

/-- The reconstructed restriction is the original configuration history on
the smaller interval. -/
@[simp] theorem restrictMotion_history (γ : C.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    (C.restrictMotion γ h).val.history t =
      γ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  congrArg C.domain.configuration
    (EvolutionModel.Realizes.lift_restrict (E := (C.toEvolutionModel))
      (P := C.motionSpecification) (C.realizes) γ h t)

/-- Native restriction commutes with the concrete motion correspondence. -/
theorem motionEquiv_restrict (γ : C.Motion J) (h : I.openSet ≤ J.openSet) :
    C.motionEquiv I (C.restrictMotion γ h) = (C.motionEquiv J γ).restrict h := by
  apply EvolutionModel.Motion.ext
  intro t
  exact (EvolutionModel.Realizes.lift_restrict (E := (C.toEvolutionModel))
    (P := C.motionSpecification) (C.realizes) γ h t).trans
    ((C.motionEquiv J γ).restrict_curve h t).symm

/-- Native and evolution motions reach exactly the same admitted time–states. -/
theorem motionEquiv_hasInitialState_iff (γ : C.Motion I) (z : C.domain.Point) :
    (C.motionEquiv I γ).HasInitialState z ↔
      ∃ t : I.Point, γ.val.stateHistory t = z := Iff.rfl

end HolonomicNewtonianModel

namespace Hamiltonian.AdmissibleHistory

variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} {I J : TimeInterval}

/-- One admitted phase history extends another when their phase maps agree
on the smaller time interval. -/
def Extends (τ : Hamiltonian.AdmissibleHistory Ω J)
    (σ : Hamiltonian.AdmissibleHistory Ω I) : Prop :=
  ∃ h : I.openSet ≤ J.openSet, ∀ t : I.Point,
    τ.history (TopologicalSpace.Opens.inclusion h t) = σ.history t

end Hamiltonian.AdmissibleHistory

namespace CotangentHamiltonianModel

variable (P : CotangentHamiltonianModel) {I J : TimeInterval}

/-- Equality of normalized time–phase lifts is exactly equality of phase histories. -/
theorem motionSpecification_extends_iff (τ : P.Motion J) (σ : P.Motion I) :
    MotionSpecification.Motion.Extends
      (P := P.motionSpecification) τ σ ↔ τ.val.Extends σ.val := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, fun t => congrArg (fun z : P.domain.Point => z.val.2) (hh t)⟩
  · rintro ⟨h, hh⟩
    refine ⟨h, fun t => Subtype.ext ?_⟩
    exact Prod.ext rfl (hh t)

/-- Hamiltonian realization preserves and reflects native phase extensions. -/
theorem motionEquiv_extends_iff (τ : P.Motion J) (σ : P.Motion I) :
    (P.motionEquiv J τ).Extends (P.motionEquiv I σ) ↔ τ.val.Extends σ.val :=
  P.motionSpecification_extends_iff τ σ

/-- Hamiltonian realization preserves and reflects native phase maximality. -/
theorem motionEquiv_isMaximal_iff (σ : P.Motion I) :
    (P.motionEquiv I σ).IsMaximal ↔
      ∀ (J : TimeInterval) (τ : P.Motion J),
        τ.val.Extends σ.val → J.openSet = I.openSet := by
  refine (EvolutionModel.Realizes.motionEquiv_isMaximal_iff (E := P.toEvolutionModel)
    (P := P.motionSpecification) P.realizes σ).trans ?_
  constructor
  · intro h J τ hτ
    exact h J τ ((P.motionSpecification_extends_iff τ σ).mpr hτ)
  · intro h J τ hτ
    exact h J τ ((P.motionSpecification_extends_iff τ σ).mp hτ)


/-- Restrict a native phase motion through its faithful realization. -/
def restrictMotion (σ : P.Motion J) (h : I.openSet ≤ J.openSet) : P.Motion I :=
  EvolutionModel.Realizes.restrict (E := P.toEvolutionModel)
    (P := P.motionSpecification) P.realizes σ h

/-- The reconstructed restriction is the original phase history on the smaller interval. -/
@[simp] theorem restrictMotion_history (σ : P.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    (P.restrictMotion σ h).val.history t =
      σ.val.history (TopologicalSpace.Opens.inclusion h t) :=
  congrArg (fun z : P.domain.Point => z.val.2)
    (EvolutionModel.Realizes.lift_restrict (E := P.toEvolutionModel)
      (P := P.motionSpecification) P.realizes σ h t)

/-- Native phase restriction commutes with the concrete motion correspondence. -/
theorem motionEquiv_restrict (σ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    P.motionEquiv I (P.restrictMotion σ h) = (P.motionEquiv J σ).restrict h := by
  apply EvolutionModel.Motion.ext
  intro t
  exact (EvolutionModel.Realizes.lift_restrict (E := P.toEvolutionModel)
    (P := P.motionSpecification) P.realizes σ h t).trans
    ((P.motionEquiv J σ).restrict_curve h t).symm

/-- Native and evolution motions reach exactly the same admitted time–phase states. -/
theorem motionEquiv_hasInitialState_iff (σ : P.Motion I) (z : P.domain.Point) :
    (P.motionEquiv I σ).HasInitialState z ↔
      ∃ t : I.Point, (t.val, σ.val.history t) = z.val := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩

end CotangentHamiltonianModel

namespace Lagrangian.Branch

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
  (B : L.Branch) {I J : TimeInterval}

/-- The branch correspondence commutes with the two models' prescribed state lifts. -/
theorem modelMotionEquiv_lift (γ : B.lagrangianModel.Motion I) (t : I.Point) :
    B.hamiltonianModel.motionSpecification.lift (B.modelMotionEquiv I γ).val t =
      B.diffeo (B.lagrangianModel.motionSpecification.lift γ.val t) :=
  Subtype.ext (B.modelMotionEquiv_state γ t).symm

/-- Legendre correspondence preserves and reflects extensions of the original
configuration and phase histories on the two fixed branch domains. -/
theorem modelMotionEquiv_extends_iff (δ : B.lagrangianModel.Motion J)
    (γ : B.lagrangianModel.Motion I) :
    (B.modelMotionEquiv J δ).val.Extends (B.modelMotionEquiv I γ).val ↔
      δ.val.Extends γ.val := by
  rw [← B.hamiltonianModel.motionSpecification_extends_iff]
  exact (MotionSpecification.motionEquiv_extends_iff_of_lift
    (P := B.lagrangianModel.motionSpecification) (Q := B.hamiltonianModel.motionSpecification)
    B.modelMotionEquiv B.diffeo B.diffeo.injective (fun _ γ t => B.modelMotionEquiv_lift γ t)
    δ γ).trans (AdmissibleHistory.motionSpecification_extends_iff
      (law := B.lagrangianModel.IsMotion) δ γ)

/-- Native maximality is equivalent on a fixed Legendre branch and its image;
this does not claim maximality beyond either compared domain. -/
theorem modelMotionEquiv_isMaximal_iff (γ : B.lagrangianModel.Motion I) :
    (∀ (J : TimeInterval) (τ : B.hamiltonianModel.Motion J),
      τ.val.Extends (B.modelMotionEquiv I γ).val → J.openSet = I.openSet) ↔
    (∀ (J : TimeInterval) (δ : B.lagrangianModel.Motion J),
      δ.val.Extends γ.val → J.openSet = I.openSet) := by
  constructor
  · intro h J δ hδ
    exact h J (B.modelMotionEquiv J δ) ((B.modelMotionEquiv_extends_iff δ γ).mpr hδ)
  · intro h J τ hτ
    let δ := (B.modelMotionEquiv J).symm τ
    have hδ : B.modelMotionEquiv J δ = τ := (B.modelMotionEquiv J).apply_symm_apply τ
    apply h J δ
    apply (B.modelMotionEquiv_extends_iff δ γ).mp
    simpa only [hδ] using hτ


/-- Legendre correspondence commutes with native restriction on both fixed domains. -/
theorem modelMotionEquiv_restrict (γ : B.lagrangianModel.Motion J)
    (h : I.openSet ≤ J.openSet) :
    B.modelMotionEquiv I (B.lagrangianModel.restrictMotion B.restricted_isRegular γ h) =
      B.hamiltonianModel.restrictMotion (B.modelMotionEquiv J γ) h :=
  EvolutionModel.Realizes.nativeMotionEquiv_restrict
    (E := B.lagrangianModel.toEvolutionModel B.restricted_isRegular)
    (F := B.hamiltonianModel.toEvolutionModel)
    (P := B.lagrangianModel.motionSpecification) (Q := B.hamiltonianModel.motionSpecification)
    (B.lagrangianModel.realizes B.restricted_isRegular) B.hamiltonianModel.realizes
    B.modelMotionEquiv B.diffeo (fun _ γ t => B.modelMotionEquiv_lift γ t) γ h

/-- Legendre correspondence preserves and reflects the corresponding initial states. -/
theorem modelMotionEquiv_hasInitialState_iff (γ : B.lagrangianModel.Motion I)
    (z : B.domain.Point) :
    MotionSpecification.Motion.HasInitialState
      (P := B.hamiltonianModel.motionSpecification) (B.modelMotionEquiv I γ) (B.diffeo z) ↔
    MotionSpecification.Motion.HasInitialState
      (P := B.lagrangianModel.motionSpecification) γ z :=
  MotionSpecification.motionEquiv_hasInitialState_iff_of_lift
    (P := B.lagrangianModel.motionSpecification) (Q := B.hamiltonianModel.motionSpecification)
    B.modelMotionEquiv B.diffeo B.diffeo.injective (fun _ γ t => B.modelMotionEquiv_lift γ t) γ z

end Lagrangian.Branch

end AOCM
