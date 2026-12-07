/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.Identification

/-!
# Native motion laws and faithful evolution realizations

The internal `MotionSpecification` interface packages candidate histories,
their fixed mechanical principle and their clock-normalized state lift for
shared realization proofs. It is not an additional component of the mechanical
models and contains no evolution field. A realization proves both the native law criterion and reconstruction
of every state motion. Field uniqueness is relative to the same state manifold,
domain and lift; no equivalence of arbitrary mechanical models is asserted.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

universe u v w x

/-- Native histories and their law on a fixed admitted state domain. The lift
retains the intended state interpretation and determines the original history. -/
structure MotionSpecification (S : StateManifold.{u}) (D : StateDomain S) where
  /-- Kinematically eligible native histories on the specified time interval. -/
  History : TimeInterval → Type v
  /-- The native mechanical condition selecting the permitted histories. -/
  law : {I : TimeInterval} → History I → Prop
  /-- The intended time–state curve, independently of any evolution field. -/
  lift : {I : TimeInterval} → History I →
    ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1
  /-- The lift retains the supplied physical time parameter. -/
  lift_time : ∀ {I : TimeInterval} (γ : History I) (t : I.Point), D.time (lift γ t) = t.val
  /-- A full lifted curve determines the native history uniquely. -/
  lift_injective : ∀ I : TimeInterval, Function.Injective (lift (I := I))

namespace MotionSpecification

variable {S : StateManifold.{u}} {D : StateDomain S}
  (P : MotionSpecification.{u,v} S D)

/-- A native motion is a candidate history satisfying the supplied governing law. -/
abbrev Motion (I : TimeInterval) := {γ : P.History I // P.law γ}

/-- Two specifications have the same time-parametrized state motions through
their actual lifts, on every interval and on this same state domain. -/
def DynamicallyEquivalent (Q : MotionSpecification.{u,w} S D) : Prop :=
  ∀ (I : TimeInterval)
    (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1),
    (∃ γ : P.Motion I, P.lift γ.val = η) ↔ (∃ γ : Q.Motion I, Q.lift γ.val = η)

namespace DynamicallyEquivalent

/-- A specification has the same lifted native motions as itself. -/
@[refl] theorem refl : P.DynamicallyEquivalent P := fun _ _ => Iff.rfl

/-- Equality of the lifted native motion families is symmetric. -/
@[symm] theorem symm {Q : MotionSpecification.{u,w} S D}
    (h : P.DynamicallyEquivalent Q) : Q.DynamicallyEquivalent P :=
  fun I η => (h I η).symm

/-- Equality of the lifted native motion families is transitive. -/
@[trans] theorem trans {Q : MotionSpecification.{u,w} S D}
    {R : MotionSpecification.{u,x} S D}
    (hPQ : P.DynamicallyEquivalent Q) (hQR : Q.DynamicallyEquivalent R) :
    P.DynamicallyEquivalent R := fun I η => (hPQ I η).trans (hQR I η)

end DynamicallyEquivalent

/-- A faithful realization identifies the native law with the evolution equation
and reconstructs every evolution motion through the specified lift. -/
structure Realizes (Γ : EvolutionField D) : Prop where
  /-- The physical law holds exactly when the specified lift follows the field. -/
  motion_iff : ∀ {I : TimeInterval} (γ : P.History I),
    Γ.IsMotion (P.lift γ) ↔ P.law γ
  /-- Every evolution motion has a native history with that exact lifted curve. -/
  reconstruct : ∀ {I : TimeInterval} (η : Γ.Motion I),
    ∃ γ : P.History I, P.lift γ = η.curve

namespace Realizes

variable {P} {Γ Δ : EvolutionField D} (r : P.Realizes Γ)

/-- Lift a native motion to its actual normalized state trajectory. -/
def toEvolutionMotion {I : TimeInterval} (γ : P.Motion I) :
    Γ.Motion I :=
  EvolutionField.Motion.ofIsMotion (P.lift γ.val) ((r.motion_iff γ.val).mpr γ.property)

include r in
/-- Every evolution motion has a unique native history, including its governing law. -/
theorem existsUnique_history {I : TimeInterval}
    (η : Γ.Motion I) :
    ∃! γ : P.History I, P.law γ ∧ P.lift γ = η.curve := by
  obtain ⟨γ, hγ⟩ := r.reconstruct η
  refine ⟨γ, ⟨(r.motion_iff γ).mp ?_, hγ⟩, ?_⟩
  · rw [hγ]
    exact η.isMotion
  · intro δ hδ
    exact P.lift_injective I (hδ.2.trans hγ.symm)

/-- Recover the unique native motion represented by a state motion. -/
def ofEvolutionMotion {I : TimeInterval}
    (η : Γ.Motion I) : P.Motion I :=
  ⟨(r.existsUnique_history η).choose, (r.existsUnique_history η).choose_spec.1.1⟩

/-- Recovery preserves the entire state trajectory, not merely a set of points. -/
@[simp] theorem lift_ofEvolutionMotion {I : TimeInterval}
    (η : Γ.Motion I) :
    P.lift (r.ofEvolutionMotion η).val = η.curve :=
  (r.existsUnique_history η).choose_spec.1.2

/-- Faithful realization yields a bijection on each specified time interval. -/
def motionEquiv (I : TimeInterval) : P.Motion I ≃ Γ.Motion I where
  toFun := r.toEvolutionMotion
  invFun := r.ofEvolutionMotion
  left_inv _ := Subtype.ext (P.lift_injective I (r.lift_ofEvolutionMotion _))
  right_inv η := EvolutionField.Motion.ext
    (fun t => congrArg (fun f => f t) (r.lift_ofEvolutionMotion η))

/-- Faithful realization gives a bijection, not merely a forward motion map. -/
theorem motionEquiv_bijective (I : TimeInterval) : Function.Bijective (r.motionEquiv I) :=
  (r.motionEquiv I).bijective

/-- The realization equivalence uses the specified native lift exactly. -/
@[simp] theorem motionEquiv_curve {I : TimeInterval} (γ : P.Motion I) :
    (r.motionEquiv I γ).curve = P.lift γ.val := rfl

/-- Existing faithful motion equivalences certify the reusable realization interface.
The curve identity rules out arbitrary bijections with an unrelated interpretation. -/
theorem ofMotionEquiv
    (e : ∀ I : TimeInterval, P.Motion I ≃ Γ.Motion I)
    (he : ∀ (I : TimeInterval) (γ : P.Motion I), (e I γ).curve = P.lift γ.val) :
    P.Realizes Γ := by
  refine ⟨?_, ?_⟩
  · intro I γ
    constructor
    · intro hγ
      let η : Γ.Motion I :=
        EvolutionField.Motion.ofIsMotion (P.lift γ) hγ
      let δ := (e I).symm η
      have hδ : P.lift δ.val = P.lift γ := by
        rw [← he I δ]
        change (e I ((e I).symm η)).curve = _
        rw [(e I).apply_symm_apply]
        rfl
      exact P.lift_injective I hδ ▸ δ.property
    · intro hγ
      rw [← he I ⟨γ, hγ⟩]
      exact (e I ⟨γ, hγ⟩).isMotion
  · intro I η
    refine ⟨((e I).symm η).val, ?_⟩
    rw [← he I ((e I).symm η), (e I).apply_symm_apply]

include r in
/-- Two faithful realizations of one native specification have the same field.
Local existence tests every admitted state; fixed state geometry and lift matter. -/
theorem field_unique (s : P.Realizes Δ) [Γ.HasLocalExistence] : Γ = Δ := by
  apply (EvolutionField.eq_iff_same_motions Γ Δ).mpr
  intro I η
  constructor
  · intro hη
    obtain ⟨γ, hγ⟩ := r.reconstruct
      (EvolutionField.Motion.ofIsMotion (Γ := Γ) η hη)
    have hγ' : P.lift γ = η := hγ
    rw [← hγ'] at hη ⊢
    exact (s.motion_iff γ).mpr ((r.motion_iff γ).mp hη)
  · intro hη
    obtain ⟨γ, hγ⟩ := s.reconstruct
      (EvolutionField.Motion.ofIsMotion (Γ := Δ) η hη)
    have hγ' : P.lift γ = η := hγ
    rw [← hγ'] at hη ⊢
    exact (r.motion_iff γ).mpr ((s.motion_iff γ).mp hη)

include r in
/-- A realized state's equation holds exactly for the lifted native motions. -/
theorem isMotion_iff_exists_lift {I : TimeInterval}
    (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1) :
    Γ.IsMotion η ↔ ∃ γ : P.Motion I, P.lift γ.val = η := by
  constructor
  · intro hη
    let η' := EvolutionField.Motion.ofIsMotion (Γ := Γ) η hη
    exact ⟨r.ofEvolutionMotion η', r.lift_ofEvolutionMotion η'⟩
  · rintro ⟨γ, rfl⟩
    exact (r.motion_iff γ.val).mpr γ.property

include r in
/-- Equality of realizing fields gives dynamical equivalence without an existence hypothesis. -/
theorem dynamicallyEquivalent_of_field_eq {Q : MotionSpecification.{u,w} S D}
    (s : Q.Realizes Δ) (h : Γ = Δ) : P.DynamicallyEquivalent Q := by
  subst Δ
  intro I η
  exact (r.isMotion_iff_exists_lift η).symm.trans (s.isMotion_iff_exists_lift η)

include r in
/-- For faithful realizations on a fixed domain, dynamical equivalence is
equivalent to equality of evolution fields. -/
theorem dynamicallyEquivalent_iff_field_eq {Q : MotionSpecification.{u,w} S D}
    (s : Q.Realizes Δ) [Γ.HasLocalExistence] : P.DynamicallyEquivalent Q ↔ Γ = Δ := by
  rw [EvolutionField.eq_iff_same_motions]
  constructor
  · intro h I η
    exact (r.isMotion_iff_exists_lift η).trans
      ((h I η).trans (s.isMotion_iff_exists_lift η).symm)
  · intro h I η
    exact (r.isMotion_iff_exists_lift η).symm.trans
      ((h I η).trans (s.isMotion_iff_exists_lift η))

/-- Specifications faithfully realized by this same field have corresponding
native motions. This construction does not compare different state spaces. -/
def motionEquivTo {Q : MotionSpecification.{u,w} S D} (s : Q.Realizes Γ)
    (I : TimeInterval) : P.Motion I ≃ Q.Motion I :=
  (r.motionEquiv I).trans (s.motionEquiv I).symm

/-- The same-field correspondence preserves the actual normalized state curve. -/
theorem motionEquivTo_lift {Q : MotionSpecification.{u,w} S D} (s : Q.Realizes Γ)
    {I : TimeInterval} (γ : P.Motion I) :
    Q.lift (r.motionEquivTo s I γ).val = P.lift γ.val :=
  s.lift_ofEvolutionMotion (r.toEvolutionMotion γ)

/-- No other bijection can preserve these same state lifts. The native lift's
injectivity is what strengthens correspondence to uniqueness. -/
theorem motionEquivTo_unique {Q : MotionSpecification.{u,w} S D} (s : Q.Realizes Γ)
    (I : TimeInterval) (e : P.Motion I ≃ Q.Motion I)
    (he : ∀ γ, Q.lift (e γ).val = P.lift γ.val) : e = r.motionEquivTo s I := by
  apply Equiv.ext
  intro γ
  apply Subtype.ext
  exact Q.lift_injective I ((he γ).trans (r.motionEquivTo_lift s γ).symm)

/-- Dynamical equivalence supplies the same-field identification needed for the
canonical native-motion correspondence between faithful realizations. -/
def motionEquivOfEquivalent {Q : MotionSpecification.{u,w} S D} (s : Q.Realizes Δ)
    [Γ.HasLocalExistence]
    (h : P.DynamicallyEquivalent Q) (I : TimeInterval) : P.Motion I ≃ Q.Motion I :=
  r.motionEquivTo (((r.dynamicallyEquivalent_iff_field_eq s).mp h).symm ▸ s) I

/-- Even when the realizing fields were initially named separately, equivalent
specifications correspond through their original identical state trajectories. -/
theorem motionEquivOfEquivalent_lift {Q : MotionSpecification.{u,w} S D}
    (s : Q.Realizes Δ) [Γ.HasLocalExistence] (h : P.DynamicallyEquivalent Q) {I : TimeInterval} (γ : P.Motion I) :
    Q.lift (r.motionEquivOfEquivalent s h I γ).val = P.lift γ.val :=
  r.motionEquivTo_lift _ γ

/-- The lift-preserving equivalence is unique under the stated dynamical equivalence. -/
theorem motionEquivOfEquivalent_unique {Q : MotionSpecification.{u,w} S D}
    (s : Q.Realizes Δ) [Γ.HasLocalExistence] (h : P.DynamicallyEquivalent Q) (I : TimeInterval)
    (e : P.Motion I ≃ Q.Motion I)
    (he : ∀ γ, Q.lift (e γ).val = P.lift γ.val) :
    e = r.motionEquivOfEquivalent s h I := r.motionEquivTo_unique _ I e he

end Realizes
end MotionSpecification

namespace EvolutionModel

/-- A certified evolution model realizes a native specification when its field
has exactly the specified native motions and reconstructs every state motion.
The model itself supplies local existence and uniqueness. -/
abbrev Realizes (E : EvolutionModel.{u})
    (P : MotionSpecification.{u,v} E.stateSpace E.domain) : Prop :=
  P.Realizes E.field



namespace Realizes

variable {E : EvolutionModel.{u}}
  {P : MotionSpecification.{u,v} E.stateSpace E.domain} (r : E.Realizes P)

/-- Model realization gives the native-motion correspondence on the original interval. -/
def motionEquiv (I : TimeInterval) : P.Motion I ≃ E.Motion I :=
  (MotionSpecification.Realizes.motionEquiv r I).trans EvolutionModel.Motion.fieldEquiv.symm

/-- The correspondence retains the specified lift exactly. -/
@[simp] theorem motionEquiv_curve {I : TimeInterval} (γ : P.Motion I) :
    (r.motionEquiv I γ).curve = P.lift γ.val := rfl

include r in
/-- Every motion of the certified model has a unique native history satisfying its law. -/
theorem existsUnique_history {I : TimeInterval} (η : E.Motion I) :
    ∃! γ : P.History I, P.law γ ∧ P.lift γ = η.curve :=
  MotionSpecification.Realizes.existsUnique_history r η.toFieldMotion

end Realizes
end EvolutionModel

/-- Type-directed interpretation of the realization notation. Instances specify
the native motion family and its fixed lift; this interface adds no model data. -/
class RealizationRelation (α : Type u) (β : Type v) where
  /-- The realization relation for the specified operand types. -/
  relates : α → β → Prop

@[inherit_doc] scoped[AOCM] infix:50 " ⤇ " => RealizationRelation.relates

namespace MotionSpecification

variable {S : StateManifold.{u}} {D : StateDomain S}

/-- Internal typed realization on a fixed state manifold and domain. The witness
field has local existence and uniqueness, gives the supplied evolution model,
and realizes the prescribed native histories through their given lift. -/
def RealizedBy (P : MotionSpecification.{u,v} S D) (E : EvolutionModel.{u}) : Prop :=
  ∃ (Γ : EvolutionField D) (hE : Γ.HasLocalExistence) (hU : Γ.HasLocalUniqueness),
    E = EvolutionModel.ofData S ⟨D, Γ, hE, hU⟩ ∧ P.Realizes Γ

/-- A certified realizing field supplies a realization by its bundled model. -/
theorem Realizes.realizedBy {P : MotionSpecification.{u,v} S D}
    {Γ : EvolutionField D} [Γ.HasLocalExistence] [Γ.HasLocalUniqueness]
    (r : P.Realizes Γ) : P.RealizedBy (EvolutionModel.mk S D Γ) :=
  ⟨Γ, inferInstance, inferInstance, rfl, r⟩

/-- With state space, domain and native lift fixed, a realizing evolution model
is unique. This does not identify distinct mechanical data with identical dynamics. -/
theorem RealizedBy.unique_model {P : MotionSpecification.{u,v} S D}
    {E F : EvolutionModel.{u}} (r : P.RealizedBy E) (s : P.RealizedBy F) : E = F := by
  obtain ⟨Γ, hE, hU, rfl, hr⟩ := r
  obtain ⟨Δ, hE', hU', rfl, hs⟩ := s
  let := hE
  have hfield : Γ = Δ := hr.field_unique hs
  subst Δ
  rfl

/-- The reusable implementation helper also supports the direct realization notation. -/
instance : RealizationRelation EvolutionModel.{u} (MotionSpecification.{u,v} S D) :=
  ⟨fun E P => P.RealizedBy E⟩

end MotionSpecification

end AOCM
