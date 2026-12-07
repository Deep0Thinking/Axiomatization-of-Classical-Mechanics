/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.MaximalMotion
public import AOCM.Evolution.MotionSpecification

/-!
# Restriction and maximality under faithful realization

Native histories are compared through their prescribed time–state lifts. A
faithful realization transports genuine restrictions of integral curves and
preserves and reflects extensions, initial states and maximality. These results
add no data to a mechanical model and require no regularity of its field beyond
the local existence and uniqueness already supplied by the evolution model.

The last results also apply to correspondences between different state domains,
provided an injective state map relates their prescribed lifts pointwise.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

universe u v w x

namespace EvolutionModel.Motion

variable {E : EvolutionModel.{u}} {I J : TimeInterval}

/-- Restrict a motion to a nonempty open subinterval of its time domain. -/
def restrict (η : E.Motion J) (h : I.openSet ≤ J.openSet) : E.Motion I :=
  ofIntegralCurveOn (J.extend η.curve)
    (η.extend_isMIntegralCurveOn.mono h)
    (by
      intro t ht
      change E.domain.time (J.extend η.curve (⟨t, h ht⟩ : J.Point)) = t
      rw [J.extend_apply]
      exact η.time_eq ⟨t, h ht⟩)
    (fun t ht => η.extend_contMDiffAt ⟨t, h ht⟩)

/-- Restriction retains exactly the same state at every retained time. -/
@[simp] theorem restrict_curve (η : E.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    (η.restrict h).curve t = η.curve (TopologicalSpace.Opens.inclusion h t) :=
  J.extend_apply η.curve (TopologicalSpace.Opens.inclusion h t)

/-- The original motion extends its restriction. -/
theorem extends_restrict (η : E.Motion J) (h : I.openSet ≤ J.openSet) :
    η.Extends (η.restrict h) :=
  ⟨h, fun t => (η.restrict_curve h t).symm⟩

/-- An extension restricts to the original motion, not merely an equivalent curve. -/
theorem restrict_eq_of_extends (η : E.Motion J) (ξ : E.Motion I)
    (h : η.Extends ξ) : η.restrict h.choose = ξ := by
  apply ext
  intro t
  exact (η.restrict_curve h.choose t).trans (h.choose_spec t)

end EvolutionModel.Motion

namespace MotionSpecification.Motion

variable {S : StateManifold.{u}} {D : StateDomain S}
  {P : MotionSpecification.{u,v} S D} {I J : TimeInterval}

/-- A native motion reaches an admitted time–state through its prescribed lift. -/
def HasInitialState (γ : P.Motion I) (z : D.Point) : Prop :=
  ∃ t : I.Point, P.lift γ.val t = z

/-- A native motion extends another when its prescribed state history agrees
at every time of the smaller interval. -/
def Extends (δ : P.Motion J) (γ : P.Motion I) : Prop :=
  ∃ h : I.openSet ≤ J.openSet, ∀ t : I.Point,
    P.lift δ.val (TopologicalSpace.Opens.inclusion h t) = P.lift γ.val t

/-- A native motion is maximal when no native extension enlarges its interval. -/
def IsMaximal (γ : P.Motion I) : Prop :=
  ∀ (J : TimeInterval) (δ : P.Motion J), Extends δ γ → J.openSet = I.openSet

end MotionSpecification.Motion

namespace EvolutionModel.Realizes

variable {E : EvolutionModel.{u}}
  {P : MotionSpecification.{u,v} E.stateSpace E.domain} (r : E.Realizes P)
  {I J : TimeInterval}

/-- Realization preserves and reflects initial time–states. -/
theorem motionEquiv_hasInitialState_iff (γ : P.Motion I) (z : E.domain.Point) :
    (r.motionEquiv I γ).HasInitialState z ↔
      MotionSpecification.Motion.HasInitialState γ z := Iff.rfl

/-- Realization preserves and reflects equality on a smaller time interval. -/
theorem motionEquiv_extends_iff (δ : P.Motion J) (γ : P.Motion I) :
    (r.motionEquiv J δ).Extends (r.motionEquiv I γ) ↔
      MotionSpecification.Motion.Extends δ γ := Iff.rfl

/-- Reconstruction of every evolution motion makes maximality equivalent in
the native and evolution families, including all possible extension intervals. -/
theorem motionEquiv_isMaximal_iff (γ : P.Motion I) :
    (r.motionEquiv I γ).IsMaximal ↔ MotionSpecification.Motion.IsMaximal γ := by
  constructor
  · intro h J δ hδ
    exact h J (r.motionEquiv J δ) ((r.motionEquiv_extends_iff δ γ).mpr hδ)
  · intro h J ξ hξ
    let δ := (r.motionEquiv J).symm ξ
    have hδ : r.motionEquiv J δ = ξ := (r.motionEquiv J).apply_symm_apply ξ
    apply h J δ
    apply (r.motionEquiv_extends_iff δ γ).mp
    simpa only [hδ] using hξ

/-- The unique native restriction reconstructed from the actual restricted
evolution motion. No restriction operation is supplied as extra model data. -/
def restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet) : P.Motion I :=
  (r.motionEquiv I).symm ((r.motionEquiv J γ).restrict h)

/-- The native restriction has the literal restricted state history. -/
@[simp] theorem lift_restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet)
    (t : I.Point) :
    P.lift (r.restrict γ h).val t =
      P.lift γ.val (TopologicalSpace.Opens.inclusion h t) := by
  have he := congrArg (fun η : E.Motion I => η.curve t)
    ((r.motionEquiv I).apply_symm_apply ((r.motionEquiv J γ).restrict h))
  exact he.trans ((r.motionEquiv J γ).restrict_curve h t)

/-- Native restriction commutes with the realization equivalence. -/
theorem motionEquiv_restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    r.motionEquiv I (r.restrict γ h) = (r.motionEquiv J γ).restrict h :=
  (r.motionEquiv I).apply_symm_apply _

/-- The original native motion extends its reconstructed restriction. -/
theorem extends_restrict (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    MotionSpecification.Motion.Extends γ (r.restrict γ h) :=
  ⟨h, fun t => (r.lift_restrict γ h t).symm⟩

/-- Injectivity of the prescribed lift makes the native restriction unique. -/
theorem restrict_unique (γ : P.Motion J) (h : I.openSet ≤ J.openSet)
    (δ : P.Motion I)
    (hδ : ∀ t : I.Point,
      P.lift δ.val t = P.lift γ.val (TopologicalSpace.Opens.inclusion h t)) :
    δ = r.restrict γ h := by
  apply Subtype.ext
  apply P.lift_injective I
  apply ContMDiffMap.ext
  intro t
  exact (hδ t).trans (r.lift_restrict γ h t).symm

include r in
/-- Every admitted state has a maximal native motion, and every native motion
through that state is its restriction. -/
theorem exists_maximal_native_motion_extending_all (z : E.domain.Point) :
    ∃ (I : TimeInterval) (γ : P.Motion I),
      MotionSpecification.Motion.HasInitialState γ z ∧
      MotionSpecification.Motion.IsMaximal γ ∧
      ∀ (J : TimeInterval) (δ : P.Motion J),
        MotionSpecification.Motion.HasInitialState δ z →
          MotionSpecification.Motion.Extends γ δ := by
  obtain ⟨I, η, hz, hm, he⟩ := E.exists_maximal_motion_extending_all z
  let γ := (r.motionEquiv I).symm η
  have hγ : r.motionEquiv I γ = η := (r.motionEquiv I).apply_symm_apply η
  refine ⟨I, γ, (r.motionEquiv_hasInitialState_iff γ z).mp ?_,
    (r.motionEquiv_isMaximal_iff γ).mp ?_, ?_⟩
  · simpa only [hγ] using hz
  · simpa only [hγ] using hm
  · intro J δ hδ
    apply (r.motionEquiv_extends_iff γ δ).mp
    rw [hγ]
    exact he J (r.motionEquiv J δ) ((r.motionEquiv_hasInitialState_iff δ z).mpr hδ)

end EvolutionModel.Realizes

namespace EvolutionModel.Realizes

variable {E : EvolutionModel.{u}} {F : EvolutionModel.{w}}
  {P : MotionSpecification.{u,v} E.stateSpace E.domain}
  {Q : MotionSpecification.{w,x} F.stateSpace F.domain}
  (r : E.Realizes P) (s : F.Realizes Q)

/-- A pointwise state correspondence commutes with the uniquely reconstructed
native restrictions on the two models. -/
theorem nativeMotionEquiv_restrict
    (e : ∀ I : TimeInterval, P.Motion I ≃ Q.Motion I)
    (f : E.domain.Point → F.domain.Point)
    (he : ∀ (I : TimeInterval) (γ : P.Motion I) (t : I.Point),
      Q.lift (e I γ).val t = f (P.lift γ.val t))
    {I J : TimeInterval} (γ : P.Motion J) (h : I.openSet ≤ J.openSet) :
    e I (r.restrict γ h) = s.restrict (e J γ) h := by
  apply Subtype.ext
  apply Q.lift_injective I
  apply ContMDiffMap.ext
  intro t
  exact (he I (r.restrict γ h) t).trans
    ((congrArg f (r.lift_restrict γ h t)).trans
      ((he J γ _).symm.trans (s.lift_restrict (e J γ) h t).symm))

end EvolutionModel.Realizes

namespace MotionSpecification

variable {S : StateManifold.{u}} {D : StateDomain S}
  {T : StateManifold.{w}} {U : StateDomain T}
  {P : MotionSpecification.{u,v} S D} {Q : MotionSpecification.{w,x} T U}
  (e : ∀ I : TimeInterval, P.Motion I ≃ Q.Motion I)
  (f : D.Point → U.Point) (hf : Function.Injective f)
  (he : ∀ (I : TimeInterval) (γ : P.Motion I) (t : I.Point),
    Q.lift (e I γ).val t = f (P.lift γ.val t))
  {I J : TimeInterval}

include hf he in
/-- A correspondence through an injective state map preserves and reflects
the occurrence of corresponding initial states. -/
theorem motionEquiv_hasInitialState_iff_of_lift (γ : P.Motion I) (z : D.Point) :
    Motion.HasInitialState (e I γ) (f z) ↔ Motion.HasInitialState γ z := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, hf ((he I γ t).symm.trans ht)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (he I γ t).trans (congrArg f ht)⟩

include f hf he in
/-- An injective pointwise state correspondence preserves and reflects
extensions, even when its source and target state domains differ. -/
theorem motionEquiv_extends_iff_of_lift (δ : P.Motion J) (γ : P.Motion I) :
    Motion.Extends (e J δ) (e I γ) ↔ Motion.Extends δ γ := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun t => hf ?_⟩
    exact (he J δ _).symm.trans ((hh t).trans (he I γ t))
  · rintro ⟨h, hh⟩
    refine ⟨h, fun t => ?_⟩
    exact (he J δ _).trans ((congrArg f (hh t)).trans (he I γ t).symm)

include f hf he in
/-- Surjectivity on every time interval transfers all possible extensions;
maximality is relative to the two fixed domains compared by the state map. -/
theorem motionEquiv_isMaximal_iff_of_lift (γ : P.Motion I) :
    Motion.IsMaximal (e I γ) ↔ Motion.IsMaximal γ := by
  constructor
  · intro h J δ hδ
    exact h J (e J δ) ((motionEquiv_extends_iff_of_lift e f hf he δ γ).mpr hδ)
  · intro h J ξ hξ
    let δ := (e J).symm ξ
    have hδ : e J δ = ξ := (e J).apply_symm_apply ξ
    apply h J δ
    apply (motionEquiv_extends_iff_of_lift e f hf he δ γ).mp
    simpa only [hδ] using hξ

end MotionSpecification

end AOCM
