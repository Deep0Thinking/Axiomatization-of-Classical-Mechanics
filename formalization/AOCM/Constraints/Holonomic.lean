/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicProjection
public import AOCM.Force.HistoryOperations
public import AOCM.Lagrangian.Natural

/-!
# Ideal holonomic constraints and ambient–intrinsic motion
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)

def appliedAlong {I : TimeInterval} (γ : AdmissibleHistory C.domain I) (t : I.Point) :
    C.ambient.Covector ((C.constraint.mapHistory γ.history) t) := C.applied (γ.stateHistory t)

/-- The continuous ideal reaction is an existentially quantified covector history. -/
def IsIdealMotion {I : TimeInterval} (γ : AdmissibleHistory C.domain I) : Prop :=
  HolonomicNewtonianPrinciple C.constraint C.ambientMetric C.applied γ

def reactionValue {I : TimeInterval} (γ : AdmissibleHistory C.domain I) (t : I.Point) :
    C.ambient.Covector ((C.constraint.mapHistory γ.history) t) :=
  C.ambientMetric.flat ((C.constraint.mapHistory γ.history) t)
    (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) -
      C.appliedAlong γ t

/-- The original applied covectors evaluated on the admitted history. -/
def appliedHistory {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    ForceHistory (C.constraint.mapHistory γ.history) where
  toFun := C.appliedAlong γ
  continuous := C.regular.continuous.comp γ.stateHistory_contMDiff.continuous

/-- The candidate reaction is an actual continuous covector history. -/
def reactionHistory {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    ForceHistory (C.constraint.mapHistory γ.history) :=
  (C.ambientMetric.reconstructedForce C.ambientMetric.leviCivita
    (C.constraint.mapHistory γ.history)).sub (C.appliedHistory γ)

/-- Both virtual-work and intrinsic Newton formulations. -/
theorem ideal_iff_intrinsic {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    (C.IsIdealMotion γ ↔ ∀ t, C.constraint.IsIdealReaction (γ.history t) (C.reactionValue γ t)) ∧
    (C.IsIdealMotion γ ↔ γ.IsMotion C.model.law) := by
  have hr : C.IsIdealMotion γ ↔ ∀ t, C.constraint.IsIdealReaction (γ.history t) (C.reactionValue γ t) := by
    constructor
    · rintro ⟨ρ, hρ⟩ t
      have he : C.reactionValue γ t = ρ.toFun t := by
        unfold reactionValue
        apply sub_eq_iff_eq_add.mpr
        simpa only [appliedAlong, add_comm] using (hρ t).2
      rw [he]
      exact (hρ t).1
    · intro hρ
      refine ⟨C.reactionHistory γ, fun t => ⟨hρ t, ?_⟩⟩
      change C.ambientMetric.flat _ _ = C.appliedAlong γ t + (C.ambientMetric.flat _ _ - C.appliedAlong γ t)
      abel
  refine ⟨hr, hr.trans ?_⟩
  rw [C.newtonianModel.isMotion_iff_Newton]
  apply forall_congr'
  intro t
  constructor
  · intro hρ
    apply ContinuousLinearMap.ext
    intro w
    have hw := congrArg (fun α => α w) hρ
    change (C.ambientMetric.form (C.constraint.toFun (γ.history t))
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t)
        (C.constraint.differential (γ.history t) w) -
      C.appliedAlong γ t (C.constraint.differential (γ.history t) w)) = 0 at hw
    rw [C.constraint.induced_acceleration C.ambientMetric γ.history t w] at hw
    exact sub_eq_zero.mp hw
  · intro hn
    apply ContinuousLinearMap.ext
    intro w
    have hw := congrArg (fun α => α w) hn
    change C.ambientMetric.form (C.constraint.toFun (γ.history t))
        (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t)
        (C.constraint.differential (γ.history t) w) -
      C.appliedAlong γ t (C.constraint.differential (γ.history t) w) = 0
    rw [C.constraint.induced_acceleration C.ambientMetric γ.history t w]
    exact sub_eq_zero.mpr hw

omit [Fact (1 ≤ n)] in
/-- Uniqueness of the ambient reaction is an algebraic consequence of the ambient equation. -/
theorem reaction_unique {I : TimeInterval} (γ : AdmissibleHistory C.domain I)
    (ρ : ForceHistory (C.constraint.mapHistory γ.history))
    (hρ : ∀ t, C.ambientMetric.flat ((C.constraint.mapHistory γ.history) t)
      (C.ambientMetric.leviCivita.acceleration (C.constraint.mapHistory γ.history) t) =
        C.appliedAlong γ t + ρ.toFun t) (t : I.Point) :
    ρ.toFun t = C.reactionValue γ t := by
  unfold reactionValue
  rw [hρ t]
  abel

/-- Maximality and extension of every other ideal motion. -/
theorem maximal_ideal_extending_all (z₀ : C.domain.Point) :
    ∃ (I : TimeInterval) (γ : AdmissibleHistory C.domain I),
      C.IsIdealMotion γ ∧ (∃ t, γ.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : AdmissibleHistory C.domain J),
        C.IsIdealMotion δ → (∃ t, δ.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ I.openSet, ∀ t : J.Point, γ.history (Set.inclusion h t) = δ.history t := by
  obtain ⟨I, γ, hi, _, he⟩ := exists_maximal_motion_extending_all C.model z₀
  refine ⟨I, γ.admissibleHistory, (C.ideal_iff_intrinsic γ.admissibleHistory).2.mpr γ.equation, hi, ?_⟩
  intro J δ hd hs
  exact he J ⟨δ, (C.ideal_iff_intrinsic δ).2.mp hd⟩ hs

/-- The unique maximal ideal history through the specified state. -/
theorem unique_maximal_ideal_motion (z₀ : C.domain.Point) :
    ∃! p : (I : TimeInterval) × AdmissibleHistory C.domain I,
      C.IsIdealMotion p.2 ∧ (∃ t, p.2.stateHistory t = z₀) ∧
      ∀ (J : TimeInterval) (δ : AdmissibleHistory C.domain J),
        C.IsIdealMotion δ → (∃ t, δ.stateHistory t = z₀) →
          ∃ h : J.openSet ≤ p.1.openSet,
            ∀ t : J.Point, p.2.history (Set.inclusion h t) = δ.history t := by
  obtain ⟨I, γ, hinit, _, hext⟩ := exists_maximal_motion_extending_all C.model z₀
  have hγ := (C.ideal_iff_intrinsic γ.admissibleHistory).2.mpr γ.equation
  refine ⟨⟨I, γ.admissibleHistory⟩, ⟨hγ, hinit, ?_⟩, ?_⟩
  · intro J δ hδ hi
    exact hext J ⟨δ, (C.ideal_iff_intrinsic δ).2.mp hδ⟩ hi
  · rintro ⟨J, δ⟩ ⟨hδ, hi, huniv⟩
    obtain ⟨hJI, he⟩ := hext J ⟨δ, (C.ideal_iff_intrinsic δ).2.mp hδ⟩ hi
    obtain ⟨hIJ, _⟩ := huniv I γ.admissibleHistory hγ hinit
    have hIJ' : I = J := TimeInterval.ext (le_antisymm hIJ hJI)
    cases hIJ'
    have hδγ : δ = γ.admissibleHistory := by
      apply AdmissibleHistory.ext
      intro t
      exact (he t).symm
    cases hδγ
    rfl

/-- The ambient potential pulled back through the holonomic embedding. -/
def pullPotential (V : SmoothPotential C.ambient) : SmoothPotential C.configuration :=
  ⟨fun tq => V (tq.1, C.constraint.toFun tq.2),
    V.contMDiff.comp (contMDiff_fst.prodMk (C.constraint.embedding.contMDiff.comp contMDiff_snd))⟩

omit [Fact (1 ≤ n)] in
/-- The actual configuration differential of the pulled-back potential. -/
theorem pullPotential_differential (V : SmoothPotential C.ambient) (t : ℝ) (q : C.configuration.Carrier) :
    (C.pullPotential V).toPotential.configurationDifferential t q =
      (V.toPotential.configurationDifferential t (C.constraint.toFun q)).comp (C.constraint.differential q) := by
  rw [(C.pullPotential V).configurationDifferential_eq_mfderiv, V.configurationDifferential_eq_mfderiv]
  have hV : MDifferentiable C.ambient.model 𝓘(ℝ, ℝ) (fun r => V (t, r)) :=
    (V.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  exact mfderiv_comp q (hV (C.constraint.toFun q)) (C.constraint.embedding.contMDiff.mdifferentiable (by simp) q)

theorem natural_reduction (V : SmoothPotential C.ambient)
    (hV : ∀ z, C.applied z = -V.toPotential.configurationDifferential
      (C.domain.time z) (C.constraint.toFun (C.domain.configuration z)))
    {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔ (C.metric.naturalLagrangian (C.pullPotential V) C.domain).IsStationary γ := by
  have hf : C.inducedForce = (C.pullPotential V).conservativeForce C.domain := by
    apply GeneralizedForceLaw.ext
    funext z
    apply ContinuousLinearMap.ext
    intro w
    change C.applied z (C.constraint.differential (C.domain.configuration z) w) =
      -(C.pullPotential V).toPotential.configurationDifferential (C.domain.time z) (C.domain.configuration z) w
    rw [hV z, C.pullPotential_differential]
    rfl
  rw [(C.ideal_iff_intrinsic γ).2,
    ← (C.metric.naturalLagrangian (C.pullPotential V) C.domain).dynamics_stationary
      (C.metric.natural_regular (C.pullPotential V) C.domain) γ,
    C.metric.newton_lagrange, ← hf]
  rfl
end HolonomicNewtonianModel
end AOCM
