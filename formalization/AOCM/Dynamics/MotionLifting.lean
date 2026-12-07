/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.CurveRegularity
public import AOCM.Kinematics.TimeInterval

/-!
# Integral curves and configuration histories

Configuration–evolution motion correspondence. A normalized state integral curve determines
exactly one configuration motion. All regularity and derivative conditions
refer to the actual admitted manifold and the original open time interval.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

/-- The hypotheses on the state curve for configuration reconstruction. -/
structure NormalizedIntegralCurve (M : MechanicalModel) (I : TimeInterval) where
  curve : ContMDiffMap 𝓘(ℝ, ℝ) M.configuration.evolutionModel I.Point M.domain.Point 1
  equation : ∀ t : I.Point,
    mfderiv 𝓘(ℝ, ℝ) M.configuration.evolutionModel curve t (1 : ℝ) =
      M.law.toFun (curve t)
  time_eq : ∀ t : I.Point, M.domain.time (curve t) = t.val

namespace NormalizedIntegralCurve

variable {M : MechanicalModel} {I : TimeInterval}

set_option backward.isDefEq.respectTransparency false in
/-- The interval-subtype equation gives mathlib's local integral-curve equation. -/
theorem extend_isMIntegralCurveAt (η : NormalizedIntegralCurve M I) (t : I.Point) :
    IsMIntegralCurveAt (I.extend η.curve) M.law.toFun (t : ℝ) := by
  filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
  let u : I.Point := ⟨s, hs⟩
  have he := ((I.contMDiffAt_extend_iff η.curve u).mpr (η.curve.contMDiff u)).mdifferentiableAt
    (by simp)
  apply he.hasMFDerivAt.congr_mfderiv
  rw [I.mfderiv_extend η.curve u (η.curve.contMDiff u)]
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  have hv := η.equation u
  have hr : r = r • (1 : ℝ) := by simp
  conv_lhs => rw [hr]
  rw [map_smul, hv]
  change r • M.law.toFun (η.curve u) = r • M.law.toFun (I.extend η.curve (u : ℝ))
  rw [I.extend_apply]

/-- The state curve is C² by its equation and the field's C¹ regularity. -/
theorem contMDiff_two (η : NormalizedIntegralCurve M I) :
    ContMDiff 𝓘(ℝ, ℝ) M.configuration.evolutionModel 2 η.curve := by
  intro t
  exact (I.contMDiffAt_extend_iff η.curve t).mp
    (integralCurve_contMDiffAt_two M.law.regular (η.extend_isMIntegralCurveAt t))

/-- Projection of the state curve is the reconstructed C² configuration history. -/
def history (η : NormalizedIntegralCurve M I) : ConfigurationHistory M.configuration I :=
  ⟨fun t => M.domain.configuration (η.curve t),
    ((contMDiff_infty.mp M.domain.configuration_smooth) 2).comp η.contMDiff_two⟩

@[simp] theorem history_apply (η : NormalizedIntegralCurve M I) (t : I.Point) :
    η.history t = M.domain.configuration (η.curve t) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The recorded velocity equals the derivative of the reconstructed history. -/
theorem history_velocity (η : NormalizedIntegralCurve M I) (t : I.Point) :
    η.history.velocity t = M.domain.velocity (η.curve t) := by
  have hπ := M.domain.configuration_smooth.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hη := η.curve.contMDiff.mdifferentiable (by simp : (1 : ℕ∞ω) ≠ 0)
  change mfderiv 𝓘(ℝ, ℝ) M.configuration.model
    (M.domain.configuration ∘ η.curve) t (1 : ℝ) = _
  rw [mfderiv_comp t (hπ (η.curve t)) (hη t)]
  change mfderiv M.configuration.evolutionModel M.configuration.model
    M.domain.configuration (η.curve t)
    (mfderiv 𝓘(ℝ, ℝ) M.configuration.evolutionModel η.curve t (1 : ℝ)) = _
  rw [η.equation, M.law.configuration_component]

/-- Time normalization and the second-order condition recover the whole state. -/
theorem history_state (η : NormalizedIntegralCurve M I) (t : I.Point) :
    η.history.stateHistory t = (η.curve t).val := by
  change M.configuration.state t.val (M.domain.configuration (η.curve t))
    (η.history.velocity t) = _
  rw [η.history_velocity, ← η.time_eq t]
  rfl

/-- The reconstructed history stays in the admitted domain. -/
def admissibleHistory (η : NormalizedIntegralCurve M I) : AdmissibleHistory M.domain I :=
  ⟨η.history, fun t => by rw [η.history_state]; exact (η.curve t).property⟩

@[simp] theorem admissibleHistory_stateHistory (η : NormalizedIntegralCurve M I) :
    η.admissibleHistory.stateHistory = η.curve := by
  funext t
  apply Subtype.ext
  exact η.history_state t

/-- The reconstructed history satisfies the paper's motion equation. -/
def toMotion (η : NormalizedIntegralCurve M I) : Motion M I where
  admissibleHistory := η.admissibleHistory
  equation := by
    intro t
    rw [η.admissibleHistory_stateHistory]
    exact η.equation t

@[simp] theorem toMotion_stateHistory (η : NormalizedIntegralCurve M I) :
    η.toMotion.admissibleHistory.stateHistory = η.curve :=
  η.admissibleHistory_stateHistory

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a normalized mathlib integral curve to its open time interval. -/
def ofIntegralCurveOn (η : ℝ → M.domain.Point)
    (hη : IsMIntegralCurveOn η M.law.toFun I.openSet)
    (htime : ∀ t ∈ I.openSet, M.domain.time (η t) = t) :
    NormalizedIntegralCurve M I where
  curve := ⟨fun t => η t, fun t =>
    contMDiffAt_subtype_iff.mpr
      ((integralCurve_contMDiffAt_two M.law.regular
        (hη.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property))).of_le (by norm_num))⟩
  equation := by
    intro t
    have hd := (hη.isMIntegralCurveAt (I.openSet.isOpen.mem_nhds t.property)).hasMFDerivAt
    have hc := hd.comp t (I.hasMFDerivAt_val t)
    have he := congrArg (fun f => f (1 : ℝ)) hc.mfderiv
    convert! he using 1
    change M.law.toFun (η t) = (1 : ℝ) • M.law.toFun (η t)
    exact (one_smul ℝ _).symm
  time_eq := fun t => htime t t.property

end NormalizedIntegralCurve

namespace Motion

variable {M : MechanicalModel} {I : TimeInterval}

/-- A motion supplies a normalized C¹ state integral curve. -/
def toIntegralCurve (γ : Motion M I) : NormalizedIntegralCurve M I where
  curve := ⟨γ.admissibleHistory.stateHistory, γ.admissibleHistory.stateHistory_contMDiff⟩
  equation := γ.equation
  time_eq := γ.admissibleHistory.stateHistory_time

@[ext] theorem ext {γ δ : Motion M I}
    (h : ∀ t, γ.admissibleHistory.history t = δ.admissibleHistory.history t) : γ = δ := by
  have hh : γ.admissibleHistory.history = δ.admissibleHistory.history :=
    ContMDiffMap.ext h
  cases γ with | mk γ hγ =>
    cases δ with | mk δ hδ =>
      cases γ with | mk γ hγa =>
        cases δ with | mk δ hδa =>
          dsimp at hh
          subst δ
          rfl

@[simp] theorem toIntegralCurve_toMotion (γ : Motion M I) :
    γ.toIntegralCurve.toMotion = γ := by
  apply Motion.ext
  intro t
  rfl

end Motion

/-- Configuration reconstruction: exactly one configuration motion lifts to a given normalized
state integral curve. Its configuration is the configuration projection. -/
theorem existsUnique_motion_of_normalizedIntegralCurve
    {M : MechanicalModel} {I : TimeInterval} (η : NormalizedIntegralCurve M I) :
    ∃! γ : Motion M I, γ.admissibleHistory.stateHistory = η.curve := by
  refine ⟨η.toMotion, η.toMotion_stateHistory, ?_⟩
  intro γ hγ
  apply Motion.ext
  intro t
  have ht := congrArg (fun f : I.Point → M.domain.Point =>
    M.domain.configuration (f t)) hγ
  exact ht

end AOCM
