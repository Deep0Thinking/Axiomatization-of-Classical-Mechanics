/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.Continuation
public import AOCM.Models.Cartesian
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Finite-time blow-up: smooth incomplete dynamics

The paper's finite-time blow-up example (`atlas:3.ex2`). The real line is represented by the one-dimensional Euclidean
configuration space, with its explicit continuous linear equivalence to ℝ.
The acceleration is smooth on the entire state space; the finite endpoint
comes from the motion, not an artificial restriction of the evolution domain.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace AOCM.Blowup

abbrev Line := Cartesian.Space 1

/-- The scalar coordinate on the one-dimensional Euclidean configuration space. -/
def realCoordinate : Line ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))

/-- The full half-line up to the singular time. -/
def interval : TimeInterval :=
  ⟨⟨Iio 1, isOpen_Iio⟩, ⟨0, by norm_num⟩, ordConnected_Iio⟩

def scalar (t : ℝ) : ℝ := (1 - t)⁻¹

theorem scalar_contDiffAt {t : ℝ} (ht : t < 1) : ContDiffAt ℝ ∞ scalar t :=
  (contDiffAt_const.sub contDiffAt_id).inv (by dsimp; linarith)

set_option backward.isDefEq.respectTransparency false in
theorem scalar_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt scalar ((1 - t)⁻¹ ^ 2) t := by
  convert! (((hasDerivAt_id t).const_sub 1).inv (show 1 - t ≠ 0 by linarith)) using 1
  simp [inv_pow]

theorem scalar_velocity_hasDerivAt {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => (1 - s)⁻¹ ^ 2) (2 * scalar t ^ 3) t := by
  convert! (scalar_hasDerivAt ht).pow 2 using 1
  dsimp [scalar]
  ring

def scalarHistory : IntervalCoordinates.History interval ℝ :=
  ⟨scalar ∘ Subtype.val, fun t => contMDiffAt_subtype_iff.mpr
    ((contDiffAt_infty.mp (scalar_contDiffAt t.property)) 2).contMDiffAt⟩

theorem extend_scalarHistory (t : interval.Point) :
    interval.extend scalarHistory =ᶠ[𝓝 (t : ℝ)] scalar := by
  filter_upwards [isOpen_Iio.mem_nhds t.property] with s hs
  change interval.extend scalarHistory (⟨s, hs⟩ : interval.Point) = _
  rw [interval.extend_apply]
  rfl

theorem scalar_velocity (t : interval.Point) :
    IntervalCoordinates.velocity scalarHistory t = (1 - t.val)⁻¹ ^ 2 := by
  rw [IntervalCoordinates.velocity_eq_deriv, (extend_scalarHistory t).deriv_eq]
  exact (scalar_hasDerivAt t.property).deriv

theorem scalar_acceleration (t : interval.Point) :
    IntervalCoordinates.acceleration scalarHistory t = 2 * scalar t.val ^ 3 := by
  rw [IntervalCoordinates.acceleration_eq_deriv, (extend_scalarHistory t).deriv.deriv_eq]
  have he : deriv scalar =ᶠ[𝓝 (t : ℝ)] (fun s => (1 - s)⁻¹ ^ 2) := by
    filter_upwards [isOpen_Iio.mem_nhds t.property] with s hs
    exact (scalar_hasDerivAt hs).deriv
  rw [he.deriv_eq]
  exact (scalar_velocity_hasDerivAt t.property).deriv

/-- The candidate configuration history in the actual configuration manifold. -/
def history : IntervalCoordinates.History interval Line :=
  ⟨fun t => realCoordinate.symm (scalarHistory t),
    realCoordinate.symm.contDiff.contMDiff.comp scalarHistory.contMDiff⟩

theorem history_velocity (t : interval.Point) :
    IntervalCoordinates.velocity history t =
      realCoordinate.symm (IntervalCoordinates.velocity scalarHistory t) := by
  exact (IntervalCoordinates.linearMap_mfderiv scalarHistory
    (scalarHistory.contMDiff.of_le (by norm_num)) realCoordinate.symm.toContinuousLinearMap t).symm

theorem history_acceleration (t : interval.Point) :
    IntervalCoordinates.acceleration history t =
      realCoordinate.symm (IntervalCoordinates.acceleration scalarHistory t) := by
  unfold IntervalCoordinates.acceleration
  rw [show IntervalCoordinates.velocity history = fun t =>
    realCoordinate.symm (IntervalCoordinates.velocity scalarHistory t) from funext history_velocity]
  exact (IntervalCoordinates.linearMap_mfderiv (IntervalCoordinates.velocity scalarHistory)
    (IntervalCoordinates.velocity_contMDiff scalarHistory)
    realCoordinate.symm.toContinuousLinearMap t).symm

/-- The acceleration 2q³, expressed using the explicit scalar coordinate. -/
def acceleration (z : Coordinates.State Line) : Line :=
  realCoordinate.symm (2 * (realCoordinate z.2.1) ^ 3)

theorem acceleration_smooth : ContDiff ℝ ∞ acceleration :=
  realCoordinate.symm.contDiff.comp
    (contDiff_const.mul ((realCoordinate.contDiff.comp contDiff_snd.fst).pow 3))

def model : MechanicalModel := Cartesian.model 1 acceleration (acceleration_smooth.of_le (by norm_num))

theorem full_domain : model.domain.openSet = ⊤ := rfl

/-- The actual intrinsic field is smooth, not merely C¹. -/
theorem law_smooth : ContMDiff model.configuration.evolutionModel
    model.configuration.evolutionModel.tangent ∞
    (fun z => (⟨z, model.law.toFun z⟩ : TangentBundle model.configuration.evolutionModel model.domain.Point)) :=
  (Cartesian.chart 1).pullbackField_regular (Cartesian.chart_covers 1) (⊤ : ℕ∞) acceleration acceleration_smooth

theorem history_equation (t : interval.Point) :
    IntervalCoordinates.acceleration history t = acceleration (IntervalCoordinates.stateHistory history t) := by
  rw [history_acceleration, scalar_acceleration]
  simp [acceleration, IntervalCoordinates.stateHistory, history, scalarHistory]
  rfl

/-- The explicit solution is a motion of the bundled full-domain model. -/
def motion : Motion model interval :=
  Cartesian.motion 1 history acceleration (acceleration_smooth.of_le (by norm_num)) history_equation

/-- The paper's initial state (0,(1,1)). -/
def initialState : model.domain.Point :=
  ⟨model.configuration.state 0 (realCoordinate.symm 1) (realCoordinate.symm 1), Set.mem_univ _⟩

set_option backward.isDefEq.respectTransparency false in
theorem motion_initialState : motion.HasInitialState initialState := by
  refine ⟨⟨0, by change (0 : ℝ) < 1; norm_num⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Bundle.TotalSpace.ext
    · change realCoordinate.symm (scalar 0) = realCoordinate.symm 1
      norm_num [scalar]
    · apply heq_of_eq
      change IntervalCoordinates.velocity history ⟨0, by change (0 : ℝ) < 1; norm_num⟩ = realCoordinate.symm 1
      rw [history_velocity, scalar_velocity]
      norm_num

/-- The motion's scalar configuration is the reciprocal formula in the paper. -/
theorem motion_position (t : interval.Point) :
    realCoordinate (motion.admissibleHistory.history t) = scalar t.val :=
  realCoordinate.apply_symm_apply _

/-- The explicit configuration diverges as physical time approaches 1 from below. -/
theorem scalar_tendsto_atTop : Tendsto scalar (𝓝[<] (1 : ℝ)) atTop := by
  have hc : ContinuousAt (fun t : ℝ => 1 - t) 1 := continuousAt_const.sub continuousAt_id
  have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (0 : ℝ) < 1 - t
      change t < (1 : ℝ) at ht
      linarith
  exact tendsto_inv_nhdsGT_zero.comp h

/-- Even a continuous real-valued extension through the endpoint is impossible. -/
theorem no_continuous_extension (f : ℝ → ℝ) (hf : ContinuousAt f 1)
    (hmatch : ∀ t < 1, f t = scalar t) : False := by
  have he : f =ᶠ[𝓝[<] (1 : ℝ)] scalar := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hmatch t ht
  have htop : Tendsto f (𝓝[<] (1 : ℝ)) atTop := scalar_tendsto_atTop.congr' he.symm
  exact not_tendsto_nhds_of_tendsto_atTop htop _ (hf.tendsto.mono_left nhdsWithin_le_nhds)

set_option backward.isDefEq.respectTransparency false in
/-- An extension of this model motion cannot contain the singular time. -/
theorem extension_excludes_one {J : TimeInterval} (δ : Motion model J)
    (hδ : δ.Extends motion) : (1 : ℝ) ∉ J.openSet := by
  intro h1
  obtain ⟨hle, heq⟩ := hδ
  let f : ℝ → ℝ := realCoordinate ∘ J.extend δ.admissibleHistory.history
  have hc := (J.contMDiffAt_extend_iff δ.admissibleHistory.history
    (⟨1, h1⟩ : J.Point)).mpr (δ.admissibleHistory.history.contMDiff ⟨1, h1⟩)
  have hf : ContinuousAt f 1 := realCoordinate.continuous.continuousAt.comp hc.continuousAt
  apply no_continuous_extension f hf
  intro t ht
  have he : J.extend δ.admissibleHistory.history t = motion.admissibleHistory.history ⟨t, ht⟩ := by
    change J.extend δ.admissibleHistory.history
      ((TopologicalSpace.Opens.inclusion hle (⟨t, ht⟩ : interval.Point)) : ℝ) = _
    rw [J.extend_apply]
    exact heq ⟨t, ht⟩
  change realCoordinate (J.extend δ.admissibleHistory.history t) = scalar t
  exact (congrArg realCoordinate he).trans (motion_position ⟨t, ht⟩)

/-- The half-line (-∞,1) is the complete maximal domain of the explicit motion. -/
theorem motion_maximal : motion.IsMaximal := by
  intro J δ hδ
  apply le_antisymm
  · intro t ht
    change t < (1 : ℝ)
    by_contra h
    have h0 : (0 : ℝ) ∈ J.openSet := hδ.choose (show (0 : ℝ) ∈ interval.openSet by
      change (0 : ℝ) < 1; norm_num)
    exact extension_excludes_one δ hδ
      (J.ordConnected.out h0 ht ⟨by norm_num, le_of_not_gt h⟩)
  · exact hδ.choose

/-- The canonical maximal-motion construction selects exactly the same domain. -/
theorem maximal_interval : (MaximalMotion.interval model initialState).openSet = interval.openSet :=
  motion_maximal _ (MaximalMotion.motion model initialState)
    (MaximalMotion.extends_every_motion model initialState motion motion_initialState)

/-- Smooth full-domain dynamics need not be complete. -/
theorem not_complete : ¬ model.IsComplete := by
  intro hc
  have h := hc initialState
  rw [maximal_interval] at h
  have h1 : (1 : ℝ) ∈ interval.openSet := by rw [h]; trivial
  exact (lt_irrefl (1 : ℝ)) h1

/-- A concrete counterexample to completeness for smooth full-domain models. -/
theorem exists_smooth_incomplete_model : ∃ M : MechanicalModel.{0},
    M.domain.openSet = ⊤ ∧
    ContMDiff M.configuration.evolutionModel M.configuration.evolutionModel.tangent ∞
      (fun z => (⟨z, M.law.toFun z⟩ : TangentBundle M.configuration.evolutionModel M.domain.Point)) ∧
    ¬ M.IsComplete :=
  ⟨model, full_domain, law_smooth, not_complete⟩

end AOCM.Blowup
