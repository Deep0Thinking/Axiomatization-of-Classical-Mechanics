/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.Continuation
public import AOCM.Hamiltonian.EvolutionModel
public import AOCM.Models.CartesianPhase

/-!
# A complete Hamiltonian with singular momentum Hessian

The Hamiltonian `H(q,p) = q` on the cotangent bundle of the Cartesian line has
constant position and linearly decreasing momentum. Its actual Hamiltonian
field determines a complete evolution model, although momentum cannot be
recovered from velocity.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false

namespace AOCM.PositionHamiltonian

abbrev Q := Cartesian.configuration 1
abbrev E := Cartesian.Space 1
abbrev Dual := E →L[ℝ] ℝ

/-- The positive coordinate vector of the Cartesian line. -/
def unit : E := EuclideanSpace.single (0 : Fin 1) 1

/-- The scalar coordinate covector. -/
def coordinate : E →L[ℝ] ℝ := innerSL ℝ unit

@[simp] theorem coordinate_apply (q : E) : coordinate q = q 0 := by
  simp [coordinate, unit, innerSL_apply_apply, EuclideanSpace.inner_single_left]

/-- The Hamiltonian formula as a continuous linear map on time and phase coordinates. -/
def formula : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ :=
  coordinate.comp ((ContinuousLinearMap.fst ℝ E Dual).comp
    (ContinuousLinearMap.snd ℝ ℝ Q.PhaseModelSpace))

/-- The smooth Hamiltonian on the actual cotangent bundle. -/
def hamiltonian : Hamiltonian (PhaseDomain.full Q) :=
  Cartesian.hamiltonian formula formula.contDiff

@[simp] theorem hamiltonian_apply (z : (PhaseDomain.full Q).Point) :
    hamiltonian z = (show E from z.val.2.proj) 0 := by
  change formula (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2) = _
  rw [Cartesian.cotangentChart_apply]
  exact coordinate_apply _

/-- The differential in any phase direction depends only on its position component. -/
theorem phase_fderiv (y : ℝ × Q.PhaseModelSpace) (u : E) (p : Dual) :
    fderiv ℝ (hamiltonian.inChart (Cartesian.chart 1)) y (0, (u, p)) = coordinate u := by
  rw [hamiltonian, Cartesian.hamiltonian_inChart, formula.fderiv]
  rfl

/-- The actual Hamiltonian field has zero position velocity and negative unit momentum velocity. -/
theorem field_coordinates (z : (PhaseDomain.full Q).Point) :
    mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
      (Cartesian.chart 1).cotangentChart z.val.2 (hamiltonian.field z) =
      (0, -coordinate) := by
  have h := (hamiltonian.field_iff_coordinates z (Cartesian.chart 1)
    (Set.mem_univ _) (hamiltonian.field z)).mp rfl
  apply Prod.ext
  · change (show E from (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
      (Cartesian.chart 1).cotangentChart z.val.2 (hamiltonian.field z)).1) = 0
    have hc := h.1 coordinate
    rw [phase_fderiv] at hc
    change coordinate (show E from (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
      (Cartesian.chart 1).cotangentChart z.val.2 (hamiltonian.field z)).1) = coordinate 0 at hc
    simp only [coordinate_apply, PiLp.zero_apply] at hc
    ext j
    fin_cases j
    exact hc
  · change (show Dual from (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
      (Cartesian.chart 1).cotangentChart z.val.2 (hamiltonian.field z)).2) = -coordinate
    ext u
    have hu := h.2 u
    rw [phase_fderiv] at hu
    exact hu

/-- The phase-coordinate solution with a prescribed position and momentum at `t₀`. -/
def coordinateCurve (t₀ : ℝ) (q₀ : E) (p₀ : Dual) (t : ℝ) : Q.PhaseModelSpace :=
  (q₀, p₀ - (t - t₀) • coordinate)

theorem coordinateCurve_smooth (t₀ : ℝ) (q₀ : E) (p₀ : Dual) :
    ContDiff ℝ ∞ (coordinateCurve t₀ q₀ p₀) :=
  contDiff_const.prodMk (contDiff_const.sub
    ((contDiff_id.sub contDiff_const).smul contDiff_const))

theorem coordinateCurve_hasDerivAt (t₀ : ℝ) (q₀ : E) (p₀ : Dual) (t : ℝ) :
    HasDerivAt (coordinateCurve t₀ q₀ p₀) (0, -coordinate) t := by
  convert! (hasDerivAt_const t q₀).prodMk
      ((hasDerivAt_const t p₀).sub
        (((hasDerivAt_id t).sub_const t₀).smul_const coordinate)) using 1
  simp

/-- The corresponding history in the actual cotangent bundle, on all real times. -/
def history (t₀ : ℝ) (q₀ : E) (p₀ : Dual) : Hamiltonian.History Q TimeInterval.all :=
  ⟨fun t => (Cartesian.chart 1).cotangentChart.symm
      (coordinateCurve t₀ q₀ p₀ t.val), by
    have hinv : ContMDiff 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞
        (Cartesian.chart 1).cotangentChart.symm :=
      fun y => (Cartesian.chart 1).cotangentChart_symm_contMDiffAt
        (Cartesian.mem_cotangentChart_target y)
    exact ((hinv.comp (coordinateCurve_smooth t₀ q₀ p₀).contMDiff).comp
      contMDiff_subtype_val).of_le (by simp)⟩

@[simp] theorem history_coordinates (t₀ : ℝ) (q₀ : E) (p₀ : Dual)
    (t : TimeInterval.all.Point) :
    (Cartesian.chart 1).cotangentChart (history t₀ q₀ p₀ t) =
      coordinateCurve t₀ q₀ p₀ t.val :=
  Cartesian.cotangentChart_apply_symm _

theorem history_coordinate_derivative (t₀ : ℝ) (q₀ : E) (p₀ : Dual)
    (t : TimeInterval.all.Point) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
      (fun s => (Cartesian.chart 1).cotangentChart (history t₀ q₀ p₀ s)) t (1 : ℝ) =
      (0, -coordinate) := by
  have he : (fun s => (Cartesian.chart 1).cotangentChart (history t₀ q₀ p₀ s)) =
      coordinateCurve t₀ q₀ p₀ ∘ (Subtype.val : TimeInterval.all.Point → ℝ) := by
    funext s
    exact history_coordinates t₀ q₀ p₀ s
  rw [he]
  have hd := ((coordinateCurve_hasDerivAt t₀ q₀ p₀ t.val).hasFDerivAt.hasMFDerivAt).comp t
    (TimeInterval.all.hasMFDerivAt_val t)
  convert! congrArg (fun A : ℝ →L[ℝ] Q.PhaseModelSpace => A 1) hd.mfderiv using 1
  change (0, -coordinate) = (1 : ℝ) • ((0, -coordinate) : Q.PhaseModelSpace)
  exact (one_smul ℝ _).symm

/-- The explicit history satisfies the intrinsic Hamilton equation. -/
theorem history_isMotion (t₀ : ℝ) (q₀ : E) (p₀ : Dual) :
    hamiltonian.IsMotion (history t₀ q₀ p₀) := by
  rw [hamiltonian.motion_iff_coordinates_chart (history t₀ q₀ p₀)
    (fun _ => Set.mem_univ _) (Cartesian.chart 1) (fun _ => Set.mem_univ _)]
  intro t
  simp only [history_coordinate_derivative, phase_fderiv]
  constructor
  · intro p
    simp
  · intro u
    rfl

/-- The associated clock-normalized evolution model. -/
abbrev model : EvolutionModel := hamiltonian.toEvolutionModel

/-- Its explicit global motion through any admitted time–phase state. -/
def motion (z₀ : model.domain.Point) : model.Motion TimeInterval.all :=
  hamiltonian.toEvolutionMotion
    (history z₀.val.1 z₀.val.2.proj z₀.val.2.snd)
    (history_isMotion z₀.val.1 z₀.val.2.proj z₀.val.2.snd)

/-- The bundled evolution motion has the displayed position and momentum coordinates. -/
theorem motion_coordinates (z₀ : model.domain.Point) (t : TimeInterval.all.Point) :
    (Cartesian.chart 1).cotangentChart ((motion z₀).stateHistory t) =
      (z₀.val.2.proj, (show Dual from z₀.val.2.snd) - (t.val - z₀.val.1) • coordinate) :=
  history_coordinates z₀.val.1 z₀.val.2.proj z₀.val.2.snd t

/-- In the scalar dual coordinate, momentum decreases by the elapsed time. -/
theorem motion_momentum_coordinate (z₀ : model.domain.Point) (t : TimeInterval.all.Point) :
    ((Cartesian.chart 1).cotangentChart ((motion z₀).stateHistory t)).2 unit =
      (show Dual from z₀.val.2.snd) unit - (t.val - z₀.val.1) := by
  rw [motion_coordinates]
  change ((show Dual from z₀.val.2.snd) - (t.val - z₀.val.1) • coordinate) unit = _
  simp [unit]

theorem motion_hasInitialState (z₀ : model.domain.Point) :
    (motion z₀).HasInitialState z₀ := by
  refine ⟨⟨z₀.val.1, Set.mem_univ _⟩, ?_⟩
  apply Subtype.ext
  change (z₀.val.1, (Cartesian.chart 1).cotangentChart.symm
    (coordinateCurve z₀.val.1 z₀.val.2.proj z₀.val.2.snd z₀.val.1)) = z₀.val
  simp only [coordinateCurve, sub_self, zero_smul, sub_zero,
    Cartesian.cotangentChart_symm_apply]
  rfl

/-- The explicit motion is the unique global normalized motion through its initial state. -/
theorem existsUnique_global_motion (z₀ : model.domain.Point) :
    ∃! η : model.Motion TimeInterval.all, η.HasInitialState z₀ := by
  refine ⟨motion z₀, motion_hasInitialState z₀, ?_⟩
  intro η hη
  apply EvolutionModel.Motion.ext
  intro t
  exact η.state_eq_on_overlap (motion z₀) hη (motion_hasInitialState z₀)
    t.val t.property t.property

/-- Every admitted state has a motion on all real times. -/
theorem complete : model.IsComplete := by
  apply model.isComplete_iff_global_motions.mpr
  intro z₀
  exact ⟨motion z₀, motion_hasInitialState z₀⟩

/-- Position velocity extracted from the actual Hamiltonian field at fixed time and position. -/
def velocityRule (t : ℝ) (q : E) (p : Dual) : E :=
  (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
    (Cartesian.chart 1).cotangentChart (⟨q, p⟩ : Q.PhaseSpace)
    (hamiltonian.field ⟨(t, ⟨q, p⟩), Set.mem_univ _⟩)).1

@[simp] theorem velocityRule_eq_zero (t : ℝ) (q : E) (p : Dual) :
    velocityRule t q p = 0 := by
  exact congrArg Prod.fst (field_coordinates ⟨(t, ⟨q, p⟩), Set.mem_univ _⟩)

theorem velocityRule_not_injective (t : ℝ) (q : E) :
    ¬ Function.Injective (velocityRule t q) := by
  intro h
  have hp : (0 : Dual) = coordinate := h (by simp)
  have he := congrArg (fun p : Dual => p unit) hp
  simp [unit] at he

/-- The actual chart Hamiltonian has zero momentum Hessian at every phase state. -/
theorem momentum_hessian_zero (t : ℝ) (q : E) (p : Dual) :
    fderiv ℝ (fderiv ℝ (fun r : Dual =>
      hamiltonian.inChart (Cartesian.chart 1) (t, (q, r)))) p = 0 := by
  have he : (fun r : Dual => hamiltonian.inChart (Cartesian.chart 1) (t, (q, r))) =
      fun _ => coordinate q := by
    funext r
    rw [hamiltonian, Cartesian.hamiltonian_inChart]
    rfl
  rw [he]
  simp

end AOCM.PositionHamiltonian
