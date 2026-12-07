/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.CoordinateCovariance
public import AOCM.Models.Cartesian

/-!
# Cartesian scalar Lagrangians

Smooth Cartesian formulas define actual Lagrangians on the full admitted state
domain. The induced identity chart recovers the supplied formula; the actual
momentum and Hessian reduce to its ordinary velocity-fiber derivatives.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Cartesian
variable {n : ℕ}

/-- Cartesian state coordinates attain every time–position–velocity tuple. -/
theorem stateChart_surjective : Function.Surjective ((chart n).stateChart (domain n)) := by
  rintro ⟨t,q,v⟩
  refine ⟨⟨(configuration n).state t q v, Set.mem_univ _⟩, ?_⟩
  rw [stateChart_apply]
  rfl

/-- The Cartesian chart inverse recovers every coordinate tuple. -/
theorem stateChart_apply_symm (y : Coordinates.State (Space n)) :
    (chart n).stateChart (domain n) (((chart n).stateChart (domain n)).symm y) = y := by
  obtain ⟨z,rfl⟩ := stateChart_surjective y
  rw [((chart n).stateChart (domain n)).left_inv
    (((chart n).mem_stateChart_source (domain n) z).mpr (chart_covers n z))]

/-- A smooth Cartesian scalar Lagrangian defines an actual Lagrangian on the full tangent domain. -/
def lagrangian (f : Coordinates.State (Space n) → ℝ) (hf : ContDiff ℝ ∞ f) :
    Lagrangian (domain n) :=
  ⟨fun z => f ((chart n).stateChart (domain n) z),
    hf.contMDiff.comp (fun z => (chart n).stateChart_contMDiffAt z (chart_covers n z))⟩

/-- The original coordinate expression is recovered globally in the identity chart. -/
theorem lagrangian_inChart (f : Coordinates.State (Space n) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (lagrangian f hf).inChart (chart n) = f := by
  funext y
  exact congrArg f (stateChart_apply_symm y)

/-- The actual fiber restriction agrees with fixing time and position in the supplied formula. -/
theorem lagrangian_fiberFunction (f : Coordinates.State (Space n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (q : Space n) :
    (lagrangian f hf).fiberFunction t q = fun v => f (t,(q,v)) := by
  funext v
  unfold Lagrangian.fiberFunction Lagrangian.extend
  rw [dite_eq_left (show (configuration n).state t q v ∈ (domain n).openSet from Set.mem_univ _)]
  change f ((chart n).stateChart (domain n) ⟨(configuration n).state t q v, _⟩) = _
  rw [stateChart_apply]
  rfl

/-- The Cartesian momentum is the actual derivative of the supplied fiber function. -/
theorem lagrangian_momentum (f : Coordinates.State (Space n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : (domain n).Point) :
    (lagrangian f hf).momentum z = fderiv ℝ (fun v : Space n => f (z.val.1,(z.val.2.proj,v))) z.val.2.snd := by
  unfold Lagrangian.momentum
  rw [lagrangian_fiberFunction]
  rfl

/-- The Cartesian velocity Hessian is the actual iterated fiber derivative. -/
theorem lagrangian_velocityHessian (f : Coordinates.State (Space n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (z : (domain n).Point) :
    (lagrangian f hf).velocityHessian z =
      fderiv ℝ (fderiv ℝ (fun v : Space n => f (z.val.1,(z.val.2.proj,v)))) z.val.2.snd := by
  unfold Lagrangian.velocityHessian
  rw [lagrangian_fiberFunction]
  rfl

/-- The intrinsic scalar rate of a Cartesian state observation is its ordinary state differential. -/
theorem stateHistory_scalarRate {n : ℕ} {I : TimeInterval}
    (γ : AdmissibleHistory (domain n) I) (f : Coordinates.State (Space n) → ℝ)
    (hf : ContDiff ℝ 1 f) (t : I.Point) :
    I.scalarDeriv (fun s => f ((chart n).stateChart (domain n) (γ.stateHistory s))) t =
      fderiv ℝ f (IntervalCoordinates.stateHistory (γ.history : IntervalCoordinates.History I (Space n)) t)
        (1, (γ.history.velocity t, IntervalCoordinates.acceleration γ.history t)) := by
  let ξ : IntervalCoordinates.History I (Space n) := γ.history
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coordinates.State (Space n)) 1
      (IntervalCoordinates.stateHistory ξ) :=
    contMDiff_subtype_val.prodMk_space ((ξ.contMDiff.of_le (by norm_num)).prodMk_space
      (IntervalCoordinates.velocity_contMDiff ξ))
  have he : (fun s => f ((chart n).stateChart (domain n) (γ.stateHistory s))) =
      f ∘ IntervalCoordinates.stateHistory (γ.history : IntervalCoordinates.History I (Space n)) := by
    funext s
    rw [stateChart_apply]
    rfl
  rw [he]
  unfold TimeInterval.scalarDeriv
  rw [mfderiv_comp_apply t ((hf.differentiable (by norm_num) _).mdifferentiableAt)
    ((hs t).mdifferentiableAt (by norm_num)), mfderiv_eq_fderiv,
    IntervalCoordinates.stateHistory_mfderiv]
  rfl

end AOCM.Cartesian
