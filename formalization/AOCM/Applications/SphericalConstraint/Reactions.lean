/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.SphericalConstraint.Model
public import AOCM.Constraints.StandardModels

/-!
# Ideal reactions for a spherical constraint
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.SphericalConstraint
open Cartesian HolonomicExamples
variable {d : ℕ} {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration d)}
  (f : ConstraintEquations i 1) {r : ℝ} (hf : f.function = function d r)
include hf

/-- With no applied force, the sphere multiplier equation has squared ambient speed on its right-hand side. -/
theorem unforced_rhs (m : ℝ) (hm : 0 < m)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) :
    (unforced (scalarMassMetric d m hm) i).multiplierRHS f z 0 =
      ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 := by
  change (scalarMassMetric d m hm).hessian (f.component 0) _ _ _ + f.differential 0 _
    ((scalarMassMetric d m hm).sharp _ 0) = _
  rw [map_zero, map_zero, add_zero, component_eq f hf, scalar_hessian,
    real_inner_self_eq_norm_sq]
  rfl

/-- The original inverse-Gram formula gives the negative mass times squared speed divided by squared radius. -/
theorem unforced_multiplier (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) :
    (unforced (scalarMassMetric d m hm) i).multipliers f z 0 =
      -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2 := by
  unfold HolonomicNewtonianModel.multipliers
  simp only [Pi.neg_apply, Matrix.inv_subsingleton, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
  change -((f.gram (scalarMassMetric d m hm) z.val.2.proj 0 0)⁻¹ *
    (unforced (scalarMassMetric d m hm) i).multiplierRHS f z 0) = _
  rw [gram_eq f hf m hm hr, unforced_rhs f hf]
  field_simp

/-- The reconstructed sphere reaction is the inward radial covector with the exact multiplier. -/
theorem unforced_reaction (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) (w : Space d) :
    (unforced (scalarMassMetric d m hm) i).reactionState f z w =
      (-m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2) *
        inner ℝ (show Space d from i.toFun z.val.2.proj) w := by
  simp only [HolonomicNewtonianModel.reactionState, Fin.sum_univ_one,
    smul_apply, smul_eq_mul]
  rw [unforced_multiplier f hf m hm hr, differential_eq f hf]
  rfl

/-- At every state with nonzero velocity, the reconstructed sphere reaction is nonzero. -/
theorem unforced_reaction_ne_zero (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point)
    (hu : (show Space d from i.differential z.val.2.proj z.val.2.snd) ≠ 0) :
    (unforced (scalarMassMetric d m hm) i).reactionState f z ≠ 0 := by
  intro hzero
  have he := congrArg (fun α => α (i.toFun z.val.2.proj)) hzero
  rw [unforced_reaction f hf m hm hr, real_inner_self_eq_norm_sq,
    norm_position f hf hr] at he
  have hn : 0 < ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hcancel : (-m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2) * r ^ 2 =
      -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 := by
    field_simp
  rw [hcancel] at he
  change -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 = 0 at he
  nlinarith

/-- The reconstructed ideal-motion equation is exactly the ambient centripetal-acceleration equation. -/
theorem unforced_ideal_iff_ambient (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    {I : TimeInterval} (γ : AdmissibleHistory (unforced (scalarMassMetric d m hm) i).domain I) :
    (unforced (scalarMassMetric d m hm) i).IsIdealMotion γ ↔ ∀ t,
      IntervalCoordinates.acceleration (i.mapHistory γ.history) t =
        (-‖(show Space d from (i.mapHistory γ.history).velocity t)‖ ^ 2 / r ^ 2) •
          (show Space d from i.toFun (γ.history t)) := by
  let h := scalarMassMetric d m hm
  let C := unforced h i
  rw [(C.multiplier_reconstruction f γ).1]
  apply forall_congr'
  intro t
  let b := -‖(show Space d from (i.mapHistory γ.history).velocity t)‖ ^ 2 / r ^ 2
  have hρ : C.reactionStateAlong f γ t = h.flat (i.toFun (γ.history t))
      (b • (show Space d from i.toFun (γ.history t))) := by
    apply ContinuousLinearMap.ext
    intro w
    change C.reactionState f (γ.stateHistory t) w = h.form _ _ w
    rw [unforced_reaction f hf m hm hr, scalarMassMetric_apply, real_inner_smul_left]
    dsimp [b]
    rw [i.mapHistory_velocity]
    change (-m * ‖(show Space d from i.differential (γ.history t) (γ.history.velocity t))‖ ^ 2 / r ^ 2) *
      inner ℝ (show Space d from i.toFun (γ.history t)) (show Space d from w) =
      m * ((-‖(show Space d from i.differential (γ.history t) (γ.history.velocity t))‖ ^ 2 / r ^ 2) *
        inner ℝ (show Space d from i.toFun (γ.history t)) (show Space d from w))
    ring
  have hzero : C.appliedAlong γ t = 0 := rfl
  rw [hzero, zero_add, hρ]
  change h.flat _ (h.leviCivita.acceleration (i.mapHistory γ.history) t) = h.flat _ (b • _) ↔ _
  rw [scalarMassMetric_acceleration]
  exact (h.flat_injective _).eq_iff

end AOCM.SphericalConstraint

namespace AOCM.HolonomicExamples

/-- Particle on a sphere: the constraint equation, Gram matrix and reconstructed ideal reaction. -/
theorem sphere_reaction (d : ℕ) (hd : 2 ≤ d) (m r : ℝ) (hm : 0 < m) (hr : 0 < r) :
    ∃ (h : MassMetric (Cartesian.configuration d)) (Q : ConfigurationManifold)
      (i : HolonomicConstraint Q (Cartesian.configuration d)) (f : ConstraintEquations i 1),
      (∀ (x u v : Cartesian.Space d), h.form x u v = m * inner ℝ u v) ∧
      Q.dim = d-1 ∧ Set.range i.toFun = {x : Cartesian.Space d | ‖x‖ = r} ∧
      (∀ x : Cartesian.Space d, f.function x = WithLp.toLp 2 ![(‖x‖^2-r^2)/2]) ∧
      let C := unforced h i
      (∀ q, f.gram h q 0 0 = r^2/m) ∧
      (∀ z : C.domain.Point,
        let u : Cartesian.Space d := i.differential z.val.2.proj z.val.2.snd
        C.multiplierRHS f z 0 = ‖u‖^2 ∧ C.multipliers f z 0 = -m * ‖u‖^2/r^2 ∧
        (∀ w : Cartesian.Space d, C.reactionState f z w =
          (-m * ‖u‖^2/r^2) * inner ℝ (show Cartesian.Space d from i.toFun z.val.2.proj) w) ∧
        i.IsIdealReaction z.val.2.proj (C.reactionState f z) ∧
        (u ≠ 0 → C.reactionState f z ≠ 0)) ∧
      (∀ (I : TimeInterval) (γ : AdmissibleHistory C.domain I),
        (C.IsIdealMotion γ ↔ ∀ t,
          IntervalCoordinates.acceleration (i.mapHistory γ.history) t =
            (-‖(show Cartesian.Space d from (i.mapHistory γ.history).velocity t)‖^2/r^2) •
              (show Cartesian.Space d from i.toFun (γ.history t))) ∧
        (C.IsIdealMotion γ ↔ C.metric.leviCivita.IsFreeHistory γ.history)) := by
  obtain ⟨Q, i, f, hdim, him, hf⟩ := SphericalConstraint.exists_constraint d (by omega) r hr
  let h := Cartesian.scalarMassMetric d m hm
  refine ⟨h, Q, i, f, Cartesian.scalarMassMetric_apply d m hm, hdim, him, ?_, ?_⟩
  · intro x
    rw [hf]
    exact SphericalConstraint.function_apply d r x
  · refine ⟨SphericalConstraint.gram_eq f hf m hm hr, ?_, ?_⟩
    · intro z
      exact ⟨SphericalConstraint.unforced_rhs f hf m hm z,
        SphericalConstraint.unforced_multiplier f hf m hm hr z,
        SphericalConstraint.unforced_reaction f hf m hm hr z,
        (unforced h i).reactionState_ideal f z,
        SphericalConstraint.unforced_reaction_ne_zero f hf m hm hr z⟩
    · intro I γ
      exact ⟨SphericalConstraint.unforced_ideal_iff_ambient f hf m hm hr γ,
        unforced_ideal_iff_free h i γ⟩

end AOCM.HolonomicExamples
