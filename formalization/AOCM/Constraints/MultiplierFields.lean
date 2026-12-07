/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Equations
public import AOCM.Geometry.MatrixRegularity

/-!
# Regularity of multiplier and reaction fields

The original inverse-Gram formula preserves the applied force regularity in the coefficients and
ambient cotangent field. These constructions do not assume reaction
reconstruction or tangent-kernel equality.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} (C : HolonomicNewtonianModel n) {k : ℕ} (f : ConstraintEquations C.constraint k)

def multiplierRHS (z : C.domain.Point) : Fin k → ℝ := fun a =>
  C.ambientMetric.hessian (f.component a) (C.constraint.toFun (C.domain.configuration z))
    (C.constraint.differential (C.domain.configuration z) (C.domain.velocity z))
    (C.constraint.differential (C.domain.configuration z) (C.domain.velocity z)) +
  f.differential a (C.constraint.toFun (C.domain.configuration z))
    (C.ambientMetric.sharp (C.constraint.toFun (C.domain.configuration z)) (C.applied z))

def multipliers (z : C.domain.Point) : Fin k → ℝ :=
  -((f.gram C.ambientMetric (C.domain.configuration z))⁻¹.mulVec (C.multiplierRHS f z))

def reactionState (z : C.domain.Point) : C.ambient.Covector (C.constraint.toFun (C.domain.configuration z)) :=
  ∑ a, C.multipliers f z a • f.differential a (C.constraint.toFun (C.domain.configuration z))

/-- The actual embedded velocity is smooth on the admitted state domain. -/
theorem embeddedVelocity_smooth :
    ContMDiff C.configuration.evolutionModel C.ambient.model.tangent ∞
      (fun z => (⟨C.constraint.toFun (C.domain.configuration z),
        C.constraint.differential (C.domain.configuration z) (C.domain.velocity z)⟩ :
          C.ambient.KinematicState)) :=
  (C.constraint.embedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    C.domain.velocity_smooth

/-- The multiplier right-hand side retains exactly the applied-force regularity. -/
theorem multiplierRHS_regular :
    ContMDiff C.configuration.evolutionModel 𝓘(ℝ, Fin k → ℝ) n (C.multiplierRHS f) := by
  apply contMDiff_pi_module_iff.mpr
  intro a z
  have hb := (C.constraint.embedding.contMDiff (C.domain.configuration z)).comp z
    (C.domain.configuration_smooth z)
  have hv := C.embeddedVelocity_smooth z
  have hcov := (C.ambientMetric.scalarGradient_cov_smooth (f.component a)
    (C.constraint.toFun (C.domain.configuration z))).comp z hb
  have hg := (C.ambientMetric.regular (C.constraint.toFun (C.domain.configuration z))).comp z hb
  have hH := (Bundle.contMDiffAt_totalSpace.mp
    ((hg.clm_bundle_apply (hcov.clm_bundle_apply hv)).clm_bundle_apply (F₂ := ℝ)
      (E₂ := Bundle.Trivial C.ambient.Carrier ℝ) hv)).2
  have hα := (f.differential_smooth a (C.constraint.toFun (C.domain.configuration z))).comp z hb
  have hs := (C.ambientMetric.sharp_smooth (C.constraint.toFun (C.domain.configuration z))).comp z hb
  have hF := (Bundle.contMDiffAt_totalSpace.mp
    ((hα.of_le C.regularity_le_smooth).clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial C.ambient.Carrier ℝ)
      ((hs.of_le C.regularity_le_smooth).clm_bundle_apply (C.regular z)))).2
  exact (hH.of_le C.regularity_le_smooth).add hF

theorem multipliers_regular :
    ContMDiff C.configuration.evolutionModel 𝓘(ℝ, Fin k → ℝ) n (C.multipliers f) := by
  have hG (a b : Fin k) : ContMDiff C.configuration.evolutionModel 𝓘(ℝ, ℝ) ∞
      (fun z => f.gram C.ambientMetric (C.domain.configuration z) a b) :=
    (f.gram_smooth C.ambientMetric a b).comp C.domain.configuration_smooth
  have hn (z : C.domain.Point) : (f.gram C.ambientMetric (C.domain.configuration z)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (f.gram_positive C.ambientMetric _).isUnit).ne_zero
  apply contMDiff_pi_module_iff.mpr
  intro a
  change ContMDiff _ _ _ (fun z => -(∑ b, (f.gram C.ambientMetric (C.domain.configuration z))⁻¹ a b *
    C.multiplierRHS f z b))
  apply ContMDiff.neg
  apply ContMDiff.sum
  intro b _
  exact ((matrix_inv_contMDiff hG hn a b).of_le C.regularity_le_smooth).mul ((contMDiff_pi_module_iff.mp (C.multiplierRHS_regular f)) b)

theorem reactionState_regular : ContMDiff C.configuration.evolutionModel C.ambient.cotangentModel n
    (fun z => (⟨C.constraint.toFun (C.domain.configuration z), C.reactionState f z⟩ : C.ambient.CotangentBundle)) := by
  intro z
  have hb := (C.constraint.embedding.contMDiff (C.domain.configuration z)).comp z
    (C.domain.configuration_smooth z)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨hb.of_le C.regularity_le_smooth, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  let e := trivializationAt C.ambient.ModelSpace (TangentSpace C.ambient.model)
    (C.constraint.toFun (C.domain.configuration z))
  have he := (trivializedField_contMDiffAt e (mem_baseSet_trivializationAt _ _ _) u).comp z hb
  have hs : ContMDiffAt C.configuration.evolutionModel 𝓘(ℝ, ℝ) n
      (fun y => ∑ a, C.multipliers f y a * f.differential a (C.constraint.toFun (C.domain.configuration y))
        (e.symmL ℝ (C.constraint.toFun (C.domain.configuration y)) u)) z := by
    apply ContMDiffAt.sum
    intro a _
    have hα := (f.differential_smooth a (C.constraint.toFun (C.domain.configuration z))).comp z hb
    have hp := (Bundle.contMDiffAt_totalSpace.mp (hα.clm_bundle_apply (F₂ := ℝ)
      (E₂ := Bundle.Trivial C.ambient.Carrier ℝ) he)).2
    exact ((contMDiff_pi_module_iff.mp (C.multipliers_regular f)) a z).mul (hp.of_le C.regularity_le_smooth)
  convert! hs using 1
  funext y
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization C.ambient.Carrier ℝ).continuousLinearMapAt ℝ
    (C.constraint.toFun (C.domain.configuration y)) _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  change (∑ a, C.multipliers f y a • f.differential a (C.constraint.toFun (C.domain.configuration y)))
    (e.symmL ℝ (C.constraint.toFun (C.domain.configuration y)) u) = _
  simp only [sum_apply, smul_apply, smul_eq_mul]

def reactionStateAlong {I : TimeInterval} (γ : AdmissibleHistory C.domain I) (t : I.Point) :
    C.ambient.Covector ((C.constraint.mapHistory γ.history) t) := C.reactionState f (γ.stateHistory t)

end AOCM.HolonomicNewtonianModel
