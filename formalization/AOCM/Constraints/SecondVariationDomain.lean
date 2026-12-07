/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Equations
public import AOCM.Constraints.PotentialDomain
public import AOCM.Constraints.PotentialSlice
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Constrained second variation on open configuration domains

The multiplier Hessian formula is evaluated on actual admitted open manifolds.
Only the potential's restriction to the time slice is used. The constraint
equations remain the original regular equations; none are extended across a
singularity of the potential.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Open-subset charts identify the corresponding tangent fibers canonically.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)
  (B : PotentialDomain M)
  (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
  (t : ℝ) (hQ : ∃ q : Q.Carrier, (t, i.toFun q) ∈ B.openSet)

include hQ in
/-- A nonempty constrained slice supplies a nonempty ambient slice. -/
theorem imageSlice_nonempty : ∃ x, (t, x) ∈ B.openSet := by
  obtain ⟨q, hq⟩ := hQ
  exact ⟨i.toFun q, hq⟩

/-- The constraint embedding between the two admitted open time slices. -/
def sliceMap : ((i.pullbackBaseDomain B hne).sliceConfiguration t hQ).Carrier →
    (B.sliceConfiguration t (i.imageSlice_nonempty B t hQ)).Carrier :=
  fun q => ⟨i.toFun q.val, q.property⟩

/-- Restricting the fixed embedding to admitted configurations preserves smoothness. -/
theorem sliceMap_smooth : ContMDiff Q.model M.model ∞ (i.sliceMap B hne t hQ) := by
  apply (ContMDiff.subtypeVal_comp_iff (B.configurationSlice t) _).mp
  exact i.embedding.contMDiff.comp contMDiff_subtype_val

/-- The restricted map has the original tangent map in the inherited charts. -/
theorem sliceMap_differential
    (q : ((i.pullbackBaseDomain B hne).sliceConfiguration t hQ).Carrier) :
    mfderiv Q.model M.model (i.sliceMap B hne t hQ) q = i.differential q.val := by
  have h₁ := mfderiv_comp q
    (hasMFDerivAt_openSubtype_val (I := M.model) (B.configurationSlice t)
      (i.sliceMap B hne t hQ q)).mdifferentiableAt
    ((i.sliceMap_smooth B hne t hQ).mdifferentiable (by simp) q)
  have h₂ := mfderiv_comp q (i.embedding.contMDiff.mdifferentiable (by simp) q.val)
    (hasMFDerivAt_openSubtype_val (I := Q.model)
      ((i.pullbackBaseDomain B hne).configurationSlice t) q).mdifferentiableAt
  erw [(hasMFDerivAt_openSubtype_val (I := M.model) (B.configurationSlice t)
    (i.sliceMap B hne t hQ q)).mfderiv, ContinuousLinearMap.id_comp] at h₁
  erw [(hasMFDerivAt_openSubtype_val (I := Q.model)
    ((i.pullbackBaseDomain B hne).configurationSlice t) q).mfderiv,
    ContinuousLinearMap.comp_id] at h₂
  exact h₁.symm.trans h₂

variable {B hne t hQ}

local instance (t : ℝ) (hM : ∃ x, (t, x) ∈ B.openSet) :
    ChartedSpace (B.sliceConfiguration t hM).ModelSpace
      (B.sliceConfiguration t hM).Carrier :=
  inferInstanceAs (ChartedSpace M.ModelSpace (B.configurationSlice t))

/-- The multiplier-adjusted potential on the admitted ambient slice. -/
def augmentedPotentialOn {k : ℕ} (f : ConstraintEquations i k) (U : SmoothPotentialOn B)
    (t : ℝ) (hM : ∃ x, (t, x) ∈ B.openSet) (coeff : Fin k → ℝ) :
    SmoothScalar (B.sliceConfiguration t hM) :=
  U.slice t hM - ∑ a, coeff a • B.restrictScalar t hM (f.component a)

/-- Evaluation of the augmented potential uses only admitted potential values. -/
theorem augmentedPotentialOn_apply {k : ℕ} (f : ConstraintEquations i k)
    (U : SmoothPotentialOn B) (t : ℝ) (hM : ∃ x, (t, x) ∈ B.openSet)
    (coeff : Fin k → ℝ) (x : (B.sliceConfiguration t hM).Carrier) :
    i.augmentedPotentialOn f U t hM coeff x =
      U.slice t hM x - ∑ a, coeff a * f.component a x.val := by
  change U.slice t hM x - ContMDiffMap.coeFnAddMonoidHom
    (∑ a, coeff a • B.restrictScalar t hM (f.component a)) x = _
  rw [map_sum]
  simp only [Finset.sum_apply]
  rfl

/-- The original multiplier equation makes the admitted augmented potential critical. -/
theorem augmentedPotentialOn_critical {k : ℕ} (f : ConstraintEquations i k)
    (U : SmoothPotentialOn B) (t : ℝ) (hM : ∃ x, (t, x) ∈ B.openSet)
    (coeff : Fin k → ℝ) (x : (B.sliceConfiguration t hM).Carrier)
    (hc : U.configurationDifferential t x.val = ∑ a, coeff a • f.differential a x.val) :
    mfderiv M.model 𝓘(ℝ, ℝ) (i.augmentedPotentialOn f U t hM coeff) x = 0 := by
  have hs := HasMFDerivAt.sum (t := Finset.univ) (fun a _ =>
    ((B.restrictScalar t hM (f.component a)).contMDiff.mdifferentiable
      (by simp) x).hasMFDerivAt.const_smul (coeff a))
  have hd := (((U.slice t hM).contMDiff.mdifferentiable (by simp) x).hasMFDerivAt.sub hs).mfderiv
  have he : (fun y => U.slice t hM y -
      (∑ a, coeff a • (B.restrictScalar t hM (f.component a) :
        (B.sliceConfiguration t hM).Carrier → ℝ)) y) =
      i.augmentedPotentialOn f U t hM coeff := by
    funext y
    rw [i.augmentedPotentialOn_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  change mfderiv M.model 𝓘(ℝ, ℝ) (fun y => U.slice t hM y -
    (∑ a, coeff a • (B.restrictScalar t hM (f.component a) :
      (B.sliceConfiguration t hM).Carrier → ℝ)) y) x = _ at hd
  erw [he, U.slice_differential] at hd
  have hr (a : Fin k) := B.restrictScalar_differential t hM (f.component a) x
  have heq : (∑ a, coeff a •
      (show M.Covector x.val from mfderiv M.model 𝓘(ℝ, ℝ)
        (B.restrictScalar t hM (f.component a)) x)) =
      ∑ a, coeff a • f.differential a x.val := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun α : M.Covector x.val => coeff a • α) (hr a)
  change mfderiv M.model 𝓘(ℝ, ℝ) (i.augmentedPotentialOn f U t hM coeff) x =
    U.configurationDifferential t x.val - ∑ a, coeff a •
      (show M.Covector x.val from mfderiv M.model 𝓘(ℝ, ℝ)
        (B.restrictScalar t hM (f.component a)) x) at hd
  rw [heq] at hd
  change mfderiv M.model 𝓘(ℝ, ℝ) (i.augmentedPotentialOn f U t hM coeff) x =
    U.configurationDifferential t x.val - ∑ a, coeff a • f.differential a x.val at hd
  rw [hd, hc, sub_self]

/-- The augmented scalar pulls back to the constrained potential because all constraint
components vanish on the embedding. -/
theorem augmentedPotentialOn_pullback {k : ℕ} (f : ConstraintEquations i k)
    (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (hQ : ∃ q : Q.Carrier, (t, i.toFun q) ∈ B.openSet) (coeff : Fin k → ℝ)
    (q : ((i.pullbackBaseDomain B hne).sliceConfiguration t hQ).Carrier) :
    i.augmentedPotentialOn f U t (i.imageSlice_nonempty B t hQ) coeff
        (i.sliceMap B hne t hQ q) = (i.pullPotentialOn U hne).slice t hQ q := by
  rw [i.augmentedPotentialOn_apply]
  have hz (a : Fin k) : f.component a (i.toFun q.val) = 0 := by
    change f.function (i.toFun q.val) a = 0
    rw [f.function_zero]
    rfl
  change U.slice t (i.imageSlice_nonempty B t hQ) (i.sliceMap B hne t hQ q) -
    ∑ a, coeff a * f.component a (i.toFun q.val) = _
  simp only [hz, mul_zero, Finset.sum_const_zero, sub_zero]
  exact (i.pullPotentialOn_apply U hne ⟨(t, q.val), q.property⟩).symm

/-- The constrained Hessian is the augmented ambient Hessian on tangent displacements,
entirely within the admitted open configuration slices. -/
theorem second_variationOn {k : ℕ} (f : ConstraintEquations i k)
    (g : MassMetric M) (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (hQ : ∃ q : Q.Carrier, (t, i.toFun q) ∈ B.openSet)
    (q : ((i.pullbackBaseDomain B hne).sliceConfiguration t hQ).Carrier)
    (coeff : Fin k → ℝ)
    (hc : U.configurationDifferential t (i.toFun q.val) =
      ∑ a, coeff a • f.differential a (i.toFun q.val))
    (u w : ((i.pullbackBaseDomain B hne).sliceConfiguration t hQ).Velocity q) :
    (((i.pullbackBaseDomain B hne).sliceInclusion t hQ).inducedMetric (i.inducedMetric g)).hessian
        ((i.pullPotentialOn U hne).slice t hQ) q u w =
      ((B.sliceInclusion t (i.imageSlice_nonempty B t hQ)).inducedMetric g).hessian
        (i.augmentedPotentialOn f U t (i.imageSlice_nonempty B t hQ) coeff)
        (i.sliceMap B hne t hQ q) (i.differential q.val u) (i.differential q.val w) := by
  have h := (((i.pullbackBaseDomain B hne).sliceInclusion t hQ).inducedMetric
    (i.inducedMetric g)).hessian_pullback_of_critical
    ((B.sliceInclusion t (i.imageSlice_nonempty B t hQ)).inducedMetric g)
    (i.sliceMap B hne t hQ) (i.sliceMap_smooth B hne t hQ)
    (i.augmentedPotentialOn f U t (i.imageSlice_nonempty B t hQ) coeff)
    ((i.pullPotentialOn U hne).slice t hQ)
    (fun r => (i.augmentedPotentialOn_pullback f U hne t hQ coeff r).symm) q
    (i.augmentedPotentialOn_critical f U t (i.imageSlice_nonempty B t hQ) coeff
      (i.sliceMap B hne t hQ q) hc) u w
  erw [i.sliceMap_differential B hne t hQ] at h
  exact h

end AOCM.HolonomicConstraint
