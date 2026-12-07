/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration

/-!
# Open time intervals and the integral-curve API

Paper histories have an interval subtype as domain. Mathlib's integral-curve
API uses real functions whose values outside the interval are irrelevant.
These adapters prove that the two representations have the same derivatives.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM.TimeInterval

@[ext] theorem ext {I J : TimeInterval} (h : I.openSet = J.openSet) : I = J := by
  cases I
  cases J
  cases h
  rfl

variable (I : TimeInterval)

/-- An auxiliary total extension, used only on the original open interval. -/
def extend {α : Type*} (f : I.Point → α) (t : ℝ) : α := by
  classical
  exact if h : t ∈ I.openSet then f ⟨t, h⟩ else f (Classical.choice inferInstance)

@[simp] theorem extend_apply {α : Type*} (f : I.Point → α) (t : I.Point) :
    I.extend f t = f t := by simp [extend, t.property]

set_option backward.isDefEq.respectTransparency false in
/-- The inherited time coordinate has derivative the identity. -/
theorem hasMFDerivAt_val (t : I.Point) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I.Point → ℝ) t
      (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  apply HasFDerivAt.hasFDerivWithinAt
  apply (hasFDerivAt_id (t : ℝ)).congr_of_eventuallyEq
  filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
  simpa only [TopologicalSpace.Opens.chartAt_eq, mfld_simps] using
    (OpenPartialHomeomorph.subtypeRestr_symm_apply (OpenPartialHomeomorph.refl ℝ) (U := I.openSet)
      (show Nonempty I.Point from ⟨t⟩) (by
        refine ⟨Set.mem_univ s, ?_⟩
        simpa only [Set.mem_preimage,
          TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
          OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
          id_eq] using hs))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} {n : ℕ∞ω}

/-- Extension outside an open interval does not change local regularity inside it. -/
theorem contMDiffAt_extend_iff (f : I.Point → M) (t : I.Point) :
    ContMDiffAt 𝓘(ℝ, ℝ) J n (I.extend f) (t : ℝ) ↔
      ContMDiffAt 𝓘(ℝ, ℝ) J n f t := by
  have h := (contMDiffAt_subtype_iff (I := 𝓘(ℝ, ℝ)) (I' := J)
    (f := I.extend f) (x := t) (n := n)).symm
  simpa only [extend_apply] using h

set_option backward.isDefEq.respectTransparency false in
/-- Derivatives of the extension and the original history agree at admitted times. -/
theorem mfderiv_extend (f : I.Point → M) (t : I.Point)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) J 1 f t) :
    mfderiv 𝓘(ℝ, ℝ) J (I.extend f) (t : ℝ) = mfderiv 𝓘(ℝ, ℝ) J f t := by
  have he := ((I.contMDiffAt_extend_iff f t).mpr hf).mdifferentiableAt (by simp)
  have hc := he.hasMFDerivAt.comp t (I.hasMFDerivAt_val t)
  have hc' : HasMFDerivAt 𝓘(ℝ, ℝ) J f t
      (mfderiv 𝓘(ℝ, ℝ) J (I.extend f) (t : ℝ)) := by
    convert! hc using 1
    · funext s
      simp only [Function.comp_def, extend_apply]
  exact hc'.mfderiv.symm

end AOCM.TimeInterval
