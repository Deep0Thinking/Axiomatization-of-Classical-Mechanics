/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Regularity of state integral curves

An integral curve of a continuous field is C¹; a C¹ field gives C² curves.
Both regularity steps follow from the differential equation, not additional
hypotheses on physical motions.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open Function

namespace AOCM

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [IsManifold J ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- A Cⁿ velocity section along an integral curve gives a Cⁿ⁺¹ curve. -/
theorem integralCurve_contMDiffAt_succ {n : ℕ} {η : ℝ → M}
    {V : (z : M) → TangentSpace J z} {t : ℝ}
    (hη : IsMIntegralCurveAt η V t)
    (hsection : ContMDiffAt 𝓘(ℝ, ℝ) J.tangent n
      (fun s => (⟨η s, V (η s)⟩ : TangentBundle J M)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) J (n + 1) η t := by
  apply contMDiffAt_iff_target.mpr
  refine ⟨hη.continuousAt, ?_⟩
  apply ContDiffAt.contMDiffAt
  have hfiber := (Bundle.contMDiffAt_totalSpace.mp hsection).2.contDiffAt
  have hv : ContDiffAt ℝ n
      (fun s => tangentCoordChange J (η s) (η t) (η s) (V (η s))) t := by
    convert! hfiber using 1
  apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
  refine ⟨fun s => (1 : ℝ →L[ℝ] ℝ).smulRight
    (tangentCoordChange J (η s) (η t) (η s) (V (η s))), ?_,
    contDiffAt_const.smulRight hv⟩
  obtain ⟨u, hu, hderiv⟩ := hη.eventually_hasDerivAt.exists_mem
  exact ⟨u, hu, fun s hs => (hderiv s hs).hasFDerivAt⟩

/-- A continuous velocity section makes every integral curve C¹. -/
theorem integralCurve_contMDiffAt_one {η : ℝ → M}
    {V : (z : M) → TangentSpace J z} {t : ℝ}
    (hV : Continuous (fun z => (⟨z, V z⟩ : TangentBundle J M)))
    (hη : IsMIntegralCurveAt η V t) :
    ContMDiffAt 𝓘(ℝ, ℝ) J 1 η t := by
  obtain ⟨u, hu, hcurve⟩ := isMIntegralCurveAt_iff.mp hη
  have hzero : ContMDiffOn 𝓘(ℝ, ℝ) J.tangent 0
      (fun s => (⟨η s, V (η s)⟩ : TangentBundle J M)) u :=
    contMDiffOn_zero_iff.mpr (hV.comp_continuousOn hcurve.continuousOn)
  exact integralCurve_contMDiffAt_succ (n := 0) hη
    ((hzero t (mem_of_mem_nhds hu)).contMDiffAt hu)

/-- A C¹ field gives C² regularity of its state integral curves. -/
theorem integralCurve_contMDiffAt_two {η : ℝ → M}
    {V : (z : M) → TangentSpace J z} {t : ℝ}
    (hV : ContMDiff J J.tangent 1
      (fun z => (⟨z, V z⟩ : TangentBundle J M)))
    (hη : IsMIntegralCurveAt η V t) :
    ContMDiffAt 𝓘(ℝ, ℝ) J 2 η t := by
  have hone := integralCurve_contMDiffAt_one hV.continuous hη
  exact integralCurve_contMDiffAt_succ (n := 1) hη (hV.contMDiffAt.comp t hone)

end AOCM
