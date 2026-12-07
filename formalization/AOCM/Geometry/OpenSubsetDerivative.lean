/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Derivative of an open-subset inclusion

`hasMFDerivAt_openSubtype_val` identifies the derivative of an open-subset
inclusion with the identity in the inherited charts. No configuration space
or mechanical law is assumed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

section OpenSubset

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
/-- Open-subset tangent fibers use the ambient chart derivative. -/
theorem hasMFDerivAt_openSubtype_val (O : TopologicalSpace.Opens M) (x : O) :
    HasMFDerivAt I I (Subtype.val : O → M) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hi := (hasMFDerivAt_id (I := I) x.val).2
  have hc := O.chartAt_subtype_val_symm_eventuallyEq (x := x) (H := H)
  have ht : Filter.Tendsto I.symm (𝓝 (I (chartAt H x.val x.val)))
      (𝓝 (chartAt H x.val x.val)) := by
    simpa only [I.left_inv] using I.continuous_symm.continuousAt.tendsto (x := I (chartAt H x.val x.val))
  have hd := hc.comp_tendsto ht
  simp only [writtenInExtChartAt] at hi ⊢
  apply hi.congr_of_eventuallyEq
  · filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with y hy
    exact congrArg (fun m : M => I (chartAt H x.val m)) hy.symm
  · simp only [extChartAt, mfld_simps]
    change I (chartAt H x.val (((chartAt H x).symm (chartAt H x x)).val)) = _
    rw [(chartAt H x).left_inv (mem_chart_source H x)]

end OpenSubset

end AOCM
