/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.MassMetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth metric duality

The inverse of the supplied mass metric is smooth in the actual Hom bundle.
These metric-only results are shared by force reconstruction and the Koszul
connection construction; no Newtonian model is required.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

theorem flat_inCoordinates_invertible (q₀ q : Q.Carrier)
    (hv : q ∈ (trivializationAt Q.ModelSpace (TangentSpace Q.model) q₀).baseSet)
    (hc : q ∈ (trivializationAt Q.CotangentModelSpace Q.Covector q₀).baseSet) :
    (ContinuousLinearMap.inCoordinates Q.ModelSpace (TangentSpace Q.model)
      Q.CotangentModelSpace Q.Covector q₀ q q₀ q (g.flat q)).IsInvertible := by
  let ev := (trivializationAt Q.ModelSpace (TangentSpace Q.model) q₀).continuousLinearEquivAt ℝ q hv
  let ec := (trivializationAt Q.CotangentModelSpace Q.Covector q₀).continuousLinearEquivAt ℝ q hc
  refine ⟨(ev.symm.trans (g.flatEquiv q)).trans ec, ?_⟩
  rw [ContinuousLinearMap.inCoordinates_eq hv hc]
  rfl

theorem sharp_inCoordinates (q₀ q : Q.Carrier)
    (hv : q ∈ (trivializationAt Q.ModelSpace (TangentSpace Q.model) q₀).baseSet)
    (hc : q ∈ (trivializationAt Q.CotangentModelSpace Q.Covector q₀).baseSet) :
    ContinuousLinearMap.inCoordinates Q.CotangentModelSpace Q.Covector
      Q.ModelSpace (TangentSpace Q.model) q₀ q q₀ q (g.sharp q) =
      (ContinuousLinearMap.inCoordinates Q.ModelSpace (TangentSpace Q.model)
        Q.CotangentModelSpace Q.Covector q₀ q q₀ q (g.flat q)).inverse := by
  let ev := (trivializationAt Q.ModelSpace (TangentSpace Q.model) q₀).continuousLinearEquivAt ℝ q hv
  let ec := (trivializationAt Q.CotangentModelSpace Q.Covector q₀).continuousLinearEquivAt ℝ q hc
  let A := (ev.symm.trans (g.flatEquiv q)).trans ec
  have hA : (A : Q.ModelSpace →L[ℝ] Q.CotangentModelSpace) =
      ContinuousLinearMap.inCoordinates Q.ModelSpace (TangentSpace Q.model)
        Q.CotangentModelSpace Q.Covector q₀ q q₀ q (g.flat q) := by
    rw [ContinuousLinearMap.inCoordinates_eq hv hc]
    rfl
  rw [← hA, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inCoordinates_eq hc hv]
  rfl

/-- The inverse metric is a smooth section of the actual Hom bundle from T*Q to TQ. -/
theorem sharp_smooth : ContMDiff Q.model
    (Q.model.prod 𝓘(ℝ, Q.CotangentModelSpace →L[ℝ] Q.ModelSpace)) ∞
    (fun q => (⟨q, g.sharp q⟩ : Bundle.TotalSpace
      (Q.CotangentModelSpace →L[ℝ] Q.ModelSpace) (fun q => Q.Covector q →L[ℝ] Q.Velocity q))) := by
  intro q₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hf := ((contMDiffAt_hom_bundle _).mp (g.regular q₀)).2
  have hi := g.flat_inCoordinates_invertible q₀ q₀
    (mem_baseSet_trivializationAt _ _ _) (mem_baseSet_trivializationAt _ _ _)
  have hinv := hi.contDiffAt_map_inverse (n := ∞)
  apply (hinv.contMDiffAt.comp q₀ hf).congr_of_eventuallyEq
  filter_upwards [(trivializationAt Q.ModelSpace (TangentSpace Q.model) q₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _),
    (trivializationAt Q.CotangentModelSpace Q.Covector q₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)] with q hv hc
  exact g.sharp_inCoordinates q₀ q hv hc

end AOCM.MassMetric
