/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Tangent lifts between configuration spaces

The source and target may have different dimensions. The actual derivative
records the first and second derivatives of the configuration map.
-/

@[expose] public section

noncomputable section
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Coordinates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The tangent lift of a map between possibly different configuration dimensions. -/
def tangentLift (f : E → F) (z : State E) : State F :=
  (z.1, (f z.2.1, fderiv ℝ f z.2.1 z.2.2))

theorem tangentLift_hasFDerivAt (f : E → F) (z : State E)
    (hf : ContDiffAt ℝ 2 f z.2.1) :
    HasFDerivAt (tangentLift f) (fderiv ℝ (tangentLift f) z) z := by
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have hdf := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).comp z hx
  have hpos := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp z hx
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    (hpos.prodMk (hdf.clm_apply hv))).differentiableAt.hasFDerivAt

theorem tangentLift_fderiv (f : E → F) (z : State E)
    (hf : ContDiffAt ℝ 2 f z.2.1) (X : State E) :
    fderiv ℝ (tangentLift f) z X =
      (X.1, (fderiv ℝ f z.2.1 X.2.1,
        fderiv ℝ f z.2.1 X.2.2 + fderiv ℝ (fderiv ℝ f) z.2.1 X.2.1 z.2.2)) := by
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst
  have hv := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have hdf := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).comp z hx
  have hpos := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp z hx
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hpos.prodMk (hdf.clm_apply hv))
  have he := congrArg (fun A => A X) h.fderiv
  convert! he using 1

end AOCM.Coordinates
