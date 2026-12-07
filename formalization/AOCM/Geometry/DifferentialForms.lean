/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Alternating derivatives of pulled-back one-forms

`alternatingDerivative_pullback` cancels the symmetric second derivative in
the pullback rule. This normed-space lemma does not require a mechanical model.
-/

@[expose] public section

noncomputable section

namespace AOCM

/-- Alternating the derivative of a pulled-back one-form cancels the symmetric second derivative. -/
theorem alternatingDerivative_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {θ : F → F →L[ℝ] ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hθ : DifferentiableAt ℝ θ (f x)) (v w : E) :
    fderiv ℝ (fun y => (θ (f y)).comp (fderiv ℝ f y)) x v w -
      fderiv ℝ (fun y => (θ (f y)).comp (fderiv ℝ f y)) x w v =
        fderiv ℝ θ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) -
          fderiv ℝ θ (f x) (fderiv ℝ f x w) (fderiv ℝ f x v) := by
  have hd := ((hθ.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt).clm_comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  change (θ (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
    fderiv ℝ θ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w)) -
      (θ (f x) (fderiv ℝ (fderiv ℝ f) x w v) +
        fderiv ℝ θ (f x) (fderiv ℝ f x w) (fderiv ℝ f x v)) = _
  rw [(hf.isSymmSndFDerivAt (by simp)).eq v w]
  ring

end AOCM
