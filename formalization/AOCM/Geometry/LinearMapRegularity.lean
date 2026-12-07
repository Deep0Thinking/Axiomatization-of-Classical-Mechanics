/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Regularity of finite-dimensional linear-map families

The evaluation criterion is shared by cotangent geometry and connection
regularity. It requires no mechanical law or choice of formulation.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- In a finite-dimensional domain, smoothness of a linear-map family follows from its evaluations. -/
theorem contMDiffAt_clm_of_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    {n : WithTop ℕ∞} {f : M → E →L[ℝ] F} {x : M}
    (hf : ∀ v, ContMDiffAt I 𝓘(ℝ, F) n (fun y => f y v) x) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n f x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  have h : ContMDiffAt I 𝓘(ℝ, Fin d → F) n (fun y => e₂ (f y)) x :=
    contMDiffAt_pi_module_iff.mpr (fun _ => hf _)
  have h' := (e₂.symm.toContinuousLinearMap.contMDiff (n := n) _).comp x h
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) n (fun y => e₂.symm (e₂ (f y))) x at h'
  simpa only [e₂.symm_apply_apply] using h'

end AOCM
