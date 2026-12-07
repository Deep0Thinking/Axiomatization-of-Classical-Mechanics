/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.TangentLift
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Pullback of the Euler–Lagrange residual

A local scalar pullback identity and the corresponding momentum identity
imply the residual identity. No invertibility of the configuration map
is required; the second-derivative terms cancel by Hessian symmetry.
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

/-- Pulling back a Lagrangian and its momentum pulls back the Euler–Lagrange residual.
No injectivity, surjectivity or equality of configuration dimensions is required. -/
theorem residual_tangentLift (f : E → F) (K : State E → ℝ) (L : State F → ℝ)
    (P : State E → E →L[ℝ] ℝ) (R : State F → F →L[ℝ] ℝ)
    (y X : State E) (u : E) (hf : ContDiffAt ℝ 2 f y.2.1)
    (hL : DifferentiableAt ℝ L (tangentLift f y))
    (hP : DifferentiableAt ℝ P y) (hR : DifferentiableAt ℝ R (tangentLift f y))
    (hK : K =ᶠ[𝓝 y] L ∘ tangentLift f)
    (hp : (fun z => P z u) =ᶠ[𝓝 y]
      (fun z => R (tangentLift f z) (fderiv ℝ f z.2.1 u)))
    (hRv : ∀ w, R (tangentLift f y) w = fderiv ℝ L (tangentLift f y) (0,(0,w)))
    (hX : X.2.1 = y.2.2) :
    fderiv ℝ P y X u - fderiv ℝ K y (0,(u,0)) =
      fderiv ℝ R (tangentLift f y) (fderiv ℝ (tangentLift f) y X) (fderiv ℝ f y.2.1 u) -
        fderiv ℝ L (tangentLift f y) (0,(fderiv ℝ f y.2.1 u,0)) := by
  have hT := tangentLift_hasFDerivAt f y hf
  have hconf := congrArg (fun A => A (0,(u,0)))
    ((hK.fderiv_eq (𝕜 := ℝ)).trans (hL.hasFDerivAt.comp y hT).fderiv)
  change fderiv ℝ K y (0,(u,0)) =
    fderiv ℝ L (tangentLift f y) (fderiv ℝ (tangentLift f) y (0,(u,0))) at hconf
  rw [tangentLift_fderiv f y hf] at hconf
  simp only [map_zero, zero_add] at hconf
  have hsplit : fderiv ℝ K y (0,(u,0)) =
      fderiv ℝ L (tangentLift f y) (0,(fderiv ℝ f y.2.1 u,0)) +
        R (tangentLift f y) (fderiv ℝ (fderiv ℝ f) y.2.1 u y.2.2) := by
    rw [hconf, hRv, ← map_add]
    congr 1
    simp
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fst
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hU := (hdf.comp y hx).clm_apply (hasFDerivAt_const u y)
  have hleft := hP.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have hright := (hR.hasFDerivAt.comp y hT).clm_apply hU
  have he := congrArg (fun A => A X)
    (hleft.fderiv.symm.trans ((hp.fderiv_eq (𝕜 := ℝ)).trans hright.fderiv))
  change P y 0 + fderiv ℝ P y X u =
    R (tangentLift f y) (fderiv ℝ f y.2.1 0 + fderiv ℝ (fderiv ℝ f) y.2.1 X.2.1 u) +
      fderiv ℝ R (tangentLift f y) (fderiv ℝ (tangentLift f) y X) (fderiv ℝ f y.2.1 u) at he
  simp only [map_zero, zero_add, hX] at he
  rw [(hf.isSymmSndFDerivAt (by norm_num)).eq y.2.2 u] at he
  linarith

end AOCM.Coordinates
