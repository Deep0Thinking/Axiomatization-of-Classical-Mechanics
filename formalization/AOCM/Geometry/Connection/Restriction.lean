/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Coefficients
public import AOCM.Kinematics.History

/-!
# Restricting ambient covariant derivatives to histories

The chain rule identifies the local formula along a history and proves
independence of ambient extensions when such extensions exist. This does
not assume that every vector field along a history has an ambient extension,
and does not yet define covariant differentiation for arbitrary such fields.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval} (γ : ConfigurationHistory Q I)

/-- Differentiating an ambient smooth field in the history's velocity direction
gives a C¹ tangent-vector family along the C² history. -/
theorem restriction_contMDiff (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent ∞
      (fun q => (⟨q, Y q⟩ : Q.KinematicState))) :
    ContMDiff 𝓘(ℝ, ℝ) Q.model.tangent 1
      (fun t => (⟨γ t, conn.cov Y (γ t) (γ.velocity t)⟩ : Q.KinematicState)) := by
  have h := conn.regular.contMDiff.contMDiff (σ := Y) (by simpa using hY.contMDiffOn)
  exact (((contMDiffOn_univ.mp h).of_le (by simp)).comp
    (γ.contMDiff.of_le (by norm_num))).clm_bundle_apply
      γ.stateHistory_contMDiff.snd

variable {ι : Type*} [Fintype ι]
  (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

omit conn [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
/-- A frame coefficient differentiated along the history obeys the manifold chain rule. -/
theorem frameCoefficient_alongHistory_deriv (Y : VectorField Q) (i : ι) (t : I.Point)
    (ht : γ t ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => frameCoefficient e b Y i (γ s)) t (1 : ℝ) =
      mfderiv Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Y i) (γ t) (γ.velocity t) := by
  exact mfderiv_comp_apply t (frameCoefficient_mdifferentiableAt e b Y (γ t) ht hY i)
    (γ.contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)

/-- The local formula for a restricted ambient field uses derivatives of its
scalar coefficients along the given history. -/
theorem cov_frame_alongHistory (Y : VectorField Q) (t : I.Point) (ht : γ t ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t)) :
    conn.cov Y (γ t) (γ.velocity t) = ∑ i,
      (frameCoefficient e b Y i (γ t) • conn.cov (e.localFrame b i) (γ t) (γ.velocity t) +
        (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
          (fun s => frameCoefficient e b Y i (γ s)) t (1 : ℝ)) •
            e.localFrame b i (γ t)) := by
  simp_rw [frameCoefficient_alongHistory_deriv γ e b Y _ t ht hY]
  exact conn.cov_frame e b Y (γ t) ht hY (γ.velocity t)

include b in
set_option backward.isDefEq.respectTransparency false in
/-- Agreement of differentiable ambient fields along the history near t is
sufficient for equality of their derivatives along that history at t.
No nonzero-velocity or local injectivity hypothesis is imposed. -/
theorem cov_eq_of_agree_alongHistory_in_frame (Y Z : VectorField Q) (t : I.Point)
    (ht : γ t ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t))
    (hZ : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Z q⟩ : Q.KinematicState)) (γ t))
    (h : ∀ᶠ s in 𝓝 t, Y (γ s) = Z (γ s)) :
    conn.cov Y (γ t) (γ.velocity t) = conn.cov Z (γ t) (γ.velocity t) := by
  rw [conn.cov_frame_alongHistory γ e b Y t ht hY,
    conn.cov_frame_alongHistory γ e b Z t ht hZ]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun s => frameCoefficient e b Y i (γ s)) =ᶠ[𝓝 t]
      (fun s => frameCoefficient e b Z i (γ s)) := by
    filter_upwards [h] with s hs
    exact congrArg (e.localFrameCoeff Q.model b i (γ s)) hs
  have hv := he.eq_of_nhds
  have hd := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
    (he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)))
  exact congrArg₂ (· + ·)
    (congrArg (fun c : ℝ => c • conn.cov (e.localFrame b i) (γ t) (γ.velocity t)) hv)
    (congrArg (fun c : ℝ => c • e.localFrame b i (γ t)) hd)

/-- Ambient extensions that agree along a history give the same derivative there.
The statement is intrinsic; the proof selects a compatible local tangent frame. -/
theorem cov_eq_of_agree_alongHistory (Y Z : VectorField Q) (t : I.Point)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t))
    (hZ : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Z q⟩ : Q.KinematicState)) (γ t))
    (h : ∀ᶠ s in 𝓝 t, Y (γ s) = Z (γ s)) :
    conn.cov Y (γ t) (γ.velocity t) = conn.cov Z (γ t) (γ.velocity t) := by
  let e' := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b' := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  exact conn.cov_eq_of_agree_alongHistory_in_frame γ e' b' Y Z t
    (mem_baseSet_trivializationAt _ _ _) hY hZ h

end AOCM.ReferenceConnection
