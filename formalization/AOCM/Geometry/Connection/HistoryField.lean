/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Restriction
public import AOCM.Kinematics.ScalarDerivative

/-!
# Tangent fields and scalar differentiation along histories

Fields have their values in the tangent fiber at the current configuration.
Regularity is measured in the actual tangent bundle, independently of any frame.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- A tangent-vector family along the specified history. -/
abbrev HistoryField (γ : ConfigurationHistory Q I) := (t : I.Point) → Q.Velocity (γ t)



namespace HistoryField

variable {γ : ConfigurationHistory Q I} (W : HistoryField γ)
  {ι : Type*} (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

/-- C¹ regularity as a map into TQ, with the prescribed base history. -/
def IsC1 : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) Q.model.tangent 1 (fun t => (⟨γ t, W t⟩ : Q.KinematicState))

/-- Components of a field along a history in a local tangent frame. -/
def coefficient (i : ι) (t : I.Point) : ℝ :=
  e.localFrameCoeff Q.model b i (γ t) (W t)

theorem coefficient_eq (i : ι) (t : I.Point) (ht : γ t ∈ e.baseSet) :
    coefficient W e b i t = b.repr (e (⟨γ t, W t⟩ : Q.KinematicState)).2 i := by
  simpa only [coefficient, FiberBundle.extend_apply_self] using
    (e.localFrameCoeff_eq_coeff (I := Q.model) (b := b)
      (s := FiberBundle.extend Q.ModelSpace (W t)) (i := i) ht)

theorem coefficient_contMDiffAt (i : ι) (t : I.Point) (ht : γ t ∈ e.baseSet)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) Q.model.tangent 1
      (fun s => (⟨γ s, W s⟩ : Q.KinematicState)) t) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (coefficient W e b i) t := by
  let l : Q.ModelSpace →ₗ[ℝ] ℝ :=
    { toFun := fun v => b.repr v i
      map_add' := by simp
      map_smul' := by simp }
  have hc := (e.contMDiffAt_iff (e.mem_source.mpr ht)).mp hW
  have hl : ContMDiff 𝓘(ℝ, Q.ModelSpace) 𝓘(ℝ, ℝ) 1 l.toContinuousLinearMap :=
    l.toContinuousLinearMap.contDiff.contMDiff
  apply (hl.contMDiffAt.comp t hc.2).congr_of_eventuallyEq
  filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds ht)] with s hs
  exact coefficient_eq W e b i s hs

theorem frame_sum [Fintype ι] (t : I.Point) (ht : γ t ∈ e.baseSet) :
    W t = ∑ i, coefficient W e b i t • e.localFrame b i (γ t) := by
  simpa only [coefficient, FiberBundle.extend_apply_self] using
    (e.eq_sum_localFrameCoeff_smul (I := Q.model) (b := b)
      (s := FiberBundle.extend Q.ModelSpace (W t)) ht)

end HistoryField

end AOCM
