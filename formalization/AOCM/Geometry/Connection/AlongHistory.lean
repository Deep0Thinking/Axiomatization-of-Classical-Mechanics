/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.HistoryField

/-!
# Covariant differentiation along a history

The local formula is constructed from the supplied connection. Its agreement
on overlapping frames is proved before defining the intrinsic operation.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM

namespace HistoryField

variable {Q : ConfigurationManifold} {I : TimeInterval} {γ : ConfigurationHistory Q I}
  {ι : Type*} (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

theorem coefficient_smul (f : I.Point → ℝ) (W : HistoryField γ) (i : ι) :
    coefficient (f • W) e b i = f * coefficient W e b i := by
  funext t
  simp [coefficient, map_smul, smul_eq_mul]

theorem coefficient_sum {κ : Type*} (s : Finset κ) (W : κ → HistoryField γ) (i : ι) :
    coefficient (∑ j ∈ s, W j) e b i = ∑ j ∈ s, coefficient (W j) e b i := by
  funext t
  simp [coefficient, Finset.sum_apply, map_sum]

end HistoryField

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval} {γ : ConfigurationHistory Q I}
  {ι : Type*} [Fintype ι]
  (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

/-- Local candidate for the derivative, meaningful on the frame domain. -/
def localAlong (W : HistoryField γ) (t : I.Point) : Q.Velocity (γ t) :=
  ∑ i, (HistoryField.coefficient W e b i t • conn.cov (e.localFrame b i) (γ t) (γ.velocity t) +
    TimeInterval.scalarDeriv (HistoryField.coefficient W e b i) t • e.localFrame b i (γ t))

/-- The local expression depends only on the field along the history near the time. -/
theorem localAlong_congr (W Z : HistoryField γ) (t : I.Point)
    (h : ∀ᶠ s in 𝓝 t, W s = Z s) : conn.localAlong e b W t = conn.localAlong e b Z t := by
  apply Finset.sum_congr rfl
  intro i _
  have hc : HistoryField.coefficient W e b i =ᶠ[𝓝 t] HistoryField.coefficient Z e b i := by
    filter_upwards [h] with s hs
    exact congrArg (e.localFrameCoeff Q.model b i (γ s)) hs
  rw [hc.eq_of_nhds, TimeInterval.scalarDeriv_congr hc]

theorem localAlong_sum {κ : Type*} (s : Finset κ) (W : κ → HistoryField γ) (t : I.Point)
    (hW : ∀ j ∈ s, ∀ i, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient (W j) e b i) t) :
    conn.localAlong e b (∑ j ∈ s, W j) t = ∑ j ∈ s, conn.localAlong e b (W j) t := by
  simp only [localAlong, HistoryField.coefficient_sum, Finset.sum_apply]
  simp_rw [TimeInterval.scalarDeriv_sum s _ t (fun j hj => hW j hj _)]
  simp only [Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_comm

theorem localAlong_smul (f : I.Point → ℝ) (W : HistoryField γ) (t : I.Point)
    (ht : γ t ∈ e.baseSet)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hW : ∀ i, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient W e b i) t) :
    conn.localAlong e b (f • W) t =
      f t • conn.localAlong e b W t + TimeInterval.scalarDeriv f t • W t := by
  rw [HistoryField.frame_sum W e b t ht]
  simp only [localAlong, HistoryField.coefficient_smul, Pi.mul_apply]
  simp_rw [TimeInterval.scalarDeriv_mul hf (hW _)]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_smul, smul_add, mul_smul, add_assoc]

/-- The new expression extends the original connection on ambient fields. -/
theorem localAlong_restriction (Y : VectorField Q) (t : I.Point) (ht : γ t ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t)) :
    conn.localAlong e b (fun s => Y (γ s)) t = conn.cov Y (γ t) (γ.velocity t) :=
  (conn.cov_frame_alongHistory γ e b Y t ht hY).symm

/-- Two compatible tangent frames define the same derivative along the history. -/
theorem localAlong_frame_independent {κ : Type*} [Fintype κ]
    (e' : TangentTrivialization Q) [MemTrivializationAtlas e']
    (b' : Module.Basis κ ℝ Q.ModelSpace) (W : HistoryField γ) (t : I.Point)
    (ht : γ t ∈ e.baseSet) (ht' : γ t ∈ e'.baseSet)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) Q.model.tangent 1
      (fun s => (⟨γ s, W s⟩ : Q.KinematicState)) t) :
    conn.localAlong e b W t = conn.localAlong e' b' W t := by
  let f := HistoryField.coefficient W e' b'
  let Y (j : κ) : HistoryField γ := fun s => e'.localFrame b' j (γ s)
  let Z (j : κ) : HistoryField γ := f j • Y j
  have hf (j : κ) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f j) t :=
    (HistoryField.coefficient_contMDiffAt W e' b' j t ht' hW).mdifferentiableAt (by simp)
  have hframe (j : κ) : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, e'.localFrame b' j q⟩ : Q.KinematicState)) (γ t) :=
    (contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e' b' j ht').mdifferentiableAt
      (by simp)
  have hY (j : κ) (i : ι) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient (Y j) e b i) t :=
    (frameCoefficient_mdifferentiableAt e b (e'.localFrame b' j) (γ t) ht (hframe j) i).comp t
      (γ.contMDiff.mdifferentiable (by norm_num) t)
  have hZ (j : κ) (i : ι) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient (Z j) e b i) t := by
    rw [show Z j = f j • Y j from rfl, HistoryField.coefficient_smul]
    exact (hf j).mul (hY j i)
  have he : ∀ᶠ s in 𝓝 t, W s = (∑ j, Z j) s := by
    filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e'.open_baseSet.mem_nhds ht')] with s hs
    simpa only [Z, Y, f, Pi.smul_apply', Finset.sum_apply] using HistoryField.frame_sum W e' b' s hs
  rw [conn.localAlong_congr e b W (∑ j, Z j) t he,
    conn.localAlong_sum e b Finset.univ Z t (fun j _ => hZ j)]
  have hterm (j : κ) : conn.localAlong e b (Z j) t =
      f j t • conn.cov (e'.localFrame b' j) (γ t) (γ.velocity t) +
        TimeInterval.scalarDeriv (f j) t • e'.localFrame b' j (γ t) := by
    rw [show Z j = f j • Y j from rfl,
      conn.localAlong_smul e b (f j) (Y j) t ht (hf j) (hY j),
      conn.localAlong_restriction e b (e'.localFrame b' j) t ht (hframe j)]
  simp_rw [hterm]
  rfl

end ReferenceConnection

/-- A C¹ tangent field along a specified C² configuration history. -/
structure C1HistoryField {Q : ConfigurationManifold} {I : TimeInterval}
    (γ : ConfigurationHistory Q I) where
  toFun : HistoryField γ
  regular : toFun.IsC1

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval} {γ : ConfigurationHistory Q I}

/-- Covariant differentiation along a history. Frame independence is proved above. -/
def along (W : C1HistoryField γ) (t : I.Point) : Q.Velocity (γ t) :=
  conn.localAlong (trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t))
    (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis W.toFun t

/-- The intrinsic derivative can be computed in any compatible local frame. -/
theorem along_eq_local {ι : Type*} [Fintype ι]
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace) (W : C1HistoryField γ) (t : I.Point)
    (ht : γ t ∈ e.baseSet) : conn.along W t = conn.localAlong e b W.toFun t :=
  conn.localAlong_frame_independent _ _ e b W.toFun t
    (mem_baseSet_trivializationAt _ _ _) ht (W.regular t)

end ReferenceConnection

end AOCM
