/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.AlongHistory
public import AOCM.Geometry.Connection.HistoryFieldRegularity

/-!
# Covariant acceleration of configuration histories

Covariant acceleration and its continuity. The construction
uses the supplied connection and the actual differentiated history velocity.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval} {γ : ConfigurationHistory Q I}

/-- The local derivative formula gives a continuous tangent field near each admitted time. -/
theorem localAlong_continuousAt {ι : Type*} [Fintype ι]
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace) (W : C1HistoryField γ) (t : I.Point)
    (ht : γ t ∈ e.baseSet) :
    ContinuousAt (fun s => (⟨γ s, conn.localAlong e b W.toFun s⟩ : Q.KinematicState)) t := by
  let c := HistoryField.coefficient W.toFun e b
  let V (i : ι) : HistoryField γ := fun s => conn.cov (e.localFrame b i) (γ s) (γ.velocity s)
  let E (i : ι) : HistoryField γ := fun s => e.localFrame b i (γ s)
  have hc (i : ι) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (c i) t :=
    HistoryField.coefficient_contMDiffAt W.toFun e b i t ht (W.regular t)
  have hE (i : ι) : ContinuousAt (fun s => (⟨γ s, E i s⟩ : Q.KinematicState)) t :=
    ((e.contMDiffOn_localFrame_baseSet (I := Q.model) ∞ b i (γ t) ht).contMDiffAt
      (e.open_baseSet.mem_nhds ht)).continuousAt.comp γ.contMDiff.continuous.continuousAt
  have hV (i : ι) : ContinuousAt (fun s => (⟨γ s, V i s⟩ : Q.KinematicState)) t := by
    have h := conn.cov_contMDiffOn (e.localFrame b i) e.baseSet e.open_baseSet
      (e.contMDiffOn_localFrame_baseSet (I := Q.model) ∞ b i)
    have hs := (((h (γ t) ht).contMDiffAt (e.open_baseSet.mem_nhds ht)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp t (γ.contMDiff.of_le (by norm_num) t)
    exact (hs.clm_bundle_apply (γ.stateHistory_contMDiff.snd t)).continuousAt
  have hsum := HistoryField.continuousAt_sum Finset.univ
    (fun i => c i • V i + TimeInterval.scalarDeriv (c i) • E i) t (fun i _ =>
      HistoryField.continuousAt_add _ _ t
        (HistoryField.continuousAt_smul _ _ t (hc i).continuousAt (hV i))
        (HistoryField.continuousAt_smul _ _ t
          (TimeInterval.scalarDeriv_continuousAt _ t (hc i)) (hE i)))
  simpa only [localAlong, Finset.sum_apply, Pi.add_apply, Pi.smul_apply', c, V, E] using hsum

/-- Intrinsic covariant differentiation maps C¹ fields along a C² history to continuous fields. -/
theorem along_continuous (W : C1HistoryField γ) :
    Continuous (fun t => (⟨γ t, conn.along W t⟩ : Q.KinematicState)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (conn.localAlong_continuousAt e b W t ht).congr_of_eventuallyEq
  filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds ht)] with s hs
  exact congrArg (fun v => (⟨γ s, v⟩ : Q.KinematicState)) (conn.along_eq_local e b W s hs)

/-- The intrinsic operation agrees with differentiation of any ambient representative. -/
theorem along_eq_restriction (W : C1HistoryField γ) (Y : VectorField Q) (t : I.Point)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (γ t))
    (h : ∀ᶠ s in 𝓝 t, W.toFun s = Y (γ s)) :
    conn.along W t = conn.cov Y (γ t) (γ.velocity t) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  rw [conn.along_eq_local e b W t ht, conn.localAlong_congr e b W.toFun _ t h,
    conn.localAlong_restriction e b Y t ht hY]

end ReferenceConnection

namespace ConfigurationHistory

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- The actual velocity of a C² history is a C¹ field along that same history. -/
def velocityField (γ : ConfigurationHistory Q I) : C1HistoryField γ where
  toFun := γ.velocity
  regular := γ.stateHistory_contMDiff.snd

end ConfigurationHistory

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval}

/-- Covariant acceleration: the covariant derivative of the history's actual velocity. -/
def acceleration (γ : ConfigurationHistory Q I) (t : I.Point) : Q.Velocity (γ t) :=
  conn.along γ.velocityField t

/-- Continuity of covariant acceleration. -/
theorem acceleration_continuous (γ : ConfigurationHistory Q I) :
    Continuous (fun t => (⟨γ t, conn.acceleration γ t⟩ : Q.KinematicState)) :=
  conn.along_continuous γ.velocityField

/-- Acceleration in any compatible frame, with scalar coefficients of the actual velocity. -/
theorem acceleration_eq_frame {ι : Type*} [Fintype ι]
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace) (γ : ConfigurationHistory Q I) (t : I.Point)
    (ht : γ t ∈ e.baseSet) :
    conn.acceleration γ t = ∑ i,
      (HistoryField.coefficient γ.velocity e b i t •
        conn.cov (e.localFrame b i) (γ t) (γ.velocity t) +
        TimeInterval.scalarDeriv (HistoryField.coefficient γ.velocity e b i) t •
          e.localFrame b i (γ t)) :=
  conn.along_eq_local e b γ.velocityField t ht

/-- The acceleration components in a compatible tangent frame. Coordinate-frame
specialization still requires identification with the configuration chart. -/
theorem acceleration_components {ι : Type*} [Fintype ι]
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace) (γ : ConfigurationHistory Q I) (k : ι) (t : I.Point)
    (ht : γ t ∈ e.baseSet) :
    e.localFrameCoeff Q.model b k (γ t) (conn.acceleration γ t) =
      TimeInterval.scalarDeriv (HistoryField.coefficient γ.velocity e b k) t +
        ∑ j, HistoryField.coefficient γ.velocity e b j t *
          ∑ i, HistoryField.coefficient γ.velocity e b i t * conn.coefficient e b i j k (γ t) := by
  classical
  let l := e.localFrameCoeff Q.model b k (γ t)
  have hd (j : ι) : l (conn.cov (e.localFrame b j) (γ t) (γ.velocity t)) =
      ∑ i, HistoryField.coefficient γ.velocity e b i t * conn.coefficient e b i j k (γ t) := by
    conv_lhs => rw [HistoryField.frame_sum γ.velocity e b t ht]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hf (j : ι) : l (e.localFrame b j (γ t)) = if j = k then 1 else 0 :=
    frameCoefficient_frame e b j k (γ t) ht
  have h := congrArg l (conn.acceleration_eq_frame e b γ t ht)
  simp only [map_sum, map_add, map_smul, smul_eq_mul, hd, hf, Finset.sum_add_distrib] at h
  simpa [mul_ite, add_comm] using h

theorem acceleration_eq_zero_of_velocity_eq_zero (γ : ConfigurationHistory Q I)
    (hγ : ∀ t, γ.velocity t = 0) (t : I.Point) : conn.acceleration γ t = 0 := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc (a : Fin Q.dim) : HistoryField.coefficient γ.velocity e b a = fun _ => 0 := by
    funext s
    simp only [HistoryField.coefficient, hγ, map_zero]
  have hd (a : Fin Q.dim) : TimeInterval.scalarDeriv (HistoryField.coefficient γ.velocity e b a) t = 0 := by
    rw [hc a]
    simp only [TimeInterval.scalarDeriv, mfderiv_const, zero_apply]
  rw [conn.acceleration_eq_frame e b γ t ht]
  simp_rw [hd, hc]
  simp only [zero_smul, zero_add, Finset.sum_const_zero]

theorem acceleration_eq_zero_of_constant (γ : ConfigurationHistory Q I) (q : Q.Carrier)
    (hγ : ∀ t, γ t = q) (t : I.Point) : conn.acceleration γ t = 0 :=
  conn.acceleration_eq_zero_of_velocity_eq_zero γ (γ.velocity_eq_zero_of_constant q hγ) t

end ReferenceConnection

end AOCM
