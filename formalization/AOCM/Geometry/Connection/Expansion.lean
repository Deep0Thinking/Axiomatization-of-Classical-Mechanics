/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Acceleration

/-!
# Covariant differentiation of a local finite expansion

The ambient fields need not belong to the chosen tangent-bundle atlas.
This permits coordinate frames from arbitrary smooth configuration charts.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
  {I : TimeInterval} {γ : ConfigurationHistory Q I}

/-- A local finite expansion obeys the connection product rule along the history. -/
theorem along_expansion {ι : Type*} [Fintype ι] (W : C1HistoryField γ)
    (Y : ι → VectorField Q) (f : ι → I.Point → ℝ) (t : I.Point)
    (hY : ∀ i, MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y i q⟩ : Q.KinematicState)) (γ t))
    (hf : ∀ i, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f i) t)
    (he : ∀ᶠ s in 𝓝 t, W.toFun s = ∑ i, f i s • Y i (γ s)) :
    conn.along W t = ∑ i,
      (f i t • conn.cov (Y i) (γ t) (γ.velocity t) +
        TimeInterval.scalarDeriv (f i) t • Y i (γ t)) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let V (i : ι) : HistoryField γ := fun s => Y i (γ s)
  let Z (i : ι) : HistoryField γ := f i • V i
  have hV (i : ι) (k : Fin Q.dim) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient (V i) e b k) t :=
    (frameCoefficient_mdifferentiableAt e b (Y i) (γ t) ht (hY i) k).comp t
      (γ.contMDiff.mdifferentiable (by norm_num) t)
  have hZ (i : ι) (k : Fin Q.dim) : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (HistoryField.coefficient (Z i) e b k) t := by
    rw [show Z i = f i • V i from rfl, HistoryField.coefficient_smul]
    exact (hf i).mul (hV i k)
  have he' : ∀ᶠ s in 𝓝 t, W.toFun s = (∑ i, Z i) s := by
    simpa only [Z, V, Pi.smul_apply', Finset.sum_apply] using he
  rw [conn.along_eq_local e b W t ht,
    conn.localAlong_congr e b W.toFun (∑ i, Z i) t he',
    conn.localAlong_sum e b Finset.univ Z t (fun i _ => hZ i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Z i = f i • V i from rfl,
    conn.localAlong_smul e b (f i) (V i) t ht (hf i) (hV i),
    conn.localAlong_restriction e b (Y i) t ht (hY i)]

end AOCM.ReferenceConnection
