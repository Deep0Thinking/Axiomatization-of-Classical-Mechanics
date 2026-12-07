/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Tangent
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Unique multipliers for ideal reaction covectors

The annihilator of the constraint tangent space is the image of the dual
constraint differential. Its component covectors give unique coefficients.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.ConstraintEquations
variable {Q M : ConfigurationManifold} {i : HolonomicConstraint Q M} {k : ℕ}
  (f : ConstraintEquations i k)

/-- Unique coefficients in the actual constraint covectors. -/
theorem ideal_iff_multipliers (q : Q.Carrier) (ρ : M.Covector (i.toFun q)) :
    i.IsIdealReaction q ρ ↔ ∃! coeff : Fin k → ℝ,
      ρ = ∑ a, coeff a • f.differential a (i.toFun q) := by
  let A : M.Velocity (i.toFun q) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap
  constructor
  · intro hρ
    have hann : ρ.toLinearMap ∈ A.ker.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      obtain ⟨u, rfl⟩ := (f.tangent_eq_kernel q).symm ▸ hv
      exact congrArg (fun α => α u) hρ
    rw [← A.range_dualMap_eq_dualAnnihilator_ker] at hann
    obtain ⟨ℓ, hℓ⟩ := hann
    let c : Fin k → ℝ := fun a => ℓ (EuclideanSpace.single a 1)
    have hc : ρ = ∑ a, c a • f.differential a (i.toFun q) := by
      apply ContinuousLinearMap.ext
      intro v
      have he := congrArg (fun p => p v) hℓ
      have hb := congrArg ℓ ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr (A v))
      simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
        smul_eq_mul] at hb
      calc
        ρ v = ℓ (A v) := he.symm
        _ = ∑ a, c a * f.differential a (i.toFun q) v := by
          rw [← hb]
          apply Finset.sum_congr rfl
          intro a _
          rw [f.differential_apply]
          exact mul_comm _ _
        _ = _ := by simp only [sum_apply, smul_apply, smul_eq_mul]
    refine ⟨c, hc, ?_⟩
    intro d hd
    have hsub : (∑ a, (d a - c a) • f.differential a (i.toFun q)) = 0 := by
      calc
        _ = (∑ a, d a • f.differential a (i.toFun q)) -
            (∑ a, c a • f.differential a (i.toFun q)) :=
          (Finset.sum_congr rfl (fun a _ => sub_smul (d a) (c a) (f.differential a (i.toFun q)))).trans
            (Finset.sum_sub_distrib _ _)
        _ = 0 := by rw [← hd, ← hc, sub_self]
    exact sub_eq_zero.mp ((f.sum_differential_eq_zero_iff q (d - c)).mp hsub)
  · rintro ⟨c, hc, _⟩
    apply ContinuousLinearMap.ext
    intro u
    have hz : A (i.differential q u) = 0 := f.tangent_le_kernel q ⟨u, rfl⟩
    have hd (a : Fin k) : f.differential a (i.toFun q) (i.differential q u) = 0 := by
      rw [f.differential_apply]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v a) hz
    change ρ (i.differential q u) = 0
    rw [hc]
    simp only [sum_apply, smul_apply, smul_eq_mul, hd, mul_zero, Finset.sum_const_zero]

end AOCM.ConstraintEquations
