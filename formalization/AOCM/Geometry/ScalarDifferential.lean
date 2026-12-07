/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.MassMetric

/-!
# Finite-order scalar differentials

The differential of a Cⁿ⁺¹ scalar function is a Cⁿ section of the cotangent
bundle. The regularity order is finite; smoothness is not required.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- A scalar function loses one derivative when regarded as a cotangent section. -/
theorem scalarDifferential_contMDiffAt_of_succ {Q : ConfigurationManifold} {n : ℕ}
    {f : Q.Carrier → ℝ} {q : Q.Carrier}
    (hf : ContMDiffAt Q.model 𝓘(ℝ, ℝ) (n + 1) f q) :
    ContMDiffAt Q.model Q.cotangentModel n
      (fun r => (⟨r, mvfderiv Q.model f r⟩ : Q.CotangentBundle)) q := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hf.mfderiv_const (m := n) (by simp)
  convert! h using 1
  funext r
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have hr (r₀ r : ℝ) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).continuousLinearMapAt ℝ r =
        ContinuousLinearMap.id ℝ ℝ := by
    rw [(tangentBundleCore 𝓘(ℝ, ℝ) ℝ).trivializationAt_continuousLinearMapAt (by simp)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  rw [hr]
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ r ∘L _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

end AOCM
