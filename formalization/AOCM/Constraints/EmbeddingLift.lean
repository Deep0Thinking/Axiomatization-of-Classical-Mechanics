/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.EmbeddingTangent

/-!
# Smooth lifting into an embedded configuration manifold

A smooth ambient map valued in the embedded image has a smooth intrinsic lift.
Local retractions and embedding injectivity establish smoothness of the chosen
preimages without presupposing their continuity.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

/-- A smooth ambient map whose values lie in the embedded image has a smooth intrinsic lift. -/
theorem exists_smooth_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ContMDiffMap 𝓘(ℝ, E) M.model E M.Carrier ∞)
    (hα : ∀ x, α x ∈ Set.range i.toFun) :
    ∃ s : ContMDiffMap 𝓘(ℝ, E) Q.model E Q.Carrier ∞, ∀ x, i.toFun (s x) = α x := by
  choose s hs using hα
  have hsm : ContMDiff 𝓘(ℝ, E) Q.model ∞ s := by
    intro x
    obtain ⟨r, hr, _, he⟩ := i.exists_localRetraction (s x)
    have ht : Filter.Tendsto α (𝓝 x) (𝓝[Set.range i.toFun] (i.toFun (s x))) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [hs x]
        exact α.contMDiff.continuous.continuousAt,
        Filter.Eventually.of_forall (fun y => ⟨s y, hs y⟩)⟩
    have heq : s =ᶠ[𝓝 x] r ∘ α := by
      filter_upwards [ht.eventually he] with y hy
      exact i.embedding.isEmbedding.injective ((hs y).trans hy.symm)
    have hr' : ContMDiffAt M.model Q.model ∞ r (α x) := by
      rw [← hs x]
      exact hr
    exact (hr'.comp x (α.contMDiff x)).congr_of_eventuallyEq heq
  exact ⟨⟨s, hsm⟩, hs⟩

end AOCM.HolonomicConstraint
