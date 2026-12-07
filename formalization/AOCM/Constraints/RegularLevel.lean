/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicBasic
public import AOCM.Geometry.LevelSet

/-!
# Construction of a regular holonomic configuration manifold

The regular zero level acquires the required configuration structure and
actual smooth embedding. Its dimension and image follow from the constructed
normal charts. The existing ambient hypotheses also provide an equivalent
carrier in the independently quantified universe of the original theorem.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- Construct the regular-level configuration and embedding from the original geometric hypotheses. -/
theorem exists_regular_level_embedding.{u, v} (M : ConfigurationManifold.{u}) (k : ℕ) (hkm : k ≤ M.dim)
    (f : ContMDiffMap M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) M.Carrier (EuclideanSpace ℝ (Fin k)) ∞)
    (hne : {x | f x = 0}.Nonempty)
    (hreg : ∀ x, f x = 0 → Function.Surjective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f x)) :
    ∃ (Q : ConfigurationManifold.{v}) (i : HolonomicConstraint Q M),
      Q.dim = M.dim - k ∧ Set.range i.toFun = {x | f x = 0} := by
  classical
  let E := EuclideanSpace ℝ (Fin (M.dim - k))
  let F := EuclideanSpace ℝ (Fin k)
  have hex : ∀ q : {x // f x = 0}, ∃ c : LevelNormalChart M E F f,
      q.val ∈ c.chart.source := fun q => exists_levelNormalChart M k hkm f q.val (hreg q.val q.property)
  choose c hc using hex
  let S := {x // f x = 0}
  let : SecondCountableTopology S := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : Nonempty S := hne.to_subtype
  let : Small.{v} S := small_of_secondCountable_t0 S
  let X := Shrink.{v} S
  let e : X ≃ S := (equivShrink S).symm
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  let h : X ≃ₜ S := e.toHomeomorphOfIsInducing (Topology.IsInducing.induced e)
  let := transportedLevelChartedSpace M E F f c hc h
  let := transportedLevel_isManifold M E F f c hc h
  let Q : ConfigurationManifold.{v} := {
    dim := M.dim - k
    Carrier := X
    topology := inferInstance
    chartedSpace := inferInstance
    smooth := inferInstance
    hausdorff := h.isEmbedding.t2Space
    secondCountable := h.isEmbedding.secondCountableTopology
    nonempty := ⟨e.symm (Classical.choice inferInstance)⟩ }
  have hdim : Module.finrank ℝ (E × F) = Module.finrank ℝ M.ModelSpace := by
    simp only [Module.finrank_prod, E, F, ConfigurationManifold.ModelSpace,
      finrank_euclideanSpace_fin]
    omega
  let L : (E × F) ≃L[ℝ] M.ModelSpace := ContinuousLinearEquiv.ofFinrankEq hdim
  let i : HolonomicConstraint Q M := {
    toFun := fun x => (h x).val
    embedding := level_inclusion_embedding M E F f c hc h L }
  have hrange : Set.range i.toFun = {x | f x = 0} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact (h q).property
    · intro hx
      exact ⟨h.symm ⟨x, hx⟩, congrArg Subtype.val (h.apply_symm_apply _)⟩
  exact ⟨Q, i, rfl, hrange⟩

end AOCM
