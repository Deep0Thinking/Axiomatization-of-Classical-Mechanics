/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicBasic

/-!
# Tangents to an embedded configuration manifold

A smooth local retraction of the actual embedding identifies derivatives
of maps locally valued in its image with embedded tangent vectors.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

/-- A smooth embedding has a smooth local retraction on its actual image. -/
theorem exists_localRetraction (q : Q.Carrier) :
    ∃ r : M.Carrier → Q.Carrier,
      ContMDiffAt M.model Q.model ∞ r (i.toFun q) ∧ r (i.toFun q) = q ∧
      ∀ᶠ x in 𝓝[Set.range i.toFun] (i.toFun q), i.toFun (r x) = x := by
  let h := i.embedding.isImmersion.isImmersionAt q
  let φ := h.domChart
  let ψ := h.codChart
  let P : M.ModelSpace →L[ℝ] Q.ModelSpace :=
    (ContinuousLinearMap.fst ℝ Q.ModelSpace h.complement).comp h.equiv.symm.toContinuousLinearMap
  have hn (y : Q.Carrier) (hy : y ∈ φ.source) :
      ψ (i.toFun y) = h.equiv (φ y, 0) := by
    have he := h.writtenInCharts ((h.domChart.extend Q.model).map_source (show y ∈ (h.domChart.extend Q.model).source by
      simpa only [OpenPartialHomeomorph.extend_source] using hy))
    simpa only [φ, ψ, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv hy] using he
  have hp (y : Q.Carrier) (hy : y ∈ φ.source) : P (ψ (i.toFun y)) = φ y := by
    rw [hn y hy]
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      h.equiv.symm_apply_apply]
    rfl
  let r : M.Carrier → Q.Carrier := φ.symm ∘ P ∘ ψ
  have hr (y : Q.Carrier) (hy : y ∈ φ.source) : r (i.toFun y) = y := by
    change φ.symm (P (ψ (i.toFun y))) = y
    rw [hp y hy, φ.left_inv hy]
  refine ⟨r, ?_, hr q h.mem_domChart_source, ?_⟩
  · have hψ := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source
    have hφ := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      (φ.map_source h.mem_domChart_source)
    have hPψ : ContMDiffAt M.model 𝓘(ℝ, Q.ModelSpace) ∞ (P ∘ ψ) (i.toFun q) :=
      (P.contMDiff (n := ∞) (ψ (i.toFun q))).comp _ hψ
    have hφ' : ContMDiffAt 𝓘(ℝ, Q.ModelSpace) Q.model ∞ φ.symm ((P ∘ ψ) (i.toFun q)) := by
      change ContMDiffAt 𝓘(ℝ, Q.ModelSpace) Q.model ∞ φ.symm (P (ψ (i.toFun q)))
      rw [hp q h.mem_domChart_source]
      exact hφ
    exact hφ'.comp _ hPψ
  · have hi := i.embedding.isEmbedding.isInducing.image_mem_nhdsWithin
      (φ.open_source.mem_nhds h.mem_domChart_source)
    filter_upwards [hi] with x hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [hr y hy]

/-- Differentiating a map locally valued in the embedded image gives a tangent in the embedding range. -/
theorem derivative_range_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : E → M.Carrier} {x : E} (q : Q.Carrier)
    (hα : MDifferentiableAt 𝓘(ℝ, E) M.model α x) (hx : α x = i.toFun q)
    (hmem : ∀ᶠ y in 𝓝 x, α y ∈ Set.range i.toFun) :
    LinearMap.range (mfderiv 𝓘(ℝ, E) M.model α x).toLinearMap ≤
      LinearMap.range (i.differential q).toLinearMap := by
  obtain ⟨r, hr, hrq, he⟩ := i.exists_localRetraction q
  have ht : Filter.Tendsto α (𝓝 x) (𝓝[Set.range i.toFun] (i.toFun q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc := hα.continuousAt
      change Filter.Tendsto α (𝓝 x) (𝓝 (α x)) at hc
      simpa only [hx] using hc, hmem⟩
  have heq : i.toFun ∘ (r ∘ α) =ᶠ[𝓝 x] α := ht.eventually he
  have hr' : MDifferentiableAt M.model Q.model r (α x) := by
    rw [hx]
    exact hr.mdifferentiableAt (by simp)
  have hi' : MDifferentiableAt Q.model M.model i.toFun ((r ∘ α) x) := by
    rw [Function.comp_apply, hx, hrq]
    exact i.embedding.contMDiff.mdifferentiable (by simp) q
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := M.model)
  rw [mfderiv_comp x hi' (hr'.comp x hα), mfderiv_comp x hr' hα,
    Function.comp_apply, hx, hrq] at hd
  have hbase : (r ∘ α) x = q := by simp only [Function.comp_apply, hx, hrq]
  rw [hbase] at hd
  rintro v ⟨u, rfl⟩
  refine ⟨mfderiv M.model Q.model r (i.toFun q) (mfderiv 𝓘(ℝ, E) M.model α x u), ?_⟩
  exact congrArg (fun A => A u) hd

end AOCM.HolonomicConstraint
