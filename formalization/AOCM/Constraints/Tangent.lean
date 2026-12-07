/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.EmbeddingTangent
public import AOCM.Constraints.Equations
public import Mathlib.Analysis.Calculus.Implicit

/-!
# Tangent kernels of regular constraint equations

The normed-space implicit function theorem parametrizes local level sets.
Together with the embedding retraction, it proves the actual tangent-kernel
identity and the original dimension statement.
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

/-- Every embedded tangent annihilates the actual equation differential. -/
theorem tangent_le_kernel (q : Q.Carrier) :
    LinearMap.range (i.differential q).toLinearMap ≤
      LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap := by
  have he : f.function ∘ i.toFun = fun _ => 0 := funext (f.function_zero)
  have hd := mfderiv_comp q (f.function.contMDiff.mdifferentiable (by simp) (i.toFun q))
    (i.embedding.contMDiff.mdifferentiable (by simp) q)
  rw [he, mfderiv_const] at hd
  rintro v ⟨u, rfl⟩
  change mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q) (i.differential q u) = 0
  exact (congrArg (fun A => A u) hd).symm

/-- Every vector in the equation kernel is realized by the derivative of a local level map. -/
theorem kernel_le_tangent (q : Q.Carrier) :
    LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap ≤
      LinearMap.range (i.differential q).toLinearMap := by
  let φ := ConfigurationChart.centeredAt (i.toFun q)
  have hq : i.toFun q ∈ φ.chart.source := mem_chart_source _ _
  let a := φ.chart (i.toFun q)
  let F : M.ModelSpace → EuclideanSpace ℝ (Fin k) := f.function ∘ φ.chart.symm
  have hφ : φ.chart.MDifferentiable M.model 𝓘(ℝ, M.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hφi := (φ.smooth_symm a (φ.chart.map_source hq)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hq))
  have hF : ContDiffAt ℝ ∞ F a :=
    ((f.function.contMDiff (φ.chart.symm a)).comp a hφi).contDiffAt
  let A : M.ModelSpace →L[ℝ] EuclideanSpace ℝ (Fin k) := fderiv ℝ F a
  have hA : A = (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).comp
      (mfderiv 𝓘(ℝ, M.ModelSpace) M.model φ.chart.symm a) := by
    change fderiv ℝ (f.function ∘ φ.chart.symm) a = _
    have hnorm : mfderiv 𝓘(ℝ, M.ModelSpace) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        (f.function ∘ φ.chart.symm) a = fderiv ℝ (f.function ∘ φ.chart.symm) a := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hnorm, mfderiv_comp a
      (f.function.contMDiff.mdifferentiable (by simp) _) (hφi.mdifferentiableAt (by simp))]
    rw [φ.chart.left_inv hq]
  have hsurj : Function.Surjective A := by
    rw [hA]
    exact (f.regular _ (f.function_zero q)).comp
      (hφ.symm.mfderiv_surjective (φ.chart.map_source hq))
  have htop : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hs : HasStrictFDerivAt F A a := hF.hasStrictFDerivAt (by simp)
  let g : A.ker → M.ModelSpace := hs.implicitFunction F A htop (F a)
  have hg0 : g 0 = a := hs.implicitFunction_apply_image htop
  have hgd : HasFDerivAt g A.ker.subtypeL 0 := (hs.to_implicitFunction htop).hasFDerivAt
  let α : A.ker → M.Carrier := φ.chart.symm ∘ g
  have hα0 : α 0 = i.toFun q := by
    change φ.chart.symm (g 0) = _
    rw [hg0]
    exact φ.chart.left_inv hq
  have hφg : MDifferentiableAt 𝓘(ℝ, M.ModelSpace) M.model φ.chart.symm (g 0) := by
    rw [hg0]
    exact hφi.mdifferentiableAt (by simp)
  have hα : MDifferentiableAt 𝓘(ℝ, A.ker) M.model α 0 :=
    hφg.comp 0 hgd.differentiableAt.mdifferentiableAt
  have hlevel : ∀ᶠ u in 𝓝 (0 : A.ker), F (g u) = F a := by
    have ht : Filter.Tendsto (fun u : A.ker => (F a, u)) (𝓝 0) (𝓝 (F a, 0)) :=
      continuousAt_const.prodMk continuousAt_id
    exact ht.eventually (hs.map_implicitFunction_eq htop)
  have hmem : ∀ᶠ u in 𝓝 (0 : A.ker), α u ∈ Set.range i.toFun := by
    filter_upwards [hlevel] with u hu
    rw [f.realizes]
    change F (g u) = 0
    rw [hu]
    change f.function (φ.chart.symm (φ.chart (i.toFun q))) = 0
    rw [φ.chart.left_inv hq, f.function_zero q]
  have hrange := i.derivative_range_le q hα hα0 hmem
  intro v hv
  have hc : A (mfderiv M.model 𝓘(ℝ, M.ModelSpace) φ.chart (i.toFun q) v) = 0 := by
    rw [hA]
    change mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)
      (mfderiv 𝓘(ℝ, M.ModelSpace) M.model φ.chart.symm a
        (mfderiv M.model 𝓘(ℝ, M.ModelSpace) φ.chart (i.toFun q) v)) = 0
    have hinv := congrArg (fun L => L v) (hφ.symm_comp_deriv hq)
    change mfderiv 𝓘(ℝ, M.ModelSpace) M.model φ.chart.symm a
      (mfderiv M.model 𝓘(ℝ, M.ModelSpace) φ.chart (i.toFun q) v) = v at hinv
    rw [hinv]
    exact hv
  let u : A.ker := ⟨mfderiv M.model 𝓘(ℝ, M.ModelSpace) φ.chart (i.toFun q) v, hc⟩
  apply hrange
  refine ⟨u, ?_⟩
  change mfderiv 𝓘(ℝ, A.ker) M.model (φ.chart.symm ∘ g) 0 u = v
  rw [mfderiv_comp 0 hφg hgd.differentiableAt.mdifferentiableAt, hg0, mfderiv_eq_fderiv, hgd.fderiv]
  exact congrArg (fun L => L v) (hφ.symm_comp_deriv hq)

/-- The actual tangent range is exactly the kernel of the regular constraint differential. -/
theorem tangent_eq_kernel (q : Q.Carrier) :
    LinearMap.range (i.differential q).toLinearMap =
      LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap :=
  le_antisymm (f.tangent_le_kernel q) (f.kernel_le_tangent q)

theorem dimension_and_tangent : Q.dim = M.dim - k ∧
    (∀ q, LinearMap.range (i.differential q).toLinearMap =
      LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap) ∧
    Module.finrank ℝ (Q.ModelSpace × Q.ModelSpace) = 2 * (M.dim - k) := by
  obtain ⟨q⟩ := Q.nonempty
  let A := (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function (i.toFun q)).toLinearMap
  have hsurj : A.range = ⊤ := LinearMap.range_eq_top.mpr (f.regular _ (f.function_zero q))
  have hi := LinearMap.finrank_range_of_inj (f := (i.differential q).toLinearMap) (i.differential_injective q)
  have hdim := A.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top] at hdim
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) + Module.finrank ℝ A.ker =
    Module.finrank ℝ (M.Velocity (i.toFun q)) at hdim
  rw [finrank_euclideanSpace_fin, M.velocity_finrank] at hdim
  rw [Q.velocity_finrank] at hi
  have hk := congrArg (fun S : Submodule ℝ (M.Velocity (i.toFun q)) => Module.finrank ℝ S) (f.tangent_eq_kernel q)
  change Module.finrank ℝ (LinearMap.range (i.differential q).toLinearMap) = Module.finrank ℝ A.ker at hk
  have hd : Q.dim = M.dim - k := by omega
  refine ⟨hd, f.tangent_eq_kernel, ?_⟩
  simp only [Module.finrank_prod, ConfigurationManifold.ModelSpace, finrank_euclideanSpace_fin, hd]
  omega

end AOCM.ConstraintEquations
