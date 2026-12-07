/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicBasic
public import AOCM.Lagrangian.MetricHessian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Regular constraint covectors and their Gram matrix

The supplied regular equations have independent actual differentials.
Their inverse-metric Gram matrix is symmetric, positive definite and smooth.
Tangent-kernel equality and regular-level-set construction are separate results.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- A regular global equation description of the image of a supplied embedding. -/
structure ConstraintEquations {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M) (k : ℕ) where
  positive : 0 < k
  bounded : k ≤ M.dim
  function : ContMDiffMap M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) M.Carrier (EuclideanSpace ℝ (Fin k)) ∞
  regular : ∀ x, function x = 0 → Function.Surjective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) function x)
  realizes : Set.range i.toFun = {x | function x = 0}

namespace ConstraintEquations
variable {Q M : ConfigurationManifold} {i : HolonomicConstraint Q M} {k : ℕ}
  (f : ConstraintEquations i k)

def component (a : Fin k) : SmoothScalar M :=
  ⟨fun x => f.function x a,
    ((PiLp.proj 2 (fun _ : Fin k => ℝ) a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contMDiff (n := ∞)).comp f.function.contMDiff⟩

def differential (a : Fin k) (x : M.Carrier) : M.Covector x := mfderiv M.model 𝓘(ℝ, ℝ) (f.component a) x

/-- The supplied embedding takes its values in the stated zero level. -/
theorem function_zero (q : Q.Carrier) : f.function (i.toFun q) = 0 := by
  have h : i.toFun q ∈ Set.range i.toFun := ⟨q, rfl⟩
  rw [f.realizes] at h
  exact h

/-- Each constraint covector is the corresponding component of the actual differential. -/
theorem differential_apply (a : Fin k) (x : M.Carrier) (w : M.Velocity x) :
    f.differential a x w = (show EuclideanSpace ℝ (Fin k) from mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function x w) a := by
  let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin k => ℝ) a
  have hd := mfderiv_comp x p.mdifferentiableAt (f.function.contMDiff.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv, p.fderiv] at hd
  exact congrArg (fun A => A w) hd

/-- Regularity makes the actual component covectors linearly independent. -/
theorem sum_differential_eq_zero_iff (q : Q.Carrier) (c : Fin k → ℝ) :
    (∑ a, c a • f.differential a (i.toFun q)) = 0 ↔ c = 0 := by
  constructor
  · intro hc
    funext a
    obtain ⟨w, hw⟩ := f.regular _ (f.function_zero q) (EuclideanSpace.single a 1)
    have he := congrArg (fun α : M.Covector (i.toFun q) => α w) hc
    simp only [sum_apply, smul_apply, smul_eq_mul,
      zero_apply, f.differential_apply, hw] at he
    simpa [PiLp.single_apply] using he
  · rintro rfl
    simp

def gram (h : MassMetric M) (q : Q.Carrier) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => f.differential a (i.toFun q) (h.sharp (i.toFun q) (f.differential b (i.toFun q)))

/-- The inverse metric pairs the constraint covectors symmetrically. -/
theorem gram_symmetric (h : MassMetric M) (q : Q.Carrier) (a b : Fin k) :
    f.gram h q a b = f.gram h q b a := by
  have hab := h.symmetric (i.toFun q)
    (h.sharp (i.toFun q) (f.differential a (i.toFun q)))
    (h.sharp (i.toFun q) (f.differential b (i.toFun q)))
  simpa only [gram, ← MassMetric.flat_apply, h.flat_sharp] using hab

/-- The Gram quadratic form is the squared metric norm of the raised covector sum. -/
theorem gram_quadratic (h : MassMetric M) (q : Q.Carrier) (c : Fin k → ℝ) :
    c ⬝ᵥ (f.gram h q *ᵥ c) =
      h.form (i.toFun q)
        (h.sharp (i.toFun q) (∑ a, c a • f.differential a (i.toFun q)))
        (h.sharp (i.toFun q) (∑ a, c a • f.differential a (i.toFun q))) := by
  rw [← MassMetric.flat_apply, h.flat_sharp]
  simp only [dotProduct, Matrix.mulVec, gram, sum_apply,
    smul_apply, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hs := f.gram_symmetric h q a b
  change f.differential a _ (h.sharp _ (f.differential b _)) =
    f.differential b _ (h.sharp _ (f.differential a _)) at hs
  rw [hs]
  ring

theorem gram_positive (h : MassMetric M) (q : Q.Carrier) : (f.gram h q).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · ext a b
    exact f.gram_symmetric h q b a
  · intro c hc
    rw [show star c = c from star_trivial c, f.gram_quadratic]
    apply h.positive
    intro hz
    have he := congrArg (h.flat (i.toFun q)) hz
    rw [h.flat_sharp, map_zero] at he
    exact hc ((f.sum_differential_eq_zero_iff q c).mp he)

/-- Smoothness of the actual constraint covectors in the cotangent bundle. -/
theorem differential_smooth (a : Fin k) :
    ContMDiff M.model M.cotangentModel ∞
      (fun x => (⟨x, f.differential a x⟩ : M.CotangentBundle)) := by
  intro x
  exact scalarDifferential_contMDiffAt ((f.component a).contMDiff x)

/-- Every entry of the Gram matrix is smooth on the constraint manifold. -/
theorem gram_smooth (h : MassMetric M) (a b : Fin k) :
    ContMDiff Q.model 𝓘(ℝ, ℝ) ∞ (fun q => f.gram h q a b) := by
  intro q
  have hα := ((f.differential_smooth a) (i.toFun q)).comp q (i.embedding.contMDiff q)
  have hβ := ((f.differential_smooth b) (i.toFun q)).comp q (i.embedding.contMDiff q)
  have hs := (h.sharp_smooth (i.toFun q)).comp q (i.embedding.contMDiff q)
  exact (Bundle.contMDiffAt_totalSpace.mp (hα.clm_bundle_apply (F₂ := ℝ)
    (E₂ := Bundle.Trivial M.Carrier ℝ) (hs.clm_bundle_apply hβ))).2

end ConstraintEquations
end AOCM
