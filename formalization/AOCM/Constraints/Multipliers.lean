/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.MultiplierReconstruction
public import AOCM.Constraints.RegularLevel
public import AOCM.Constraints.SecondVariation

/-!
# Regular-level construction and multiplier equilibrium

The regular-level manifold construction and the checked tangent-kernel
identity prove the original regular-constraint theorem. The original
multiplier equilibrium criterion follows from criticality and ideal reactions.
Second variation and its local minimum tests follow their calculus prerequisites.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- The regular level set acquires an actual embedded configuration manifold. -/
theorem regular_constraint_manifold (M : ConfigurationManifold) (k : ℕ) (hk : 0 < k) (hkm : k ≤ M.dim)
    (f : ContMDiffMap M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) M.Carrier (EuclideanSpace ℝ (Fin k)) ∞)
    (hne : {x | f x = 0}.Nonempty)
    (hreg : ∀ x, f x = 0 → Function.Surjective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f x)) :
    ∃ (Q : ConfigurationManifold) (i : HolonomicConstraint Q M),
      Q.dim = M.dim - k ∧ Set.range i.toFun = {x | f x = 0} ∧
      ∀ q, LinearMap.range (i.differential q).toLinearMap =
        LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f (i.toFun q)).toLinearMap := by
  obtain ⟨Q, i, hd, hrange⟩ := exists_regular_level_embedding M k hkm f hne hreg
  let equations : ConstraintEquations i k := {
    positive := hk
    bounded := hkm
    function := f
    regular := hreg
    realizes := hrange }
  exact ⟨Q, i, hd, hrange, equations.tangent_eq_kernel⟩

namespace HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n) {k : ℕ} (f : ConstraintEquations C.constraint k)

theorem equilibrium_iff_multipliers (hfull : C.domain.openSet = ⊤) (V : SmoothScalar C.ambient)
    (hV : ∀ z, C.applied z = -mfderiv C.ambient.model 𝓘(ℝ, ℝ) V
      (C.constraint.toFun (C.domain.configuration z))) (q₀ : C.configuration.Carrier) :
    C.IsEquilibrium q₀ ↔ ∃! coeff : Fin k → ℝ,
      mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q₀) =
        ∑ a, coeff a • f.differential a (C.constraint.toFun q₀) := by
  rw [C.equilibrium_iff_critical hfull V hV, C.pullScalar_differential]
  exact f.ideal_iff_multipliers q₀ _

end HolonomicNewtonianModel
end AOCM
