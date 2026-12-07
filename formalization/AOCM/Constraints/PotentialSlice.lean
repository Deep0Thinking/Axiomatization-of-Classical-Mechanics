/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicBasic
public import AOCM.Geometry.OpenSubsetDerivative
public import AOCM.Kinematics.OpenConfiguration
public import AOCM.Lagrangian.MetricHessianCoordinates
public import AOCM.Lagrangian.NaturalDomain

/-!
# Criticality and second derivatives on admitted configurations

At a fixed time, an open potential domain defines an open configuration
manifold. The potential is a smooth scalar there. Local minimum tests concern
this admitted manifold, and do not assume smoothness at excluded collisions.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Open restrictions inherit their original tangent model and chart derivatives.
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- The inclusion of a nonempty open configuration set is a smooth constraint embedding. -/
def ConfigurationManifold.openInclusion (Q : ConfigurationManifold)
    (O : TopologicalSpace.Opens Q.Carrier) (hne : (O : Set Q.Carrier).Nonempty) :
    HolonomicConstraint (Q.openRestriction O hne) Q :=
  ⟨Subtype.val, by
    change Manifold.IsSmoothEmbedding Q.model Q.model ∞ (Subtype.val : O → Q.Carrier)
    exact Manifold.IsSmoothEmbedding.of_opens O⟩

namespace PotentialDomain
variable {Q : ConfigurationManifold} (B : PotentialDomain Q)

/-- The admitted configurations at a specified time. This set can be empty. -/
def configurationSlice (t : ℝ) : TopologicalSpace.Opens Q.Carrier :=
  ⟨{q | (t, q) ∈ B.openSet}, B.openSet.isOpen.preimage
    (continuous_const.prodMk continuous_id)⟩

/-- A configuration manifold for a nonempty time slice of the potential domain. -/
abbrev sliceConfiguration (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet) : ConfigurationManifold :=
  Q.openRestriction (B.configurationSlice t) hne

/-- The inclusion of the admitted time slice into the original configuration manifold. -/
def sliceInclusion (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet) :
    HolonomicConstraint (B.sliceConfiguration t hne) Q :=
  Q.openInclusion (B.configurationSlice t) hne

/-- The inherited tangent identification for the open inclusion is the identity. -/
theorem sliceInclusion_differential (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet)
    (q : (B.sliceConfiguration t hne).Carrier) :
    (B.sliceInclusion t hne).differential q = ContinuousLinearMap.id ℝ Q.ModelSpace :=
  (hasMFDerivAt_openSubtype_val (I := Q.model) (B.configurationSlice t) q).mfderiv

/-- Restrict an existing smooth scalar to an admitted configuration slice. -/
def restrictScalar (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet) (V : SmoothScalar Q) :
    SmoothScalar (B.sliceConfiguration t hne) :=
  ⟨fun q => V q.val, by
    change ContMDiff Q.model 𝓘(ℝ, ℝ) ∞ _
    exact V.contMDiff.comp contMDiff_subtype_val⟩

/-- Restriction to an open set preserves a scalar differential in the inherited charts. -/
theorem restrictScalar_differential (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet)
    (V : SmoothScalar Q) (q : (B.sliceConfiguration t hne).Carrier) :
    mfderiv Q.model 𝓘(ℝ, ℝ) (B.restrictScalar t hne V) q =
      mfderiv Q.model 𝓘(ℝ, ℝ) V q.val := by
  have h := mfderiv_comp q (V.contMDiff.mdifferentiable (by simp) q.val)
    (hasMFDerivAt_openSubtype_val (I := Q.model) (B.configurationSlice t) q).mdifferentiableAt
  erw [(hasMFDerivAt_openSubtype_val (I := Q.model) (B.configurationSlice t) q).mfderiv,
    ContinuousLinearMap.comp_id] at h
  exact h

end PotentialDomain

namespace SmoothPotentialOn
variable {Q : ConfigurationManifold} {B : PotentialDomain Q} (U : SmoothPotentialOn B)

/-- A potential at fixed time, defined only on the admitted open configuration manifold. -/
def slice (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet) :
    SmoothScalar (B.sliceConfiguration t hne) :=
  ⟨fun q => U ⟨(t, q.val), q.property⟩, by
    have hs : ContMDiff Q.model (𝓘(ℝ, ℝ).prod Q.model) ∞
        (fun q : (B.sliceConfiguration t hne).Carrier => (t, q.val)) :=
      contMDiff_const.prodMk contMDiff_subtype_val
    have h := (ContMDiff.subtypeVal_comp_iff B.openSet
      (fun q : (B.sliceConfiguration t hne).Carrier =>
        (⟨(t, q.val), q.property⟩ : B.Point))).mp hs
    change ContMDiff Q.model 𝓘(ℝ, ℝ) ∞ _
    exact U.contMDiff.comp h⟩

/-- The derivative on the admitted manifold is the original configuration differential. -/
theorem slice_differential (t : ℝ) (hne : ∃ q, (t, q) ∈ B.openSet)
    (q : (B.sliceConfiguration t hne).Carrier) :
    mfderiv Q.model 𝓘(ℝ, ℝ) (U.slice t hne) q =
      U.configurationDifferential t q.val := by
  have he : (U.slice t hne : (B.sliceConfiguration t hne).Carrier → ℝ) =
      (fun x => U.extend (t, x)) ∘ Subtype.val := by
    funext x
    exact (U.extend_at ⟨_, x.property⟩).symm
  rw [he]
  have hU := ((U.extend_contMDiffAt ⟨_, q.property⟩).comp q.val
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  erw [mfderiv_comp q hU
    (hasMFDerivAt_openSubtype_val (I := Q.model) (B.configurationSlice t) q).mdifferentiableAt,
    (hasMFDerivAt_openSubtype_val (I := Q.model) (B.configurationSlice t) q).mfderiv]
  erw [ContinuousLinearMap.comp_id]
  exact (U.configurationDifferential_eq_mfderiv t q.val q.property).symm

/-- Positive second variation implies a strict local minimum; a local minimum has
nonnegative second variation. These are potential tests, not a dynamical stability theorem. -/
theorem slice_minimum_test (g : MassMetric Q) (t : ℝ)
    (hne : ∃ q, (t, q) ∈ B.openSet) (q : (B.sliceConfiguration t hne).Carrier)
    (hc : U.configurationDifferential t q.val = 0) :
    let gO := (B.sliceInclusion t hne).inducedMetric g
    ((∀ u : (B.sliceConfiguration t hne).Velocity q, u ≠ 0 →
        0 < gO.hessian (U.slice t hne) q u u) →
      ∀ᶠ r in 𝓝 q, r ≠ q → U.slice t hne q < U.slice t hne r) ∧
    (IsLocalMin (U.slice t hne) q →
      ∀ u : (B.sliceConfiguration t hne).Velocity q,
        0 ≤ gO.hessian (U.slice t hne) q u u) := by
  apply MassMetric.hessian_minimum_test
  rw [U.slice_differential, hc]

end SmoothPotentialOn
end AOCM
