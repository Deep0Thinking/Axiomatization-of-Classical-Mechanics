/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.OpenSubsetDerivative
public import AOCM.Hamiltonian.Canonical

/-!
# Hamiltonian vector fields on open phase domains

`Canonical.field` is the unique vector field defined by the differential of
a smooth scalar function and the canonical two-form. `Canonical.field_smooth`
proves its regularity, including on an empty open domain.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace Canonical
variable (Q : ConfigurationManifold)

-- Reuse the local bundle instances from `Canonical`; do not introduce new structures.
attribute [local instance]
  instNormedAddCommGroupCotangentModelSpace instNormedSpaceRealCotangentModelSpace
  instNormedAddCommGroupPhaseModelSpace instNormedSpaceRealPhaseModelSpace
  instNormedAddCommGroupContinuousLinearMapRealIdPhaseModelSpace
  instNormedSpaceRealContinuousLinearMapIdPhaseModelSpace
  instTopologicalSpaceTotalSpacePhaseSpaceContinuousLinearMapRealIdPhaseModelSpaceCovector
  instFiberBundlePhaseSpaceContinuousLinearMapRealIdPhaseModelSpaceCovector
  instVectorBundleRealPhaseSpaceContinuousLinearMapIdPhaseModelSpaceCovector

/-- The differential of a smooth function on an open phase domain is a smooth ambient covector family. -/
theorem differential_smooth (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) :
    ContMDiff Q.cotangentModel
      (Q.cotangentModel.prod 𝓘(ℝ, Q.PhaseModelSpace →L[ℝ] ℝ)) ∞
      (fun ζ : O => (⟨ζ.val, mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ⟩ :
        Bundle.TotalSpace (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q))) := by
  classical
  let f : Q.PhaseSpace → ℝ := fun ζ => if hζ : ζ ∈ O then h ⟨ζ, hζ⟩ else 0
  have hf (ζ : O) : f ζ.val = h ζ := by simp [f, ζ.property]
  have hreg (ζ : O) : ContMDiffAt Q.cotangentModel 𝓘(ℝ, ℝ) ∞ f ζ.val := by
    apply contMDiffAt_subtype_iff.mp
    simpa only [hf] using h.contMDiff ζ
  have hd (ζ : O) : mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ.val =
      mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ := by
    have hc := ((hreg ζ).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ
      (hasMFDerivAt_openSubtype_val O ζ)
    have he : f ∘ (Subtype.val : O → Q.PhaseSpace) = h := funext hf
    rw [he] at hc
    have hc' : HasMFDerivAt Q.cotangentModel 𝓘(ℝ, ℝ) h ζ
        (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ.val) := by
      convert! hc using 1
    exact hc'.mfderiv.symm
  intro ζ₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiff_subtype_val ζ₀, ?_⟩
  have hD := ((hreg ζ₀).mfderiv_const (m := ∞) (by simp)).comp ζ₀
    (contMDiff_subtype_val ζ₀)
  convert! hD using 1
  funext ζ
  rw [← hd ζ]
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have hr (r₀ r : ℝ) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).continuousLinearMapAt ℝ r =
        ContinuousLinearMap.id ℝ ℝ := by
    rw [(tangentBundleCore 𝓘(ℝ, ℝ) ℝ).trivializationAt_continuousLinearMapAt (by simp)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  change (Bundle.Trivial.trivialization Q.PhaseSpace ℝ).continuousLinearMapAt ℝ ζ.val ∘L
      (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ.val).comp
        ((trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀.val).symmL ℝ ζ.val) =
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (f ζ₀.val)).continuousLinearMapAt ℝ (f ζ.val) ∘L
      (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ.val).comp
        ((trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀.val).symmL ℝ ζ.val)
  rw [hr, Bundle.Trivial.continuousLinearMapAt_trivialization]

/-- The Hamiltonian vector field on an open phase domain, which may be empty. -/
def field (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) (ζ : O) : Tangent Q ζ.val :=
  sharp Q ζ.val (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ)

theorem field_characterization (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) (ζ : O) (w : Tangent Q ζ.val) :
    form Q ζ.val (field Q O h ζ) w = mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ w := by
  exact congrArg (fun p => p w) (form_sharp Q ζ.val _)
theorem field_unique (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) (ζ : O) (X : Tangent Q ζ.val)
    (hX : ∀ w, form Q ζ.val X w = mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ w) :
    X = field Q O h ζ := by
  apply (nondegenerate Q ζ.val).1
  ext w
  exact (hX w).trans (field_characterization Q O h ζ w).symm

theorem field_smooth (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) :
    ContMDiff Q.cotangentModel Q.cotangentModel.tangent ∞
      (fun ζ : O => (⟨ζ.val, field Q O h ζ⟩ : TangentBundle Q.cotangentModel Q.PhaseSpace)) := by
  exact ((sharp_smooth Q).comp contMDiff_subtype_val).clm_bundle_apply (differential_smooth Q O h)

end Canonical

end AOCM
