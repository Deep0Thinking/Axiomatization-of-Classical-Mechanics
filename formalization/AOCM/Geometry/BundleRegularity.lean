/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Frames
public import AOCM.Geometry.LinearMapRegularity
public import AOCM.Geometry.MassMetric

/-!
# Smoothness criteria for intrinsic bundle fields

Finite-dimensional evaluation criteria recover smooth cotangent, endomorphism
and bilinear fields from local pairings. The existing scalar-differential and
field criteria are shared by the Koszul connection and holonomic pullbacks.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- The differential of a smooth scalar is a smooth cotangent section locally. -/
theorem scalarDifferential_contMDiffAt {Q : ConfigurationManifold}
    {f : Q.Carrier → ℝ} {q : Q.Carrier}
    (hf : ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ f q) :
    ContMDiffAt Q.model Q.cotangentModel ∞
      (fun r => (⟨r, mvfderiv Q.model f r⟩ : Q.CotangentBundle)) q := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have h := hf.mfderiv_const (m := ∞) (by simp)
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

/-- A smooth scalar differentiated along a smooth field remains smooth. -/
theorem scalarFieldRate_contMDiffAt {Q : ConfigurationManifold}
    {f : Q.Carrier → ℝ} {X : VectorField Q} {q : Q.Carrier}
    (hf : ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ f q)
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ (fun r => mvfderiv Q.model f r (X r)) q := by
  exact (Bundle.contMDiffAt_totalSpace.mp ((scalarDifferential_contMDiffAt hf).clm_bundle_apply hX)).2

/-- A constant vector in a smooth trivialization gives a smooth local field. -/
theorem trivializedField_contMDiffAt {Q : ConfigurationManifold}
    (e : TangentTrivialization Q) [MemTrivializationAtlas e] {q : Q.Carrier}
    (hq : q ∈ e.baseSet) (u : Q.ModelSpace) :
    ContMDiffAt Q.model Q.model.tangent ∞
      (fun r => (⟨r, e.symmL ℝ r u⟩ : Q.KinematicState)) q := by
  have hu : ContMDiffAt Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace)) ∞
      (fun r : Q.Carrier => (⟨r, u⟩ : Bundle.TotalSpace Q.ModelSpace
        (Bundle.Trivial Q.Carrier Q.ModelSpace))) q := by
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, contMDiffAt_const⟩
  exact (e.contMDiffAt_symmL (IB := Q.model) (n := ∞) hq).clm_bundle_apply hu

/-- A cotangent section is smooth when its pairing with every smooth local field is smooth. -/
theorem cotangent_contMDiffAt_of_pairings {Q : ConfigurationManifold}
    (β : (q : Q.Carrier) → Q.Covector q) (q : Q.Carrier)
    (h : ∀ X : VectorField Q,
      ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q →
      ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ (fun r => β r (X r)) q) :
    ContMDiffAt Q.model Q.cotangentModel ∞
      (fun r => (⟨r, β r⟩ : Q.CotangentBundle)) q := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
  have he := trivializedField_contMDiffAt e (mem_baseSet_trivializationAt _ _ _) u
  have hβ := h (fun r => e.symmL ℝ r u) he
  convert! hβ using 1
  funext r
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ r _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

/-- An endomorphism section is smooth when its action on every smooth local field is smooth. -/
theorem tangentEndomorphism_contMDiffAt_of_apply {Q : ConfigurationManifold}
    (A : (q : Q.Carrier) → Q.Velocity q →L[ℝ] Q.Velocity q) (q : Q.Carrier)
    (h : ∀ X : VectorField Q,
      ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q →
      ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, A r (X r)⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.ModelSpace)) ∞
      (fun r => (⟨r, A r⟩ : Bundle.TotalSpace (Q.ModelSpace →L[ℝ] Q.ModelSpace)
        (fun r => Q.Velocity r →L[ℝ] Q.Velocity r))) q := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
  have he := trivializedField_contMDiffAt e (mem_baseSet_trivializationAt _ _ _) u
  have hA := (Bundle.contMDiffAt_totalSpace.mp (h (fun r => e.symmL ℝ r u) he)).2
  apply hA.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with r hr
  unfold ContinuousLinearMap.inCoordinates
  change e.continuousLinearMapAt ℝ r _ = _
  exact e.continuousLinearMapAt_apply_of_mem ℝ hr _

/-- Smoothness at a point gives differentiability throughout a neighborhood. -/
theorem smoothField_eventually_mdifferentiableAt {Q : ConfigurationManifold}
    {X : VectorField Q} {q : Q.Carrier}
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q) :
    ∀ᶠ r in nhds q, MDifferentiableAt Q.model Q.model.tangent
      (fun s => (⟨s, X s⟩ : Q.KinematicState)) r := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp))
  exact h.mono (fun _ hr => hr.mdifferentiableAt (by norm_num))

/-- A bilinear cotangent-valued field is smooth when all smooth local pairings are smooth. -/
theorem bilinear_contMDiffAt_of_pairings {Q : ConfigurationManifold}
    (A : (q : Q.Carrier) → Q.Velocity q →L[ℝ] Q.Covector q) (q : Q.Carrier)
    (h : ∀ X Y : VectorField Q,
      ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q →
      ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q →
      ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ (fun r => A r (X r) (Y r)) q) :
    ContMDiffAt Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.CotangentModelSpace)) ∞
      (fun r => (⟨r, A r⟩ : Bundle.TotalSpace (Q.ModelSpace →L[ℝ] Q.CotangentModelSpace)
        (fun r => Q.Velocity r →L[ℝ] Q.Covector r))) q := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
  let ec := trivializationAt Q.CotangentModelSpace Q.Covector q
  have he := trivializedField_contMDiffAt e (mem_baseSet_trivializationAt _ _ _) u
  have hA := cotangent_contMDiffAt_of_pairings (fun r => A r (e.symmL ℝ r u)) q
    (fun Y hY => h _ Y he hY)
  have hc := (Bundle.contMDiffAt_totalSpace.mp hA).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [ec.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with r hr
  unfold ContinuousLinearMap.inCoordinates
  change ec.continuousLinearMapAt ℝ r _ = _
  exact ec.continuousLinearMapAt_apply_of_mem ℝ hr _

end AOCM
