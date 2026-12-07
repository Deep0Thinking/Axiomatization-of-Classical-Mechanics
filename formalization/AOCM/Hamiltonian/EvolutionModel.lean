/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Evolution.LocalEvolution
public import AOCM.Evolution.MotionSpecification
public import AOCM.Hamiltonian.Motion
public import AOCM.Hamiltonian.StateSpace
public import AOCM.Hamiltonian.SymplecticMotion

/-!
# Cotangent Hamiltonian models of evolution

A smooth time-dependent Hamiltonian determines a clock-normalized evolution
field on its admitted phase domain. Its normalized integral curves are exactly
the existing Hamiltonian motions.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

section OpenSubset

variable {E V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace V] [TopologicalSpace M] [ChartedSpace V M]
  {J : ModelWithCorners ℝ E V} [IsManifold J ∞ M]

set_option backward.isDefEq.respectTransparency false in
private theorem smooth_openSubtype_tangent_section
    (O : TopologicalSpace.Opens M) [Nonempty O]
    (v : (z : O) → TangentSpace J z)
    (hv : ContMDiff J J.tangent ∞
      (fun z : O => (⟨z.val, v z⟩ : TangentBundle J M))) :
    ContMDiff J J.tangent ∞
      (fun z : O => (⟨z, v z⟩ : TangentBundle J O)) := by
  let e := O.openPartialHomeomorphSubtypeCoe inferInstance
  have hf (z : O) : ContMDiffAt J J ∞ e.symm z.val := by
    apply contMDiffAt_subtype_iff.mp
    have he : (fun w : O => e.symm w.val) = id := by
      funext w
      exact e.left_inv (by trivial)
    rw [he]
    exact contMDiffAt_id
  have hfOn : ContMDiffOn J J ∞ e.symm O := fun z hz => (hf ⟨z, hz⟩).contMDiffWithinAt
  have he : e.MDifferentiable J J := by
    refine ⟨?_, ?_⟩
    · exact ((contMDiff_subtype_val (I := J) (n := ∞)).mdifferentiable (by simp)).mdifferentiableOn
    · simpa only [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] using
        hfOn.mdifferentiableOn (by simp)
  have hT := tangentMap_contMDiffOn_open hfOn O.isOpen
  intro z
  have hreg := ((hT (⟨z.val, v z⟩ : TangentBundle J M) z.property).contMDiffAt
    ((O.isOpen.preimage (FiberBundle.continuous_proj E (TangentSpace J))).mem_nhds z.property)).comp z (hv z)
  convert! hreg using 1
  funext w
  have h := tangentMap_left_inverse e he (⟨w, v w⟩ : TangentBundle J O) (by trivial)
  have hi : tangentMap J J e (⟨w, v w⟩ : TangentBundle J O) =
      (⟨w.val, v w⟩ : TangentBundle J M) := by
    change Bundle.TotalSpace.mk' E w.val
      (mfderiv J J (Subtype.val : O → M) w (v w)) = _
    rw [(hasMFDerivAt_openSubtype_val O w).mfderiv]
    rfl
  rw [hi] at h
  exact h.symm

end OpenSubset

namespace PhaseDomain

/-- Regard the admitted time–phase states as a generic evolution domain. -/
def toStateDomain {Q : ConfigurationManifold} (Ω : PhaseDomain Q) :
    StateDomain Q.phaseStateSpace :=
  ⟨Ω.openSet, Ω.nonempty⟩

end PhaseDomain

namespace Hamiltonian

variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)

attribute [local instance]
  Canonical.instNormedAddCommGroupCotangentModelSpace
  Canonical.instNormedSpaceRealCotangentModelSpace
  Canonical.instNormedAddCommGroupPhaseModelSpace
  Canonical.instNormedSpaceRealPhaseModelSpace
  Canonical.instNormedAddCommGroupContinuousLinearMapRealIdPhaseModelSpace
  Canonical.instNormedSpaceRealContinuousLinearMapIdPhaseModelSpace
  Canonical.instTopologicalSpaceTotalSpacePhaseSpaceContinuousLinearMapRealIdPhaseModelSpaceCovector
  Canonical.instFiberBundlePhaseSpaceContinuousLinearMapRealIdPhaseModelSpaceCovector
  Canonical.instVectorBundleRealPhaseSpaceContinuousLinearMapIdPhaseModelSpaceCovector

set_option backward.isDefEq.respectTransparency false in
/-- The phase differential varies smoothly in both time and phase state. -/
theorem phaseDifferential_smooth :
    ContMDiff Q.extendedPhaseModel
      (Q.cotangentModel.prod 𝓘(ℝ, Q.PhaseModelSpace →L[ℝ] ℝ)) ∞
      (fun z : Ω.Point => (⟨z.val.2, H.phaseDifferential z⟩ :
        Bundle.TotalSpace (Q.PhaseModelSpace →L[ℝ] ℝ) (Canonical.Covector Q))) := by
  intro z₀
  apply (contMDiffAt_hom_bundle _).mpr
  have hg : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞
      (fun z : Ω.Point => z.val.2) := contMDiff_snd.comp contMDiff_subtype_val
  refine ⟨hg z₀, ?_⟩
  let f : Ω.Point → Q.PhaseSpace → ℝ := fun z ζ => H.extend (z.val.1, ζ)
  have hf : ContMDiffAt (Q.extendedPhaseModel.prod Q.cotangentModel) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (z₀, z₀.val.2) :=
    (H.extend_contMDiffAt z₀).comp (z₀, z₀.val.2)
      ((contMDiffAt_fst.comp _ (contMDiff_subtype_val.contMDiffAt.comp _ contMDiffAt_fst)).prodMk
        contMDiffAt_snd)
  have hd := hf.mfderiv f (fun z : Ω.Point => z.val.2) (hg z₀) (m := ∞) (by simp)
  convert! hd using 1
  funext z
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have hr (r₀ r : ℝ) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).continuousLinearMapAt ℝ r =
        ContinuousLinearMap.id ℝ ℝ := by
    rw [(tangentBundleCore 𝓘(ℝ, ℝ) ℝ).trivializationAt_continuousLinearMapAt (by simp)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  change (Bundle.Trivial.trivialization Q.PhaseSpace ℝ).continuousLinearMapAt ℝ z.val.2 ∘L
      (H.phaseDifferential z).comp
        ((trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel)
          z₀.val.2).symmL ℝ z.val.2) = _
  rw [hr, Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The time-dependent Hamiltonian field is a smooth family of phase tangent vectors. -/
theorem field_smooth :
    ContMDiff Q.extendedPhaseModel Q.cotangentModel.tangent ∞
      (fun z : Ω.Point => (⟨z.val.2, H.field z⟩ :
        TangentBundle Q.cotangentModel Q.PhaseSpace)) := by
  exact ((Canonical.sharp_smooth Q).comp
    (contMDiff_snd.comp contMDiff_subtype_val)).clm_bundle_apply H.phaseDifferential_smooth

set_option backward.isDefEq.respectTransparency false in
/-- Adjoining unit time velocity gives a smooth tangent section on the phase domain. -/
theorem liftedField_smooth :
    ContMDiff Q.extendedPhaseModel Q.extendedPhaseModel.tangent ∞
      (fun z : Ω.Point => (⟨z, ((1 : ℝ), H.field z)⟩ :
        TangentBundle Q.extendedPhaseModel Ω.Point)) := by
  apply smooth_openSubtype_tangent_section
  have ht : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ).tangent ∞
      (fun z : Ω.Point => (⟨z.val.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    have hp : ContMDiff Q.extendedPhaseModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : Ω.Point => (z.val.1, (1 : ℝ))) :=
      (contMDiff_fst.comp contMDiff_subtype_val).prodMk contMDiff_const
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ, ℝ)) (n := ∞)) using 1
      exact chartedSpaceSelf_prod
    exact hs.comp hp
  exact contMDiff_equivTangentBundleProd_symm.comp (ht.prodMk H.field_smooth)

set_option backward.isDefEq.respectTransparency false in
/-- The Hamiltonian evolution field is the phase field with unit clock component. -/
def evolutionField : EvolutionField Ω.toStateDomain where
  toFun z := (1, H.field z)
  time_component z := by
    let z' : Ω.Point := z
    change mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ)
      (fun w : Ω.Point => w.val.1) z' ((1 : ℝ), H.field z') = (1 : ℝ)
    have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := Q.cotangentModel)
      (z'.val : Q.ExtendedPhaseSpace)).comp z'
      (hasMFDerivAt_openSubtype_val Ω.openSet z')
    exact congrArg (fun A : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ =>
      A ((1 : ℝ), H.field z')) h.mfderiv

/-- The smooth Hamiltonian construction lies in the C¹ evolution subclass. -/
instance evolutionField_isC1 : H.evolutionField.IsC1 :=
  ⟨H.liftedField_smooth.of_le (by simp)⟩

/-- The lifted Hamiltonian field advances the physical clock at unit rate. -/
theorem evolutionField_time_component (z : Ω.Point) :
    mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) (fun w : Ω.Point => w.val.1) z
      ((1 : ℝ), H.field z) = (1 : ℝ) :=
  H.evolutionField.time_component z

set_option backward.isDefEq.respectTransparency false in
/-- Projecting the extended Hamiltonian field to phase space recovers the prescribed phase field. -/
theorem evolutionField_phase_component (z : Ω.Point) :
    mfderiv Q.extendedPhaseModel Q.cotangentModel (fun w : Ω.Point => w.val.2) z
      (H.evolutionField.toFun z) = H.field z := by
  have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := Q.cotangentModel)
    (z.val : Q.ExtendedPhaseSpace)).comp z
    (hasMFDerivAt_openSubtype_val Ω.openSet z)
  exact congrArg (fun A : (ℝ × Q.PhaseModelSpace) →L[ℝ] Q.PhaseModelSpace =>
    A ((1 : ℝ), H.field z)) h.mfderiv

set_option backward.isDefEq.respectTransparency false in
/-- The unit clock and the prescribed phase derivative determine the extended field uniquely. -/
theorem eq_evolutionField_of_phase_component (Γ : EvolutionField Ω.toStateDomain)
    (hΓ : ∀ z : Ω.Point,
      mfderiv Q.extendedPhaseModel Q.cotangentModel (fun w : Ω.Point => w.val.2) z
        (Γ.toFun z) = H.field z) :
    Γ = H.evolutionField := by
  apply EvolutionField.ext
  change (fun z : Ω.Point => Γ.toFun z) = (fun z : Ω.Point => H.evolutionField.toFun z)
  funext z
  apply Prod.ext
  · have ht := Γ.time_component z
    change mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ)
      (fun w : Ω.Point => w.val.1) z (Γ.toFun z) = (1 : ℝ) at ht
    have hd := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := Q.cotangentModel)
      (z.val : Q.ExtendedPhaseSpace)).comp z
      (hasMFDerivAt_openSubtype_val Ω.openSet z)
    have he : mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ)
        (fun w : Ω.Point => w.val.1) z (Γ.toFun z) = (Γ.toFun z).1 :=
      congrArg (fun A : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ => A (Γ.toFun z)) hd.mfderiv
    exact he.symm.trans ht
  · have hp := hΓ z
    have hd := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := Q.cotangentModel)
      (z.val : Q.ExtendedPhaseSpace)).comp z
      (hasMFDerivAt_openSubtype_val Ω.openSet z)
    have he : mfderiv Q.extendedPhaseModel Q.cotangentModel
        (fun w : Ω.Point => w.val.2) z (Γ.toFun z) = (Γ.toFun z).2 :=
      congrArg (fun A : (ℝ × Q.PhaseModelSpace) →L[ℝ] Q.PhaseModelSpace =>
        A (Γ.toFun z)) hd.mfderiv
    exact he.symm.trans hp

set_option backward.isDefEq.respectTransparency false in
/-- A smooth Hamiltonian has a unique smooth evolution field whose phase projection
is the Hamiltonian vector field; no Legendre-invertibility hypothesis is required. -/
theorem existsUnique_evolutionField :
    ∃! Γ : EvolutionField Ω.toStateDomain,
      ContMDiff Q.extendedPhaseModel Q.extendedPhaseModel.tangent ∞
        (fun z : Ω.Point => (⟨z, Γ.toFun z⟩ : TangentBundle Q.extendedPhaseModel Ω.Point)) ∧
      ∀ z : Ω.Point,
        mfderiv Q.extendedPhaseModel Q.cotangentModel (fun w : Ω.Point => w.val.2) z
          (Γ.toFun z) = H.field z := by
  refine ⟨H.evolutionField, ⟨H.liftedField_smooth, H.evolutionField_phase_component⟩, ?_⟩
  intro Γ hΓ
  exact H.eq_evolutionField_of_phase_component Γ hΓ.2

/-- A time-dependent cotangent Hamiltonian determines a generic evolution model. -/
def toEvolutionModel : EvolutionModel :=
  EvolutionModel.mk Q.phaseStateSpace Ω.toStateDomain H.evolutionField

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 : H.toEvolutionModel.field.IsC1 := H.evolutionField_isC1

/-- Lift an admitted phase history by adjoining its physical time. -/
def liftHistory (_H : Hamiltonian Ω) {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet) :
    ContMDiffMap 𝓘(ℝ, ℝ) Q.extendedPhaseModel I.Point Ω.Point 1 :=
  ⟨fun t => ⟨(t.val, σ t), hσ t⟩, by
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (fun t : I.Point => (⟨(t.val, σ t), hσ t⟩ : Ω.Point)) Set.univ t).mp
      ((contMDiff_subtype_val.prodMk σ.contMDiff) t)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of a time lift has unit time component and the original phase derivative. -/
theorem liftHistory_mfderiv {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet) (t : I.Point) :
    mfderiv 𝓘(ℝ, ℝ) Q.extendedPhaseModel (H.liftHistory σ hσ) t (1 : ℝ) =
      (1, mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) := by
  have hi := (hasMFDerivAt_openSubtype_val Ω.openSet (H.liftHistory σ hσ t)).comp t
    (((H.liftHistory σ hσ).contMDiff.mdifferentiable (by simp) t).hasMFDerivAt)
  have hp := (I.hasMFDerivAt_val t).prodMk
    ((σ.contMDiff.mdifferentiable (by simp) t).hasMFDerivAt)
  have hi' : HasMFDerivAt 𝓘(ℝ, ℝ) Q.extendedPhaseModel
      (fun u : I.Point => (u.val, σ u)) t
      (mfderiv 𝓘(ℝ, ℝ) Q.extendedPhaseModel (H.liftHistory σ hσ) t) := by
    convert! hi using 1
  rw [← hi'.mfderiv, hp.mfderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Hamilton's phase equation is exactly the generic normalized evolution equation of its lift. -/
theorem isMotion_iff_liftHistory {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet) :
    H.IsMotion σ ↔ H.toEvolutionModel.IsMotion (H.liftHistory σ hσ) := by
  constructor
  · intro h
    refine ⟨fun _ => rfl, ?_⟩
    intro t
    obtain ⟨ht, he⟩ := h t
    change mfderiv 𝓘(ℝ, ℝ) Q.extendedPhaseModel (H.liftHistory σ hσ) t (1 : ℝ) =
      ((1 : ℝ), H.field (H.liftHistory σ hσ t))
    rw [H.liftHistory_mfderiv]
    exact Prod.ext rfl he
  · intro h t
    refine ⟨hσ t, ?_⟩
    have he : mfderiv 𝓘(ℝ, ℝ) Q.extendedPhaseModel (H.liftHistory σ hσ) t (1 : ℝ) =
        ((1 : ℝ), H.field (H.liftHistory σ hσ t)) := h.2 t
    rw [H.liftHistory_mfderiv] at he
    exact congrArg Prod.snd he

/-- Bundle the normalized evolution motion determined by a Hamiltonian phase motion. -/
def toEvolutionMotion {I : TimeInterval} (σ : History Q I) (hσ : H.IsMotion σ) :
    H.toEvolutionModel.Motion I :=
  EvolutionModel.Motion.ofIsMotion
    (H.liftHistory σ (fun t => (hσ t).choose))
    ((H.isMotion_iff_liftHistory σ _).mp hσ)

/-- The normalized evolution motion has the original phase history. -/
@[simp] theorem toEvolutionMotion_stateHistory {I : TimeInterval}
    (σ : History Q I) (hσ : H.IsMotion σ) :
    (H.toEvolutionMotion σ hσ).stateHistory = σ := by
  apply ContMDiffMap.ext
  intro t
  rfl

/-- The state projection of any normalized Hamiltonian evolution motion satisfies Hamilton's equation. -/
theorem stateHistory_isMotion {I : TimeInterval} (η : H.toEvolutionModel.Motion I) :
    H.IsMotion η.stateHistory := by
  have ha (t : I.Point) : (t.val, η.stateHistory t) ∈ Ω.openSet := by
    rw [← η.curve_eq_time_state t]
    exact (η.curve t).property
  apply (H.isMotion_iff_liftHistory η.stateHistory ha).mpr
  have he : H.liftHistory η.stateHistory ha = η.curve := by
    apply ContMDiffMap.ext
    intro t
    apply Subtype.ext
    exact (η.curve_eq_time_state t).symm
  rw [he]
  exact η.isMotion

/-- Reconstructing the phase history and lifting it recovers the normalized motion. -/
@[simp] theorem toEvolutionMotion_stateHistory_inverse {I : TimeInterval}
    (η : H.toEvolutionModel.Motion I) :
    H.toEvolutionMotion η.stateHistory (H.stateHistory_isMotion η) = η := by
  apply EvolutionModel.Motion.ext
  intro t
  apply Subtype.ext
  exact (η.curve_eq_time_state t).symm

/-- Hamiltonian phase motions and normalized generic evolution motions carry the same data. -/
def motionEquiv (I : TimeInterval) :
    {σ : History Q I // H.IsMotion σ} ≃ H.toEvolutionModel.Motion I where
  toFun σ := H.toEvolutionMotion σ.val σ.property
  invFun η := ⟨η.stateHistory, H.stateHistory_isMotion η⟩
  left_inv σ := Subtype.ext (H.toEvolutionMotion_stateHistory σ.val σ.property)
  right_inv := H.toEvolutionMotion_stateHistory_inverse

end Hamiltonian

namespace Hamiltonian

/-- A candidate phase history with domain admission, independent of Hamilton's law. -/
structure AdmissibleHistory {Q : ConfigurationManifold} (Ω : PhaseDomain Q)
    (I : TimeInterval) where
  /-- The native C¹ history in cotangent phase space. -/
  history : History Q I
  /-- Every time–phase pair belongs to the supplied admitted domain. -/
  admitted : ∀ t : I.Point, (t.val, history t) ∈ Ω.openSet

namespace AdmissibleHistory

variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} {I : TimeInterval}

/-- Domain-admission proofs do not distinguish phase histories. -/
@[ext] theorem ext {σ τ : AdmissibleHistory Ω I} (h : σ.history = τ.history) : σ = τ := by
  cases σ
  cases τ
  cases h
  rfl

end AdmissibleHistory
end Hamiltonian

/-- Hamilton's equations in symplectic form, imposed on an admitted phase history.
The canonical form is paired with its actual phase derivative. -/
def HamiltonianPrinciple {Q : ConfigurationManifold} {Ω : PhaseDomain Q}
    (H : Hamiltonian Ω) {I : TimeInterval} (σ : Hamiltonian.AdmissibleHistory Ω I) : Prop :=
  ∀ (t : I.Point) (w : Canonical.Tangent Q (σ.history t)),
    Canonical.form Q (σ.history t)
      (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ.history t (1 : ℝ)) w =
        H.phaseDifferential ⟨(t.val, σ.history t), σ.admitted t⟩ w

/-- The admitted-history principle is the native symplectic equation, with admission
already carried by the history rather than quantified again in the law. -/
theorem hamiltonianPrinciple_iff_symplecticEquation {Q : ConfigurationManifold}
    {Ω : PhaseDomain Q} (H : Hamiltonian Ω) {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory Ω I) :
    HamiltonianPrinciple H σ ↔ H.SatisfiesSymplecticEquation σ.history := by
  constructor
  · intro h t
    exact ⟨σ.admitted t, h t⟩
  · intro h t
    exact (h t).choose_spec

/-- A cotangent Hamiltonian model records the configuration, admitted phase domain,
and smooth Hamiltonian. The Hamiltonian principle selects its native motions. -/
structure CotangentHamiltonianModel where
  configuration : ConfigurationManifold
  domain : PhaseDomain configuration
  hamiltonian : Hamiltonian domain

namespace CotangentHamiltonianModel

variable (P : CotangentHamiltonianModel)

/-- A native Hamiltonian motion satisfies the Hamiltonian principle. -/
def IsMotion {I : TimeInterval} (σ : Hamiltonian.AdmissibleHistory P.domain I) : Prop :=
  HamiltonianPrinciple P.hamiltonian σ

/-- The admitted histories selected by the Hamiltonian principle. -/
abbrev Motion (I : TimeInterval) :=
  {σ : Hamiltonian.AdmissibleHistory P.domain I // P.IsMotion σ}

/-- Nondegeneracy identifies the native principle with the solved phase equation. -/
theorem isMotion_iff_phaseEquation {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    P.IsMotion σ ↔ P.hamiltonian.IsMotion σ.history :=
  (hamiltonianPrinciple_iff_symplecticEquation P.hamiltonian σ).trans
    (P.hamiltonian.isMotion_iff_symplecticEquation σ.history).symm

/-- Forget the supplied Hamiltonian while retaining the evolution it determines. -/
def toEvolutionModel (P : CotangentHamiltonianModel) : EvolutionModel :=
  P.hamiltonian.toEvolutionModel

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 : P.toEvolutionModel.field.IsC1 :=
  P.hamiltonian.toEvolutionModel_isC1

/-- The common field is the Hamiltonian phase field with its unit clock component. -/
@[simp] theorem toEvolutionModel_field :
    P.toEvolutionModel.field = P.hamiltonian.evolutionField := rfl

/-- Adjoin physical time to the supplied admitted phase history. -/
def liftHistory {I : TimeInterval} (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    ContMDiffMap 𝓘(ℝ, ℝ) P.configuration.extendedPhaseModel I.Point P.domain.Point 1 :=
  P.hamiltonian.liftHistory σ.history σ.admitted

/-- Internal interpretation of native histories, their principle and the canonical lift. -/
def motionSpecification :
    MotionSpecification P.configuration.phaseStateSpace P.domain.toStateDomain where
  History := Hamiltonian.AdmissibleHistory P.domain
  law := P.IsMotion
  lift := P.liftHistory
  lift_time := fun _ _ => rfl
  lift_injective := by
    intro I σ τ h
    apply Hamiltonian.AdmissibleHistory.ext
    apply ContMDiffMap.ext
    intro t
    exact congrArg (fun z : P.domain.Point => z.val.2) (congrArg (fun f => f t) h)

/-- The evolution equation selects exactly the histories satisfying the Hamiltonian principle. -/
theorem toEvolutionModel_motion_iff {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion (P.liftHistory σ) ↔ P.IsMotion σ :=
  (P.hamiltonian.isMotion_iff_liftHistory σ.history σ.admitted).symm.trans
    (P.isMotion_iff_phaseEquation σ).symm

/-- The native phase-motion interface includes admission; the lower-level phase
criterion reconstructs that admission without changing the underlying history. -/
def phaseMotionEquiv (I : TimeInterval) :
    P.Motion I ≃ {σ : Hamiltonian.History P.configuration I // P.hamiltonian.IsMotion σ} where
  toFun σ := ⟨σ.val.history, (P.isMotion_iff_phaseEquation σ.val).mp σ.property⟩
  invFun σ :=
    ⟨⟨σ.val, fun t => (σ.property t).choose⟩,
      (P.isMotion_iff_phaseEquation ⟨σ.val, fun t => (σ.property t).choose⟩).mpr σ.property⟩
  left_inv _ := Subtype.ext (Hamiltonian.AdmissibleHistory.ext rfl)
  right_inv _ := rfl

/-- Native Hamiltonian motions and evolution motions correspond through the canonical lift. -/
def motionEquiv (I : TimeInterval) : P.Motion I ≃ P.toEvolutionModel.Motion I :=
  (P.phaseMotionEquiv I).trans (P.hamiltonian.motionEquiv I)

/-- Every evolution motion has exactly one admitted Hamiltonian phase history. -/
theorem motionEquiv_bijective (I : TimeInterval) : Function.Bijective (P.motionEquiv I) :=
  (P.motionEquiv I).bijective

/-- The inverse correspondence is projection to the original phase history. -/
theorem motionEquiv_stateHistory {I : TimeInterval} (σ : P.Motion I) :
    (P.motionEquiv I σ).stateHistory = σ.val.history :=
  P.hamiltonian.toEvolutionMotion_stateHistory σ.val.history
    ((P.isMotion_iff_phaseEquation σ.val).mp σ.property)

/-- The forward correspondence is the prescribed physical-time lift. -/
theorem motionEquiv_curve {I : TimeInterval} (σ : P.Motion I) :
    (P.motionEquiv I σ).curve = P.liftHistory σ.val := rfl

end CotangentHamiltonianModel

end AOCM
