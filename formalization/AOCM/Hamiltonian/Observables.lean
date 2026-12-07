/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Basic
public import AOCM.Kinematics.ScalarDerivative
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Poisson observables, canonical changes and local Hamiltonian evolution
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
namespace Canonical
variable {Q : ConfigurationManifold} (O : TopologicalSpace.Opens Q.PhaseSpace)
abbrev Observable := ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞

/-- The differential of f evaluated on the Hamiltonian field of h. -/
def bracketValue (f h : Observable O) (ζ : O) : ℝ :=
  mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ (field Q O h ζ)

theorem bracket_regular (f h : Observable O) :
    ContMDiff Q.cotangentModel 𝓘(ℝ, ℝ) ∞ (bracketValue O f h) := by
  have hb := ContMDiff.clm_bundle_apply
    (F₁ := Q.PhaseModelSpace) (E₁ := TangentSpace Q.cotangentModel)
    (F₂ := ℝ) (E₂ := Bundle.Trivial Q.PhaseSpace ℝ)
    (differential_smooth Q O f) (field_smooth Q O h)
  intro ζ
  exact ((Bundle.contMDiffAt_totalSpace).mp (hb ζ)).2

def bracket (f h : Observable O) : Observable O := ⟨bracketValue O f h, bracket_regular O f h⟩

/-- The Hamiltonian-field construction is additive in its generating observable. -/
theorem field_add (f h : Observable O) (ζ : O) :
    field Q O (f + h) ζ = field Q O f ζ + field Q O h ζ := by
  simp only [field, ContMDiffMap.coe_add,
    mfderiv_add (f.mdifferentiable ζ) (h.mdifferentiable ζ), map_add]

/-- Constant rescaling of an observable rescales its Hamiltonian field. -/
theorem field_smul (c : ℝ) (h : Observable O) (ζ : O) :
    field Q O (c • h) ζ = c • field Q O h ζ := by
  simp only [field, ContMDiffMap.coe_smul,
    const_smul_mfderiv (h.mdifferentiable ζ) c, map_smul]

/-- Antisymmetry follows from the alternating canonical form and the field characterization. -/
theorem bracketValue_antisymm (f h : Observable O) (ζ : O) :
    bracketValue O f h ζ = -bracketValue O h f ζ := by
  calc
    bracketValue O f h ζ = form Q ζ.val (field Q O f ζ) (field Q O h ζ) :=
      (field_characterization Q O f ζ (field Q O h ζ)).symm
    _ = -form Q ζ.val (field Q O h ζ) (field Q O f ζ) := alternating Q _ _ _
    _ = -bracketValue O h f ζ := congrArg Neg.neg (field_characterization Q O h ζ (field Q O f ζ))

/-- Bilinearity, antisymmetry and the product rule of -/
theorem bracket_algebra (f g h : Observable O) (c : ℝ) :
    bracket O (f + g) h = bracket O f h + bracket O g h ∧
    bracket O f (g + h) = bracket O f g + bracket O f h ∧
    bracket O (c • f) h = c • bracket O f h ∧
    bracket O f (c • h) = c • bracket O f h ∧
    bracket O f h = -bracket O h f ∧
    bracket O (f * g) h = f * bracket O g h + g * bracket O f h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContMDiffMap.ext
    intro ζ
    change bracketValue O (f + g) h ζ = bracketValue O f h ζ + bracketValue O g h ζ
    simp only [bracketValue, ContMDiffMap.coe_add,
      mfderiv_add (f.mdifferentiable ζ) (g.mdifferentiable ζ)]
    rfl
  · apply ContMDiffMap.ext
    intro ζ
    change bracketValue O f (g + h) ζ = bracketValue O f g ζ + bracketValue O f h ζ
    simp only [bracketValue, field_add, map_add]
  · apply ContMDiffMap.ext
    intro ζ
    change bracketValue O (c • f) h ζ = c • bracketValue O f h ζ
    simp only [bracketValue, ContMDiffMap.coe_smul,
      const_smul_mfderiv (f.mdifferentiable ζ) c]
    rfl
  · apply ContMDiffMap.ext
    intro ζ
    change bracketValue O f (c • h) ζ = c • bracketValue O f h ζ
    simp only [bracketValue, field_smul, map_smul]
  · apply ContMDiffMap.ext
    intro ζ
    exact bracketValue_antisymm O f h ζ
  · apply ContMDiffMap.ext
    intro ζ
    change bracketValue O (f * g) h ζ = f ζ * bracketValue O g h ζ + g ζ * bracketValue O f h ζ
    simp only [bracketValue, ContMDiffMap.coe_mul,
      ((f.mdifferentiable ζ).hasMFDerivAt.mul (g.mdifferentiable ζ).hasMFDerivAt).mfderiv]
    rfl

end Canonical

namespace Hamiltonian
variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)

def timeDerivative (z : Ω.Point) : ℝ := deriv (fun t => H.extend (t, z.val.2)) z.val.1

def sliceBracket (A : Hamiltonian Ω) (z : Ω.Point) : ℝ := A.phaseDifferential z (H.field z)

/-- The explicit time derivative is the full differential on the unit time vector at fixed phase. -/
theorem timeDerivative_eq_mfderiv (z : Ω.Point) :
    H.timeDerivative z = mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) H.extend z.val (1, 0) := by
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) Q.extendedPhaseModel
      (fun t : ℝ => (t, z.val.2)) z.val.1
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Canonical.Tangent Q z.val.2)) :=
    (hasMFDerivAt_id z.val.1).prodMk (hasMFDerivAt_const z.val.2 z.val.1)
  have hc := mfderiv_comp_apply z.val.1
    ((H.extend_contMDiffAt z).mdifferentiableAt (by simp)) hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv, mfderiv_eq_fderiv] at hc
  exact hc

/-- The time derivative and Hamiltonian contribution are separated. -/
theorem observable_evolution (A : Hamiltonian Ω) {I : TimeInterval} (σ : History Q I)
    (hσ : H.IsMotion σ) (t : I.Point) :
    I.scalarDeriv (fun s => A.extend (s.val, σ s)) t =
      A.timeDerivative ⟨(t.val, σ t), (hσ t).choose⟩ +
        H.sliceBracket A ⟨(t.val, σ t), (hσ t).choose⟩ := by
  let z : Ω.Point := ⟨(t.val, σ t), (hσ t).choose⟩
  have hp := (I.hasMFDerivAt_val t).prodMk
    (σ.contMDiff.mdifferentiable (by simp) t).hasMFDerivAt
  have hc := mfderiv_comp_apply t
    ((A.extend_contMDiffAt z).mdifferentiableAt (by simp)) hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv] at hc
  have he : mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ) = H.field z := (hσ t).choose_spec
  change I.scalarDeriv (fun s => A.extend (s.val, σ s)) t =
    mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) A.extend z.val
      (1, mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) at hc
  rw [he] at hc
  calc
    I.scalarDeriv (fun s => A.extend (s.val, σ s)) t =
        mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) A.extend z.val (1, H.field z) := hc
    _ = mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) A.extend z.val (1, 0) +
        mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) A.extend z.val (0, H.field z) := by
      rw [← map_add]
      exact congrArg (mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) A.extend z.val)
        (Prod.ext (add_zero (1 : ℝ)).symm (zero_add (H.field z)).symm)
    _ = A.timeDerivative z + H.sliceBracket A z := by
      rw [← A.timeDerivative_eq_mfderiv z, ← A.phaseDifferential_apply z (H.field z)]
      rfl

theorem sliceBracket_self (z : Ω.Point) : H.sliceBracket H z = 0 := by
  have he := congrArg (fun p : Canonical.Covector Q z.val.2 => p (H.field z))
    (Canonical.form_sharp Q z.val.2 (H.phaseDifferential z))
  have ha := Canonical.alternating Q z.val.2 (H.field z) (H.field z)
  change Canonical.form Q z.val.2 (H.field z) (H.field z) = H.sliceBracket H z at he
  rw [he] at ha
  linarith

/-- Hamiltonian energy changes only through the explicit time dependence. -/
theorem energy_balance {I : TimeInterval} (σ : History Q I) (hσ : H.IsMotion σ) (t : I.Point) :
    I.scalarDeriv (fun s => H.extend (s.val, σ s)) t =
      H.timeDerivative ⟨(t.val, σ t), (hσ t).choose⟩ := by
  rw [H.observable_evolution H σ hσ t, H.sliceBracket_self, add_zero]

theorem energy_constant {I : TimeInterval} (σ : History Q I) (hσ : H.IsMotion σ)
    (ht : ∀ z, H.timeDerivative z = 0) :
    ∃ c : ℝ, ∀ t : I.Point, H.extend (t.val, σ t) = c := by
  let lift : I.Point → Ω.Point := fun t => ⟨(t.val, σ t), (hσ t).choose⟩
  have hlift : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1 lift := by
    have hbase : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1
        (Subtype.val ∘ lift) := contMDiff_subtype_val.prodMk σ.contMDiff
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff lift Set.univ t).mp (hbase t)
  have he : (fun t : I.Point => H.extend (t.val, σ t)) = H ∘ lift := by
    funext t
    simp [extend, lift, (hσ t).choose]
  have hreg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : I.Point => H.extend (t.val, σ t)) := by
    rw [he]
    exact (H.contMDiff.of_le (by simp)).comp hlift
  have hc := (TimeInterval.scalarDeriv_zero_iff_constant _ hreg).mp
    (fun t => (H.energy_balance σ hσ t).trans (ht _))
  let t₀ : I.Point := Classical.choice inferInstance
  exact ⟨H.extend (t₀.val, σ t₀), fun t => hc t t₀⟩
end Hamiltonian

/-- Form preservation uses the actual manifold derivative. -/
structure CanonicalTransformation (Q : ConfigurationManifold) where
  source : TopologicalSpace.Opens Q.PhaseSpace
  target : TopologicalSpace.Opens Q.PhaseSpace
  source_nonempty : (source : Set Q.PhaseSpace).Nonempty
  target_nonempty : (target : Set Q.PhaseSpace).Nonempty
  diffeo : Diffeomorph Q.cotangentModel Q.cotangentModel source target ∞
  symplectic : ∀ ζ : source, ∀ v w : TangentSpace Q.cotangentModel ζ,
    Canonical.form Q (diffeo ζ).val
      (mfderiv Q.cotangentModel Q.cotangentModel diffeo ζ v)
      (mfderiv Q.cotangentModel Q.cotangentModel diffeo ζ w) = Canonical.form Q ζ.val v w

namespace CanonicalTransformation
variable {Q : ConfigurationManifold} (C : CanonicalTransformation Q)

def extend (ζ : Q.PhaseSpace) : Q.PhaseSpace := by
  classical
  exact if hz : ζ ∈ C.source then (C.diffeo ⟨ζ, hz⟩).val else ζ

def inverseExtend (ζ : Q.PhaseSpace) : Q.PhaseSpace := by
  classical
  exact if hz : ζ ∈ C.target then (C.diffeo.symm ⟨ζ, hz⟩).val else ζ

def productDomain (J : TimeInterval) : PhaseDomain Q where
  openSet := ⟨(J.openSet : Set ℝ) ×ˢ C.source, J.openSet.isOpen.prod C.source.isOpen⟩
  nonempty := J.nonempty.prod C.source_nonempty

def targetDomain (J : TimeInterval) : PhaseDomain Q where
  openSet := ⟨(J.openSet : Set ℝ) ×ˢ C.target, J.openSet.isOpen.prod C.target.isOpen⟩
  nonempty := J.nonempty.prod C.target_nonempty

@[simp] theorem extend_at (ζ : C.source) : C.extend ζ.val = (C.diffeo ζ).val := by
  simp [extend, ζ.property]

@[simp] theorem inverseExtend_at (ζ : C.target) : C.inverseExtend ζ.val = (C.diffeo.symm ζ).val := by
  simp [inverseExtend, ζ.property]

/-- The total representative is smooth at each point of the transformation's source. -/
theorem extend_contMDiffAt (ζ : C.source) :
    ContMDiffAt Q.cotangentModel Q.cotangentModel ∞ C.extend ζ.val := by
  apply (contMDiffAt_subtype_iff (x := ζ)).mp
  simpa only [C.extend_at, Function.comp_def] using (contMDiff_subtype_val.comp C.diffeo.contMDiff) ζ

/-- The inverse total representative is smooth on the target. -/
theorem inverseExtend_contMDiffAt (ζ : C.target) :
    ContMDiffAt Q.cotangentModel Q.cotangentModel ∞ C.inverseExtend ζ.val := by
  apply (contMDiffAt_subtype_iff (x := ζ)).mp
  simpa only [C.inverseExtend_at, Function.comp_def] using (contMDiff_subtype_val.comp C.diffeo.symm.contMDiff) ζ

/-- The ambient derivative agrees with the derivative on the open submanifolds. -/
theorem extend_mfderiv (ζ : C.source) :
    mfderiv Q.cotangentModel Q.cotangentModel C.extend ζ.val =
      mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ζ := by
  have h₁ := ((C.extend_contMDiffAt ζ).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ
    (hasMFDerivAt_openSubtype_val C.source ζ)
  have h₂ := (hasMFDerivAt_openSubtype_val C.target (C.diffeo ζ)).comp ζ
    (C.diffeo.mdifferentiable (by simp) ζ).hasMFDerivAt
  have he : C.extend ∘ (Subtype.val : C.source → Q.PhaseSpace) =
      Subtype.val ∘ C.diffeo := funext (C.extend_at)
  rw [he] at h₁
  have h := h₁.mfderiv.symm.trans h₂.mfderiv
  convert! h using 1

@[simp] theorem inverseExtend_extend (ζ : C.source) : C.inverseExtend (C.extend ζ.val) = ζ.val := by
  rw [C.extend_at, C.inverseExtend_at, C.diffeo.symm_apply_apply]

@[simp] theorem extend_inverseExtend (ζ : C.target) : C.extend (C.inverseExtend ζ.val) = ζ.val := by
  rw [C.inverseExtend_at, C.extend_at, C.diffeo.apply_symm_apply]

/-- The derivative of the inverse diffeomorphism is a right inverse at every target point. -/
theorem diffeo_deriv_symm (ζ : C.target) (v : TangentSpace Q.cotangentModel ζ) :
    mfderiv Q.cotangentModel Q.cotangentModel C.diffeo (C.diffeo.symm ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo.symm ζ v) = v := by
  have h := (C.diffeo.toOpenPartialHomeomorph_mdifferentiable (by simp)).comp_symm_deriv
    (show ζ ∈ C.diffeo.toHomeomorph.toOpenPartialHomeomorph.target from Set.mem_univ ζ)
  exact congrArg (fun A => A v) h

/-- The inverse of a canonical transformation preserves the same canonical form. -/
def symm : CanonicalTransformation Q where
  source := C.target
  target := C.source
  source_nonempty := C.target_nonempty
  target_nonempty := C.source_nonempty
  diffeo := C.diffeo.symm
  symplectic := by
    intro ζ v w
    have h := C.symplectic (C.diffeo.symm ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo.symm ζ v)
      (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo.symm ζ w)
    rw [C.diffeo_deriv_symm ζ v, C.diffeo_deriv_symm ζ w] at h
    exact h.symm.trans (congrArg (fun η : C.target => Canonical.form Q η.val v w)
      (C.diffeo.apply_symm_apply ζ))

/-- Canonical changes act on extended states without changing time. -/
def mapState (J : TimeInterval) (z : (C.productDomain J).Point) : (C.targetDomain J).Point :=
  ⟨(z.val.1, (C.diffeo ⟨z.val.2, z.property.2⟩).val), z.property.1, (C.diffeo ⟨z.val.2, z.property.2⟩).property⟩

/-- The time-preserving map on admitted extended states is smooth. -/
theorem mapState_contMDiff (J : TimeInterval) :
    ContMDiff Q.extendedPhaseModel Q.extendedPhaseModel ∞ (C.mapState J) := by
  let p : (C.productDomain J).Point → C.source := fun z => ⟨z.val.2, z.property.2⟩
  have hp : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞ p :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val.snd
  have hphase := contMDiff_subtype_val.comp (C.diffeo.contMDiff.comp hp)
  apply (ContMDiff.subtypeVal_comp_iff _ _).mp
  exact contMDiff_subtype_val.fst.prodMk hphase

@[simp] theorem symm_extend : C.symm.extend = C.inverseExtend := rfl

@[simp] theorem symm_inverseExtend : C.symm.inverseExtend = C.extend := rfl

@[simp] theorem symm_symm : C.symm.symm = C := by cases C; rfl

/-- The defining transformed-Hamiltonian equality also gives the forward pullback equality. -/
theorem hamiltonian_mapState (J : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (z : (C.productDomain J).Point) : H' (C.mapState J z) = H z := by
  have hi : C.inverseExtend (C.mapState J z).val.2 = z.val.2 := by
    change C.inverseExtend (C.diffeo ⟨z.val.2, z.property.2⟩).val = z.val.2
    rw [C.inverseExtend_at, C.diffeo.symm_apply_apply]
  rw [heq, hi]
  exact H.extend_at z

/-- The same value identity holds in the reverse direction for the inverse transformation. -/
theorem hamiltonian_inverse_eq (J : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (z : (C.productDomain J).Point) :
    H z = H'.extend (z.val.1, C.symm.inverseExtend z.val.2) := by
  rw [C.symm_inverseExtend, C.extend_at ⟨z.val.2, z.property.2⟩]
  exact (C.hamiltonian_mapState J H H' heq z).symm.trans (H'.extend_at (C.mapState J z)).symm

/-- Differentiating the local pullback identity gives the phase-covector transformation. -/
theorem phaseDifferential_mapState (J : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (z : (C.productDomain J).Point) (v : Canonical.Tangent Q z.val.2) :
    H.phaseDifferential z v = H'.phaseDifferential (C.mapState J z)
      (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ⟨z.val.2, z.property.2⟩ v) := by
  have hlocal : (fun ξ : Q.PhaseSpace => H.extend (z.val.1, ξ)) =ᶠ[𝓝 z.val.2]
      (fun ξ => H'.extend (z.val.1, C.extend ξ)) := by
    filter_upwards [C.source.isOpen.mem_nhds z.property.2] with ξ hξ
    let x : (C.productDomain J).Point := ⟨(z.val.1, ξ), z.property.1, hξ⟩
    exact (H.extend_at x).trans (C.hamiltonian_inverse_eq J H H' heq x)
  have hphase : MDifferentiableAt Q.cotangentModel 𝓘(ℝ, ℝ)
      (fun ξ => H'.extend (z.val.1, ξ)) (C.extend z.val.2) := by
    rw [C.extend_at ⟨z.val.2, z.property.2⟩]
    have hp : ContMDiffAt Q.cotangentModel Q.extendedPhaseModel ∞
        (fun ξ : Q.PhaseSpace => (z.val.1, ξ)) (C.mapState J z).val.2 :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact ((H'.extend_contMDiffAt (C.mapState J z)).comp_of_eq hp rfl).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply z.val.2 hphase
    ((C.extend_contMDiffAt ⟨z.val.2, z.property.2⟩).mdifferentiableAt (by simp)) v
  have hd := congrArg (fun A => A v) (hlocal.mfderiv_eq (I := Q.cotangentModel) (I' := 𝓘(ℝ, ℝ)))
  change H.phaseDifferential z v = _ at hd
  rw [C.extend_mfderiv ⟨z.val.2, z.property.2⟩, C.extend_at ⟨z.val.2, z.property.2⟩] at hc
  exact hd.trans hc

/-- A canonical change carries the original Hamiltonian vector field to the transformed field. -/
theorem field_mapState (J : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (z : (C.productDomain J).Point) :
    mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ⟨z.val.2, z.property.2⟩ (H.field z) =
      H'.field (C.mapState J z) := by
  let ζ : C.source := ⟨z.val.2, z.property.2⟩
  apply (Canonical.nondegenerate Q (C.mapState J z).val.2).1
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, hw⟩ := (C.diffeo.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_bijective
    (show ζ ∈ C.diffeo.toHomeomorph.toOpenPartialHomeomorph.source from Set.mem_univ ζ) |>.2 v
  change mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ζ w = v at hw
  rw [← hw]
  have hs := C.symplectic ζ (H.field z) w
  change Canonical.form Q (C.mapState J z).val.2
    (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ζ (H.field z))
    (mfderiv Q.cotangentModel Q.cotangentModel C.diffeo ζ w) = _ at hs
  rw [hs]
  simp only [Hamiltonian.field, Canonical.form_sharp]
  change Canonical.form Q z.val.2 (Canonical.sharp Q z.val.2 (H.phaseDifferential z)) w = _
  rw [Canonical.form_sharp]
  exact C.phaseDifferential_mapState J H H' heq z w

/-- A phase history contained in the source has a transformed C¹ history. -/
def mapHistory {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hs : ∀ t, σ t ∈ C.source) : Hamiltonian.History Q I :=
  ⟨C.extend ∘ σ, fun t =>
    ((C.extend_contMDiffAt ⟨σ t, hs t⟩).of_le (WithTop.coe_le_coe.mpr le_top)).comp t (σ.contMDiff t)⟩

/-- The transformed history solves the transformed Hamiltonian equation on its original interval. -/
theorem mapHistory_isMotion (J I : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (σ : Hamiltonian.History Q I) (hσ : H.IsMotion σ) :
    H'.IsMotion (C.mapHistory σ (fun t => (hσ t).choose.2)) := by
  intro t
  let z : (C.productDomain J).Point := ⟨(t.val, σ t), (hσ t).choose⟩
  let ζ : C.source := ⟨σ t, (hσ t).choose.2⟩
  have hp : C.mapHistory σ (fun u => (hσ u).choose.2) t = (C.diffeo ζ).val := C.extend_at ζ
  have ht : (t.val, C.mapHistory σ (fun u => (hσ u).choose.2) t) ∈ (C.targetDomain J).openSet := by
    change t.val ∈ J.openSet ∧ C.mapHistory σ (fun u => (hσ u).choose.2) t ∈ C.target
    exact ⟨(hσ t).choose.1, hp ▸ (C.diffeo ζ).property⟩
  refine ⟨ht, ?_⟩
  have hc := mfderiv_comp_apply t ((C.extend_contMDiffAt ζ).mdifferentiableAt (by simp))
    (σ.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel (C.extend ∘ σ) t (1 : ℝ) =
    mfderiv Q.cotangentModel Q.cotangentModel C.extend ζ.val
      (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) at hc
  rw [C.extend_mfderiv ζ, (hσ t).choose_spec] at hc
  have hf := C.field_mapState J H H' heq z
  have he : (⟨(t.val, C.mapHistory σ (fun u => (hσ u).choose.2) t), ht⟩ : (C.targetDomain J).Point) =
      C.mapState J z := Subtype.ext (Prod.ext rfl hp)
  rw [he]
  exact hc.trans hf

/-- Canonical changes map actual admitted motions to actual admitted motions. -/
def mapMotion (J I : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2))
    (σ : {σ : Hamiltonian.History Q I // H.IsMotion σ}) :
    {σ : Hamiltonian.History Q I // H'.IsMotion σ} :=
  ⟨C.mapHistory σ.val (fun t => (σ.property t).choose.2), C.mapHistory_isMotion J I H H' heq σ.val σ.property⟩

/-- Any smooth Hamiltonian with the required transformed values
has precisely the transformed motions, with the prescribed pointwise bijection. -/
theorem covariance (J I : TimeInterval)
    (H : Hamiltonian (C.productDomain J)) (H' : Hamiltonian (C.targetDomain J))
    (heq : ∀ z : (C.targetDomain J).Point, H' z = H.extend (z.val.1, C.inverseExtend z.val.2)) :
    ∃ e : {σ : Hamiltonian.History Q I // H.IsMotion σ} ≃
        {σ : Hamiltonian.History Q I // H'.IsMotion σ},
      (∀ σ t, (e σ).val t = C.extend (σ.val t)) ∧
      (∀ σ t, (e.symm σ).val t = C.inverseExtend (σ.val t)) := by
  let e : {σ : Hamiltonian.History Q I // H.IsMotion σ} ≃
      {σ : Hamiltonian.History Q I // H'.IsMotion σ} :=
    { toFun := C.mapMotion J I H H' heq
      invFun := C.symm.mapMotion J I H' H (C.hamiltonian_inverse_eq J H H' heq)
      left_inv := by
        intro σ
        apply Subtype.ext
        apply ContMDiffMap.ext
        intro t
        exact C.inverseExtend_extend ⟨σ.val t, (σ.property t).choose.2⟩
      right_inv := by
        intro σ
        apply Subtype.ext
        apply ContMDiffMap.ext
        intro t
        exact C.extend_inverseExtend ⟨σ.val t, (σ.property t).choose.2⟩ }
  exact ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩

end CanonicalTransformation

namespace Canonical
/-- Evaluation of ω^n/n! by the normalized alternating-product formula.
The empty-product convention gives the constant 0-form 1 when n=0. -/
def volumeValue {E : Type*} (n : ℕ) (formValue : E → E → ℝ) (v : Fin (2 * n) → E) : ℝ := by
  classical
  exact (1 / ((2 : ℝ)^n * Nat.factorial n)) *
    ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin n, formValue (v (σ ⟨2 * i.val, by omega⟩)) (v (σ ⟨2 * i.val + 1, by omega⟩))

def volume (Q : ConfigurationManifold) (ζ : Q.PhaseSpace)
    (v : Fin (2 * Q.dim) → Tangent Q ζ) : ℝ :=
  volumeValue Q.dim (fun a b => form Q ζ a b) v

@[simp] theorem volumeValue_zero {E : Type*} (formValue : E → E → ℝ) (v : Fin 0 → E) :
    volumeValue 0 formValue v = 1 := by simp [volumeValue]
end Canonical

namespace Hamiltonian
variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)

/-- A smooth family of actual solutions, with initial identity. -/
structure LocalEvolution (J : TimeInterval) (s : J.Point) (O : TopologicalSpace.Opens Q.PhaseSpace) where
  toFun : J.Point × O → Q.PhaseSpace
  regular : ContMDiff (𝓘(ℝ, ℝ).prod Q.cotangentModel) Q.cotangentModel ∞ toFun
  initial : ∀ ζ : O, toFun (s, ζ) = ζ.val
  admitted : ∀ t ζ, (t.val, toFun (t, ζ)) ∈ Ω.openSet
  equation : ∀ t ζ, mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel (fun u : J.Point => toFun (u, ζ)) t (1 : ℝ) =
    H.field ⟨(t.val, toFun (t, ζ)), admitted t ζ⟩

end Hamiltonian
end AOCM
