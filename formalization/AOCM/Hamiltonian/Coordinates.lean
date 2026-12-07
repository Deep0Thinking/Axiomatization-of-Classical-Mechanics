/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Observables

/-!
# Coordinate Poisson algebra, transformed Hamiltonians and canonical counterexamples
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
section ConstantBracket
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bracket determined by a constant linear map from covectors to vectors. -/
def constantBracket (J : (E →L[ℝ] ℝ) →L[ℝ] E) (f g : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (J (fderiv ℝ g x))

/-- Differentiating the constant bracket uses the two Hessians and the product rule. -/
theorem constantBracket_fderiv (J : (E →L[ℝ] ℝ) →L[ℝ] E)
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (w : E) :
    fderiv ℝ (constantBracket J f g) x w =
      fderiv ℝ (fderiv ℝ f) x w (J (fderiv ℝ g x)) +
        fderiv ℝ f x (J (fderiv ℝ (fderiv ℝ g) x w)) := by
  have df := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have dg := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hd := (df.clm_apply (J.hasFDerivAt.comp x dg)).fderiv
  change fderiv ℝ (constantBracket J f g) x = _ at hd
  rw [hd]
  exact add_comm _ _

/-- Symmetric Hessians give Jacobi for every constant skew map from covectors to vectors. -/
theorem constantBracket_jacobi (J : (E →L[ℝ] ℝ) →L[ℝ] E)
    (hJ : ∀ p q : E →L[ℝ] ℝ, p (J q) = -q (J p))
    {f g h : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    constantBracket J f (constantBracket J g h) x +
      constantBracket J g (constantBracket J h f) x +
        constantBracket J h (constantBracket J f g) x = 0 := by
  unfold constantBracket
  rw [hJ (fderiv ℝ f x), hJ (fderiv ℝ g x), hJ (fderiv ℝ h x)]
  change -fderiv ℝ (constantBracket J g h) x (J (fderiv ℝ f x)) +
    -fderiv ℝ (constantBracket J h f) x (J (fderiv ℝ g x)) +
    -fderiv ℝ (constantBracket J f g) x (J (fderiv ℝ h x)) = 0
  rw [constantBracket_fderiv J hg hh, constantBracket_fderiv J hh hf,
    constantBracket_fderiv J hf hg]
  rw [hJ (fderiv ℝ g x), hJ (fderiv ℝ h x), hJ (fderiv ℝ f x)]
  rw [(hf.isSymmSndFDerivAt (by simp)).eq (J (fderiv ℝ h x)) (J (fderiv ℝ g x)),
    (hg.isSymmSndFDerivAt (by simp)).eq (J (fderiv ℝ f x)) (J (fderiv ℝ h x)),
    (hh.isSymmSndFDerivAt (by simp)).eq (J (fderiv ℝ g x)) (J (fderiv ℝ f x))]
  ring
end ConstantBracket

namespace ConfigurationManifold
variable (Q : ConfigurationManifold)

/-- Expansion of a model vector in the standard Euclidean basis. -/
theorem model_basis_expansion (u : Q.ModelSpace) :
    (∑ i : Fin Q.dim, u i • EuclideanSpace.single i (1 : ℝ)) = u := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin Q.dim) ℝ).sum_repr u

/-- Expansion of a model covector in the basis dual to the standard Euclidean basis. -/
theorem model_covector_expansion (p : Q.CotangentModelSpace) :
    p = ∑ i : Fin Q.dim, p (EuclideanSpace.single i 1) • innerSL ℝ (EuclideanSpace.single i 1) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := congrArg p (Q.model_basis_expansion u)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simpa only [sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, mul_comm] using h.symm

/-- A phase-space linear functional splits into its position and momentum basis components. -/
theorem phaseLinear_apply (A : Q.PhaseModelSpace →L[ℝ] ℝ)
    (u : Q.ModelSpace) (p : Q.CotangentModelSpace) :
    A (u, p) = ∑ i : Fin Q.dim,
      (u i * A (EuclideanSpace.single i 1, 0) +
        p (EuclideanSpace.single i 1) * A (0, innerSL ℝ (EuclideanSpace.single i 1))) := by
  let Aq := A.comp (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.CotangentModelSpace)
  let Ap := A.comp (ContinuousLinearMap.inr ℝ Q.ModelSpace Q.CotangentModelSpace)
  have hq : Aq u = ∑ i : Fin Q.dim, u i * Aq (EuclideanSpace.single i 1) := by
    nth_rw 1 [← Q.model_basis_expansion u]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hp : Ap p = ∑ i : Fin Q.dim, p (EuclideanSpace.single i 1) * Ap (innerSL ℝ (EuclideanSpace.single i 1)) := by
    have h := congrArg Ap (Q.model_covector_expansion p)
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  calc
    A (u, p) = Aq u + Ap p := by
      change A (u, p) = A (u, 0) + A (0, p)
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    _ = _ := by rw [hq, hp, ← Finset.sum_add_distrib]; rfl
/-- The constant canonical map from model covectors to model phase vectors. -/
def phasePoissonMap : (Q.PhaseModelSpace →L[ℝ] ℝ) →L[ℝ] Q.PhaseModelSpace :=
  ∑ i : Fin Q.dim,
    ((ContinuousLinearMap.apply ℝ ℝ
      (0, innerSL ℝ (EuclideanSpace.single i 1))).smulRight (EuclideanSpace.single i 1, 0) -
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i 1, 0)).smulRight (0, innerSL ℝ (EuclideanSpace.single i 1)))

/-- Pairing with the constant canonical map gives the standard coordinate bracket. -/
theorem phasePoissonMap_pairing (p r : Q.PhaseModelSpace →L[ℝ] ℝ) :
    p (Q.phasePoissonMap r) = ∑ i : Fin Q.dim,
      (p (EuclideanSpace.single i 1, 0) * r (0, innerSL ℝ (EuclideanSpace.single i 1)) -
        p (0, innerSL ℝ (EuclideanSpace.single i 1)) * r (EuclideanSpace.single i 1, 0)) := by
  simp only [phasePoissonMap, sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change p (r (0, innerSL ℝ (EuclideanSpace.single i 1)) • (EuclideanSpace.single i 1, 0) -
    r (EuclideanSpace.single i 1, 0) • (0, innerSL ℝ (EuclideanSpace.single i 1))) = _
  simp only [map_sub, map_smul, smul_eq_mul, mul_comm]

/-- The canonical map is skew under the vector–covector pairing. -/
theorem phasePoissonMap_skew (p r : Q.PhaseModelSpace →L[ℝ] ℝ) :
    p (Q.phasePoissonMap r) = -r (Q.phasePoissonMap p) := by
  rw [Q.phasePoissonMap_pairing, Q.phasePoissonMap_pairing, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end ConfigurationManifold

namespace Canonical
variable {Q : ConfigurationManifold} (O : TopologicalSpace.Opens Q.PhaseSpace)

def observableInChart (f : Observable O) (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace) : ℝ := by
  classical
  exact if h : φ.cotangentChart.symm y ∈ O then f ⟨φ.cotangentChart.symm y, h⟩ else 0

/-- The actual observable chart derivative is the differential evaluated on inverse-chart tangent vectors. -/
theorem observableInChart_fderiv (f : Observable O) (φ : ConfigurationChart Q)
    (ζ : O) (hζ : ζ.val.proj ∈ φ.chart.source) (w : Q.PhaseModelSpace) :
    fderiv ℝ (observableInChart O f φ) (φ.cotangentChart ζ.val) w =
      mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ
        (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
          φ.cotangentChart.symm (φ.cotangentChart ζ.val) w) := by
  classical
  let F : Q.PhaseSpace → ℝ := fun x => if hx : x ∈ O then f ⟨x, hx⟩ else 0
  have hF (x : O) : F x.val = f x := by simp [F, x.property]
  have hreg : ContMDiffAt Q.cotangentModel 𝓘(ℝ, ℝ) ∞ F ζ.val := by
    apply contMDiffAt_subtype_iff.mp
    simpa only [hF] using f.contMDiff ζ
  have hd : mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) F ζ.val =
      mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ := by
    have hc := (hreg.mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ
      (hasMFDerivAt_openSubtype_val O ζ)
    have he : F ∘ (Subtype.val : O → Q.PhaseSpace) = f := funext hF
    rw [he] at hc
    have hc' : HasMFDerivAt Q.cotangentModel 𝓘(ℝ, ℝ) f ζ
        (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) F ζ.val) := by
      convert! hc using 1
    exact hc'.mfderiv.symm
  have hs : ζ.val ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have hr : MDifferentiableAt Q.cotangentModel 𝓘(ℝ, ℝ) F
      (φ.cotangentChart.symm (φ.cotangentChart ζ.val)) := by
    rw [φ.cotangentChart.left_inv hs]
    exact hreg.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (φ.cotangentChart ζ.val) hr
    (φ.cotangentChart_mdifferentiable.mdifferentiableAt_symm (φ.cotangentChart.map_source hs)) w
  rw [φ.cotangentChart.left_inv hs, hd] at hc
  simp only [mfderiv_eq_fderiv] at hc
  convert! hc using 1

/-- The bracket is the chart differential evaluated on the chart components of its Hamiltonian field. -/
theorem bracket_inChart (f h : Observable O) (φ : ConfigurationChart Q)
    (ζ : O) (hζ : ζ.val.proj ∈ φ.chart.source) :
    bracket O f h ζ = fderiv ℝ (observableInChart O f φ) (φ.cotangentChart ζ.val)
      (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ.val (field Q O h ζ)) := by
  have hs : ζ.val ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  rw [observableInChart_fderiv O f φ ζ hζ]
  have hi := congrArg (fun A => A (field Q O h ζ))
    (φ.cotangentChart_mdifferentiable.symm_comp_deriv hs)
  simp only [ContinuousLinearMap.comp_apply] at hi
  exact congrArg (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) f ζ) hi.symm

/-- Hamiltonian fields have the standard position and momentum components in every induced chart. -/
theorem field_coordinates (h : Observable O) (φ : ConfigurationChart Q)
    (ζ : O) (hζ : ζ.val.proj ∈ φ.chart.source) :
    (∀ r : Q.CotangentModelSpace,
      r (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ.val (field Q O h ζ)).1 =
        fderiv ℝ (observableInChart O h φ) (φ.cotangentChart ζ.val) (0, r)) ∧
    (∀ u : Q.ModelSpace,
      (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ.val (field Q O h ζ)).2 u =
        -fderiv ℝ (observableInChart O h φ) (φ.cotangentChart ζ.val) (u, 0)) := by
  simp only [observableInChart_fderiv O h φ ζ hζ]
  exact (eq_sharp_iff_coordinates Q φ ζ.val hζ
    (mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ) (field Q O h ζ)).mp rfl
/-- The coordinate Poisson-bracket formula uses actual partial derivatives. -/
theorem bracket_coordinates (f h : Observable O) (φ : ConfigurationChart Q)
    (ζ : O) (hζ : ζ.val.proj ∈ φ.chart.source) :
    bracket O f h ζ =
      ∑ i : Fin Q.dim, (
        fderiv ℝ (observableInChart O f φ) (φ.cotangentCoordinates ζ.val)
            (EuclideanSpace.single i 1, 0) *
          fderiv ℝ (observableInChart O h φ) (φ.cotangentCoordinates ζ.val)
            (0, innerSL ℝ (EuclideanSpace.single i 1)) -
        fderiv ℝ (observableInChart O f φ) (φ.cotangentCoordinates ζ.val)
            (0, innerSL ℝ (EuclideanSpace.single i 1)) *
          fderiv ℝ (observableInChart O h φ) (φ.cotangentCoordinates ζ.val)
            (EuclideanSpace.single i 1, 0)) := by
  rw [← φ.cotangentChart_spec.1 ζ.val, bracket_inChart O f h φ ζ hζ]
  let a := fderiv ℝ (observableInChart O f φ) (φ.cotangentChart ζ.val)
  let b := fderiv ℝ (observableInChart O h φ) (φ.cotangentChart ζ.val)
  let v := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ.val (field Q O h ζ)
  change a v = ∑ i : Fin Q.dim,
    (a (EuclideanSpace.single i 1, 0) * b (0, innerSL ℝ (EuclideanSpace.single i 1)) -
      a (0, innerSL ℝ (EuclideanSpace.single i 1)) * b (EuclideanSpace.single i 1, 0))
  have hc := field_coordinates O h φ ζ hζ
  have hq (i : Fin Q.dim) : v.1 i = b (0, innerSL ℝ (EuclideanSpace.single i 1)) := by
    have hi := hc.1 (innerSL ℝ (EuclideanSpace.single i 1))
    simpa only [innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul] using hi
  have hp (i : Fin Q.dim) : v.2 (EuclideanSpace.single i 1) = -b (EuclideanSpace.single i 1, 0) :=
    hc.2 (EuclideanSpace.single i 1)
  have hd := Q.phaseLinear_apply a v.1 v.2
  change a v = _ at hd
  rw [hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [hq i, hp i]
  ring
/-- Observable chart expressions are smooth wherever the chart and observable are defined. -/
theorem observableInChart_contDiffAt (f : Observable O) (φ : ConfigurationChart Q)
    {y : Q.PhaseModelSpace} (hy : y ∈ φ.cotangentChart.target)
    (hO : φ.cotangentChart.symm y ∈ O) :
    ContDiffAt ℝ ∞ (observableInChart O f φ) y := by
  classical
  let F : Q.PhaseSpace → ℝ := fun x => if hx : x ∈ O then f ⟨x, hx⟩ else 0
  have hF (x : O) : F x.val = f x := by simp [F, x.property]
  have hreg : ContMDiffAt Q.cotangentModel 𝓘(ℝ, ℝ) ∞ F (φ.cotangentChart.symm y) := by
    apply (contMDiffAt_subtype_iff (x := (⟨φ.cotangentChart.symm y, hO⟩ : O))).mp
    simpa only [hF] using f.contMDiff ⟨φ.cotangentChart.symm y, hO⟩
  have hc := hreg.comp y (φ.cotangentChart_symm_contMDiffAt hy)
  exact hc.contDiffAt

/-- The actual bracket equals the constant canonical bracket in each cotangent chart. -/
theorem bracket_constantInChart (f g : Observable O) (φ : ConfigurationChart Q)
    (ζ : O) (hζ : ζ.val.proj ∈ φ.chart.source) :
    bracket O f g ζ = constantBracket Q.phasePoissonMap
      (observableInChart O f φ) (observableInChart O g φ) (φ.cotangentChart ζ.val) := by
  rw [constantBracket, Q.phasePoissonMap_pairing, φ.cotangentChart_spec.1 ζ.val]
  exact bracket_coordinates O f g φ ζ hζ

/-- The chart representation of a bracket agrees locally, so its derivatives also agree. -/
theorem observableInChart_bracket_eventuallyEq (f g : Observable O) (φ : ConfigurationChart Q)
    {y : Q.PhaseModelSpace} (hy : y ∈ φ.cotangentChart.target)
    (hO : φ.cotangentChart.symm y ∈ O) :
    observableInChart O (bracket O f g) φ =ᶠ[𝓝 y]
      constantBracket Q.phasePoissonMap (observableInChart O f φ) (observableInChart O g φ) := by
  classical
  have hn := (φ.cotangentChart.continuousAt_symm hy).preimage_mem_nhds (O.isOpen.mem_nhds hO)
  filter_upwards [φ.cotangentChart.open_target.mem_nhds hy, hn] with z hz hO'
  let ζ : O := ⟨φ.cotangentChart.symm z, hO'⟩
  have hs : ζ.val.proj ∈ φ.chart.source := by
    have ht := φ.cotangentChart.map_target hz
    rwa [φ.cotangentChart_spec.2.1] at ht
  have hb := bracket_constantInChart O f g φ ζ hs
  have hi : φ.cotangentChart ζ.val = z := φ.cotangentChart.right_inv hz
  rw [hi] at hb
  change (if h : φ.cotangentChart.symm z ∈ O then (bracket O f g) ⟨φ.cotangentChart.symm z, h⟩ else 0) = _
  rw [dite_eq_left (show φ.cotangentChart.symm z ∈ O from hO')]
  exact hb

/-- Jacobi is an identity for the constructed bracket, not a structure field. -/
theorem bracket_jacobi (f g h : Observable O) :
    bracket O f (bracket O g h) + bracket O g (bracket O h f) +
      bracket O h (bracket O f g) = 0 := by
  apply ContMDiffMap.ext
  intro ζ
  let φ := ConfigurationChart.centeredAt ζ.val.proj
  have hζ : ζ.val.proj ∈ φ.chart.source := mem_chart_source Q.ModelSpace ζ.val.proj
  have hs : ζ.val ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have hy := φ.cotangentChart.map_source hs
  have hO : φ.cotangentChart.symm (φ.cotangentChart ζ.val) ∈ O := by
    rw [φ.cotangentChart.left_inv hs]
    exact ζ.property
  change bracket O f (bracket O g h) ζ + bracket O g (bracket O h f) ζ +
    bracket O h (bracket O f g) ζ = 0
  rw [bracket_constantInChart O f (bracket O g h) φ ζ hζ,
    bracket_constantInChart O g (bracket O h f) φ ζ hζ,
    bracket_constantInChart O h (bracket O f g) φ ζ hζ]
  simp only [constantBracket]
  rw [(observableInChart_bracket_eventuallyEq O g h φ hy hO).fderiv_eq,
    (observableInChart_bracket_eventuallyEq O h f φ hy hO).fderiv_eq,
    (observableInChart_bracket_eventuallyEq O f g φ hy hO).fderiv_eq]
  exact constantBracket_jacobi Q.phasePoissonMap Q.phasePoissonMap_skew
    ((observableInChart_contDiffAt O f φ hy hO).of_le (WithTop.coe_le_coe.mpr le_top))
    ((observableInChart_contDiffAt O g φ hy hO).of_le (WithTop.coe_le_coe.mpr le_top))
    ((observableInChart_contDiffAt O h φ hy hO).of_le (WithTop.coe_le_coe.mpr le_top))
end Canonical

namespace CanonicalTransformation
variable {Q : ConfigurationManifold} (C : CanonicalTransformation Q)

def transformedValue (J : TimeInterval) (H : Hamiltonian (C.productDomain J))
    (z : (C.targetDomain J).Point) : ℝ := H.extend (z.val.1, C.inverseExtend z.val.2)

theorem transformed_regular (J : TimeInterval) (H : Hamiltonian (C.productDomain J)) :
    ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞ (C.transformedValue J H) := by
  have he : C.transformedValue J H = H ∘ C.symm.mapState J := by
    funext z
    change H.extend (z.val.1, C.inverseExtend z.val.2) = H (C.symm.mapState J z)
    rw [C.inverseExtend_at ⟨z.val.2, z.property.2⟩]
    exact H.extend_at (C.symm.mapState J z)
  rw [he]
  exact H.contMDiff.comp (C.symm.mapState_contMDiff J)
/-- The transformed Hamiltonian exists with its prescribed value, rather than being assumed. -/
def transformed (J : TimeInterval) (H : Hamiltonian (C.productDomain J)) :
    Hamiltonian (C.targetDomain J) := ⟨C.transformedValue J H, C.transformed_regular J H⟩

theorem transformed_covariance (J I : TimeInterval) (H : Hamiltonian (C.productDomain J)) :
    ∃ e : {σ : Hamiltonian.History Q I // H.IsMotion σ} ≃
        {σ : Hamiltonian.History Q I // (C.transformed J H).IsMotion σ},
      (∀ σ t, (e σ).val t = C.extend (σ.val t)) ∧
      (∀ σ t, (e.symm σ).val t = C.inverseExtend (σ.val t)) :=
  C.covariance J I H (C.transformed J H) (fun _ => rfl)
end CanonicalTransformation

end AOCM
