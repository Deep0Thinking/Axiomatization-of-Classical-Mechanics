/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.DifferentialForms
public import AOCM.Hamiltonian.Cotangent

/-!
# Canonical one-form, two-form and symplectic duality

`Canonical.liouville` and `Canonical.form` are intrinsic forms on the
cotangent bundle. The proofs establish chart independence, closedness,
nondegeneracy and smoothness, then construct the smooth inverse `Canonical.sharp`.
No Hamiltonian function or equation of motion is required.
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

abbrev Tangent (ζ : Q.PhaseSpace) := TangentSpace Q.cotangentModel ζ
/-- A chart-model norm is used only to implement bounded linear operations;
it is not a mass metric or part of the physical data. -/
instance tangentNormedAddCommGroup (ζ : Q.PhaseSpace) : NormedAddCommGroup (Tangent Q ζ) :=
  inferInstanceAs (NormedAddCommGroup Q.PhaseModelSpace)

instance tangentNormedSpace (ζ : Q.PhaseSpace) : NormedSpace ℝ (Tangent Q ζ) :=
  inferInstanceAs (NormedSpace ℝ Q.PhaseModelSpace)

instance tangentFiniteDimensional (ζ : Q.PhaseSpace) : FiniteDimensional ℝ (Tangent Q ζ) :=
  VectorBundle.finiteDimensional ℝ Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ

abbrev Covector (ζ : Q.PhaseSpace) := Tangent Q ζ →L[ℝ] ℝ
abbrev Bilinear (ζ : Q.PhaseSpace) := Tangent Q ζ →L[ℝ] Covector Q ζ

/-- The Liouville covector pairs momentum with the actual cotangent-projection derivative. -/
def liouville (ζ : Q.PhaseSpace) : Covector Q ζ :=
  ζ.snd.comp (mfderiv Q.cotangentModel Q.model Q.phaseProjection ζ)

/-- Components of the one-form in an induced cotangent chart. -/
def liouvilleInChart (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace) :
    Q.PhaseModelSpace →L[ℝ] ℝ :=
  (liouville Q (φ.cotangentChart.symm y)).comp
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y)

/-- Liouville components in overlapping charts obey the one-form pullback rule. -/
theorem liouvilleInChart_pullback (φ ψ : ConfigurationChart Q) (x : Q.PhaseModelSpace)
    (hx : x ∈ φ.cotangentChart.target)
    (hψ : φ.cotangentChart.symm x ∈ ψ.cotangentChart.source) :
    liouvilleInChart Q φ x =
      (liouvilleInChart Q ψ (ψ.cotangentChart (φ.cotangentChart.symm x))).comp
        (fderiv ℝ (ψ.cotangentChart ∘ φ.cotangentChart.symm) x) := by
  have hchain := mfderiv_comp x
    (ψ.cotangentChart_mdifferentiable.mdifferentiableAt hψ)
    (φ.cotangentChart_mdifferentiable.mdifferentiableAt_symm hx)
  have hnorm : mfderiv 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.PhaseModelSpace)
      (ψ.cotangentChart ∘ φ.cotangentChart.symm) x =
      fderiv ℝ (ψ.cotangentChart ∘ φ.cotangentChart.symm) x := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hnorm] at hchain
  unfold liouvilleInChart
  rw [hchain, ψ.cotangentChart.left_inv hψ]
  apply ContinuousLinearMap.ext
  intro u
  have hi := congrArg (fun A => A
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm x u))
      (ψ.cotangentChart_mdifferentiable.symm_comp_deriv hψ)
  exact congrArg (liouville Q (φ.cotangentChart.symm x)) hi.symm

/-- The Liouville one-form in induced coordinates is exactly the coordinate covector on the position component. -/
theorem liouvilleInChart_apply (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace)
    (hy : y ∈ φ.cotangentChart.target) (u : Q.PhaseModelSpace) :
    liouvilleInChart Q φ y u = y.2 u.1 := by
  have htarget : y ∈ φ.chart.target ×ˢ Set.univ := φ.cotangentChart_spec.2.2.1 ▸ hy
  have he := (φ.cotangentChart_spec.2.2.2.2 y hy).contMDiffAt
    (φ.cotangentChart.open_target.mem_nhds hy)
  have hp : ContMDiff Q.cotangentModel Q.model ∞ Q.phaseProjection :=
    Bundle.contMDiff_proj Q.Covector
  have hi := (φ.smooth_symm y.1 htarget.1).contMDiffAt
    (φ.chart.open_target.mem_nhds htarget.1)
  have hproj : (Q.phaseProjection ∘ φ.cotangentChart.symm) =ᶠ[𝓝 y]
      (φ.chart.symm ∘ (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace)) := by
    filter_upwards [φ.cotangentChart.open_target.mem_nhds hy] with z hz
    rw [Function.comp_apply, φ.cotangentChart_symm_apply z hz]
    rfl
  have hd : (mfderiv Q.cotangentModel Q.model Q.phaseProjection (φ.cotangentChart.symm y)).comp
      (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y) =
        (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm y.1).comp
          (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace) := by
    rw [← mfderiv_comp y ((hp _).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
      hproj.mfderiv_eq]
    have hf : MDifferentiableAt 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.ModelSpace)
        (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace) y :=
      (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace).mdifferentiableAt
    have hchain := mfderiv_comp y (hi.mdifferentiableAt (by simp)) hf
    simp only [mfderiv_eq_fderiv, fderiv_fst] at hchain
    convert! hchain using 1
  change (φ.cotangentChart.symm y).snd
    (((mfderiv Q.cotangentModel Q.model Q.phaseProjection (φ.cotangentChart.symm y)).comp
      (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y)) u) = _
  rw [hd, φ.cotangentChart_symm_apply y hy]
  change y.2 (((mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart (φ.chart.symm y.1)).comp
    (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm y.1)) u.1) = y.2 u.1
  have hφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  rw [hφ.comp_symm_deriv htarget.1]
  rfl

/-- The full covector-valued Liouville component function is smooth locally on a chart target. -/
theorem liouvilleInChart_contDiffAt (φ : ConfigurationChart Q) (x : Q.PhaseModelSpace)
    (hx : x ∈ φ.cotangentChart.target) : ContDiffAt ℝ ∞ (liouvilleInChart Q φ) x := by
  have h : ContDiff ℝ ∞ (fun y : Q.PhaseModelSpace =>
      y.2.comp (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace)) :=
    contDiff_snd.clm_comp contDiff_const
  apply h.contDiffAt.congr_of_eventuallyEq
  filter_upwards [φ.cotangentChart.open_target.mem_nhds hx] with y hy
  apply ContinuousLinearMap.ext
  intro u
  exact liouvilleInChart_apply Q φ y hy u

/-- Pull back a continuous bilinear form through a continuous linear map. -/
def pullBilinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] F →L[ℝ] ℝ) (B : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip B).comp (A.comp B)

def negativeAlternation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] F →L[ℝ] ℝ) (B : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ := -pullBilinear (A - A.flip) B

theorem negativeAlternation_alternating {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : F →L[ℝ] F →L[ℝ] ℝ) (B : E →L[ℝ] F)
    (v w : E) : negativeAlternation A B v w = -negativeAlternation A B w v := by
  change -(A (B v) (B w) - A (B w) (B v)) = -(-(A (B w) (B v) - A (B v) (B w)))
  ring

/-- Minus dθ, computed in the specified chart and returned to the original tangent fiber. -/
def formInChart (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace) : Bilinear Q ζ :=
  let A := fderiv ℝ (liouvilleInChart Q φ) (φ.cotangentChart ζ);
  let B := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ;
  negativeAlternation A B

/-- Differentiating the actual Liouville form gives the canonical alternating pairing in the chosen chart. -/
theorem formInChart_apply (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hζ : ζ.proj ∈ φ.chart.source) (v w : Tangent Q ζ) :
    let a := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v
    let b := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ w
    formInChart Q φ ζ v w = b.2 a.1 - a.2 b.1 := by
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have ht := φ.cotangentChart.map_source hs
  let π : Q.PhaseModelSpace →L[ℝ] Q.ModelSpace := ContinuousLinearMap.fst ℝ _ _
  let p : Q.PhaseModelSpace →L[ℝ] Q.CotangentModelSpace := ContinuousLinearMap.snd ℝ _ _
  let A : Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun z => (p z).comp π
          map_add' := by intros; simp only [map_add, ContinuousLinearMap.add_comp]
          map_smul' := by
            intros; simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp] }
      cont := p.continuous.clm_comp_const π }
  have heq : liouvilleInChart Q φ =ᶠ[𝓝 (φ.cotangentChart ζ)] A := by
    filter_upwards [φ.cotangentChart.open_target.mem_nhds ht] with y hy
    apply ContinuousLinearMap.ext
    intro u
    exact liouvilleInChart_apply Q φ y hy u
  have hA : HasFDerivAt A A (φ.cotangentChart ζ) := by
    exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (E := Q.PhaseModelSpace) (F := Q.PhaseModelSpace →L[ℝ] ℝ) A
  have hd := (heq.fderiv_eq (𝕜 := ℝ)).trans hA.fderiv
  dsimp only
  unfold formInChart
  rw [hd]
  let a := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v
  let b := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ w
  change -(a.2 b.1 - b.2 a.1) = b.2 a.1 - a.2 b.1
  ring

/-- The alternating derivative of the Liouville form agrees on every overlap of induced charts. -/
theorem formInChart_eq (φ ψ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hφ : ζ.proj ∈ φ.chart.source) (hψ : ζ.proj ∈ ψ.chart.source) :
    formInChart Q φ ζ = formInChart Q ψ ζ := by
  have hφs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hφ
  have hψs : ζ ∈ ψ.cotangentChart.source := by
    rw [ψ.cotangentChart_spec.2.1]
    exact hψ
  let x := φ.cotangentChart ζ
  let f : Q.PhaseModelSpace → Q.PhaseModelSpace := ψ.cotangentChart ∘ φ.cotangentChart.symm
  have hx : x ∈ φ.cotangentChart.target := φ.cotangentChart.map_source hφs
  have hleft : φ.cotangentChart.symm x = ζ := φ.cotangentChart.left_inv hφs
  have hψx : φ.cotangentChart.symm x ∈ ψ.cotangentChart.source := by
    rw [hleft]
    exact hψs
  have hfx : f x = ψ.cotangentChart ζ := congrArg ψ.cotangentChart hleft
  have hf : ContDiffAt ℝ ∞ f x :=
    ((ψ.cotangentChart_contMDiffAt hψs).comp_of_eq
      (φ.cotangentChart_symm_contMDiffAt hx) hleft).contDiffAt
  have hθ : DifferentiableAt ℝ (liouvilleInChart Q ψ) (f x) := by
    rw [hfx]
    exact (liouvilleInChart_contDiffAt Q ψ _ (ψ.cotangentChart.map_source hψs)).differentiableAt
      (by simp)
  have hβ : liouvilleInChart Q φ =ᶠ[𝓝 x]
      (fun y => (liouvilleInChart Q ψ (f y)).comp (fderiv ℝ f y)) := by
    filter_upwards [φ.cotangentChart.open_target.mem_nhds hx,
      (φ.cotangentChart_symm_contMDiffAt hx).continuousAt
        (ψ.cotangentChart.open_source.mem_nhds hψx)] with y hy hyψ
    exact liouvilleInChart_pullback Q φ ψ y hy hyψ
  have hD : (fderiv ℝ f x).comp
      (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ) =
        mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ψ.cotangentChart ζ := by
    have hchain := mfderiv_comp x
      (ψ.cotangentChart_mdifferentiable.mdifferentiableAt hψx)
      (φ.cotangentChart_mdifferentiable.mdifferentiableAt_symm hx)
    have hnorm : mfderiv 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.PhaseModelSpace)
        (ψ.cotangentChart ∘ φ.cotangentChart.symm) x =
        fderiv ℝ (ψ.cotangentChart ∘ φ.cotangentChart.symm) x := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hnorm] at hchain
    change (fderiv ℝ (ψ.cotangentChart ∘ φ.cotangentChart.symm) x).comp _ = _
    rw [hchain, hleft, ContinuousLinearMap.comp_assoc,
      φ.cotangentChart_mdifferentiable.symm_comp_deriv hφs, ContinuousLinearMap.comp_id]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have ha := alternatingDerivative_pullback (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hθ
    (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v)
    (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ w)
  rw [← hβ.fderiv_eq (𝕜 := ℝ), hfx] at ha
  have hv := congrArg (fun A => A v) hD
  have hw := congrArg (fun A => A w) hD
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  have hh := congrArg₂ (fun a b : Q.PhaseModelSpace =>
    fderiv ℝ (liouvilleInChart Q ψ) (ψ.cotangentChart ζ) a b -
      fderiv ℝ (liouvilleInChart Q ψ) (ψ.cotangentChart ζ) b a) hv hw
  exact congrArg Neg.neg (ha.trans hh)

/-- The canonical two-form is minus the exterior derivative of the Liouville form. The next theorem verifies independence of the centered chart. -/
def form (ζ : Q.PhaseSpace) : Bilinear Q ζ :=
  formInChart Q (ConfigurationChart.centeredAt ζ.proj) ζ

theorem form_chart_independent (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hζ : ζ.proj ∈ φ.chart.source) : form Q ζ = formInChart Q φ ζ := by
  exact formInChart_eq Q (ConfigurationChart.centeredAt ζ.proj) φ ζ (mem_chart_source _ _) hζ

/-- The canonical Liouville and symplectic coordinate identities. -/
theorem coordinate_form (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hζ : ζ.proj ∈ φ.chart.source) (v w : Tangent Q ζ) :
    let e := φ.cotangentChart
    let a := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) e ζ v
    let b := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) e ζ w
    liouville Q ζ v = (e ζ).2 a.1 ∧ form Q ζ v w = b.2 a.1 - a.2 b.1 := by
  dsimp only
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have hθ := liouvilleInChart_apply Q φ (φ.cotangentChart ζ)
    (φ.cotangentChart.map_source hs)
    (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v)
  simp only [liouvilleInChart, ContinuousLinearMap.comp_apply] at hθ
  rw [φ.cotangentChart.left_inv hs] at hθ
  have hi := congrArg (fun A => A v) (φ.cotangentChart_mdifferentiable.symm_comp_deriv hs)
  simp only [ContinuousLinearMap.comp_apply] at hi
  refine ⟨(congrArg (liouville Q ζ) hi).symm.trans hθ, ?_⟩
  rw [form_chart_independent Q φ ζ hζ]
  exact formInChart_apply Q φ ζ hζ v w

/-- Two-form components used to express dω=0 by the cyclic derivative formula. -/
def components (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace) :
    Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ :=
  let B := mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y
  pullBilinear (form Q (φ.cotangentChart.symm y)) B

/-- In every induced cotangent chart, the canonical two-form has constant coefficients. -/
theorem components_apply (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace)
    (hy : y ∈ φ.cotangentChart.target) (u v : Q.PhaseModelSpace) :
    components Q φ y u v = v.2 u.1 - u.2 v.1 := by
  have hs := φ.cotangentChart.map_target hy
  have hq : (φ.cotangentChart.symm y).proj ∈ φ.chart.source := by
    simpa only [φ.cotangentChart_spec.2.1, Set.mem_ofPred_eq] using hs
  have h := (coordinate_form Q φ (φ.cotangentChart.symm y) hq
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y u)
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y v)).2
  have hi := φ.cotangentChart_mdifferentiable.comp_symm_deriv hy
  have hu := congrArg (fun A => A u) hi
  have hv := congrArg (fun A => A v) hi
  simp only [ContinuousLinearMap.comp_apply] at hu hv
  have hpair := congrArg₂ (fun a b : Q.PhaseModelSpace => b.2 a.1 - a.2 b.1) hu hv
  exact h.trans hpair

def IsClosed : Prop := ∀ (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace),
  y ∈ φ.cotangentChart.target → ∀ a b c : Q.PhaseModelSpace,
    fderiv ℝ (fun x => components Q φ x b c) y a +
      fderiv ℝ (fun x => components Q φ x c a) y b +
      fderiv ℝ (fun x => components Q φ x a b) y c = 0

theorem closed : IsClosed Q := by
  intro φ y hy a b c
  have hd : ∀ u v, fderiv ℝ (fun x => components Q φ x u v) y = 0 := by
    intro u v
    have heq : (fun x => components Q φ x u v) =ᶠ[𝓝 y] (fun _ => v.2 u.1 - u.2 v.1) := by
      filter_upwards [φ.cotangentChart.open_target.mem_nhds hy] with x hx
      exact components_apply Q φ x hx u v
    rw [heq.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℝ) (v.2 u.1 - u.2 v.1) y).fderiv
  rw [hd, hd, hd]
  simp

theorem nondegenerate (ζ : Q.PhaseSpace) : Function.Bijective (form Q ζ) := by
  let φ := ConfigurationChart.centeredAt ζ.proj
  have hq : ζ.proj ∈ φ.chart.source := mem_chart_source _ _
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hq
  have he : φ.cotangentChart.MDifferentiable Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) :=
    ⟨φ.cotangentChart_spec.2.2.2.1.mdifferentiableOn (by simp),
      φ.cotangentChart_spec.2.2.2.2.mdifferentiableOn (by simp)⟩
  let B := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ
  have hb : Function.Bijective B := he.mfderiv_bijective hs
  have hinj : Function.Injective (form Q ζ) := by
    apply (form Q ζ).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hzero : ∀ w, (B w).2 (B v).1 - (B v).2 (B w).1 = 0 := by
      intro w
      rw [← formInChart_apply Q φ ζ hq v w]
      exact congrArg (fun p : Covector Q ζ => p w) hv
    apply hb.1
    rw [map_zero]
    apply Prod.ext
    · apply PiLp.ext
      intro i
      obtain ⟨w, hw⟩ := hb.2 (0, PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i)
      have h := hzero w
      rw [hw] at h
      change (B v).1 i = 0
      simpa only [PiLp.proj_apply, map_zero, sub_zero] using h
    · ext x
      obtain ⟨w, hw⟩ := hb.2 (x, 0)
      have h := hzero w
      rw [hw] at h
      change (B v).2 x = 0
      simpa only [zero_apply, zero_sub, neg_eq_zero] using h
  have hdim : Module.finrank ℝ (Tangent Q ζ) = Module.finrank ℝ (Covector Q ζ) := by
    rw [← (LinearMap.toContinuousLinearMap :
      (Tangent Q ζ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Covector Q ζ).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem alternating (ζ : Q.PhaseSpace) (v w : Tangent Q ζ) :
    form Q ζ v w = -form Q ζ w v := by
  exact negativeAlternation_alternating _ _ v w

/-- Smoothness of the one-form and two-form in every induced cotangent chart. -/
theorem liouville_smooth (φ : ConfigurationChart Q) (u : Q.PhaseModelSpace) :
    ContDiffOn ℝ ∞ (fun y => liouvilleInChart Q φ y u) φ.cotangentChart.target := by
  apply (contDiff_snd.clm_apply (contDiff_const (c := u.1))).contDiffOn.congr
  intro y hy
  exact liouvilleInChart_apply Q φ y hy u

theorem form_smooth (φ : ConfigurationChart Q) (u v : Q.PhaseModelSpace) :
    ContDiffOn ℝ ∞ (fun y => components Q φ y u v) φ.cotangentChart.target := by
  apply (contDiffOn_const (c := v.2 u.1 - u.2 v.1)).congr
  intro y hy
  exact components_apply Q φ y hy u v

-- Cache the existing model norms when elaborating iterated Hom bundles.
local instance : NormedAddCommGroup Q.CotangentModelSpace := inferInstance
local instance : NormedSpace ℝ Q.CotangentModelSpace := inferInstance
local instance : NormedAddCommGroup Q.PhaseModelSpace := inferInstance
local instance : NormedSpace ℝ Q.PhaseModelSpace := inferInstance
local instance : NormedAddCommGroup (Q.PhaseModelSpace →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (Q.PhaseModelSpace →L[ℝ] ℝ) := inferInstance

local instance : TopologicalSpace (Bundle.TotalSpace (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ℝ (Bundle.Trivial Q.PhaseSpace ℝ)
local instance : FiberBundle (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ℝ (Bundle.Trivial Q.PhaseSpace ℝ)
local instance : VectorBundle ℝ (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id ℝ)
    Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ℝ (Bundle.Trivial Q.PhaseSpace ℝ)

/-- The canonical two-form is a smooth section of the bundle of bilinear forms. -/
theorem form_regular : ContMDiff Q.cotangentModel
    (Q.cotangentModel.prod 𝓘(ℝ, Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ)) ∞
    (fun ζ => (⟨ζ, form Q ζ⟩ : Bundle.TotalSpace
      (Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ)
      (fun ζ => TangentSpace Q.cotangentModel ζ →L[ℝ] (TangentSpace Q.cotangentModel ζ →L[ℝ] ℝ)))) := by
  intro ζ₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  apply contMDiffAt_clm_of_apply
  intro v
  let e := trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀
  have he : ζ₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let φ := ConfigurationChart.centeredAt ζ₀.proj
  have hφ : ζ₀ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact mem_chart_source _ _
  have hs (w : Q.PhaseModelSpace) : ContMDiffAt Q.cotangentModel Q.cotangentModel.tangent ∞
      (fun ζ => (⟨ζ, e.symmL ℝ ζ w⟩ : TangentBundle Q.cotangentModel Q.PhaseSpace)) ζ₀ := by
    have hc : ContMDiffAt Q.cotangentModel
        (Q.cotangentModel.prod 𝓘(ℝ, Q.PhaseModelSpace)) ∞
        (fun ζ => (⟨ζ, w⟩ : Bundle.TotalSpace Q.PhaseModelSpace
          (Bundle.Trivial Q.PhaseSpace Q.PhaseModelSpace))) ζ₀ :=
      Bundle.contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id, contMDiffAt_const⟩
    exact (e.contMDiffAt_symmL (IB := Q.cotangentModel) (n := ∞) he).clm_bundle_apply hc
  let a (w : Q.PhaseModelSpace) (ζ : Q.PhaseSpace) :=
    mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ (e.symmL ℝ ζ w)
  have ha (w : Q.PhaseModelSpace) : ContMDiffAt Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞
      (a w) ζ₀ := by
    have ht := ((tangentMap_contMDiffOn_open φ.cotangentChart_spec.2.2.2.1
      φ.cotangentChart.open_source)
      (⟨ζ₀, e.symmL ℝ ζ₀ w⟩ : TangentBundle Q.cotangentModel Q.PhaseSpace) hφ).contMDiffAt
        ((φ.cotangentChart.open_source.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hφ)
    exact (contMDiff_snd_tangentBundle_modelSpace Q.PhaseModelSpace
      𝓘(ℝ, Q.PhaseModelSpace) _).comp ζ₀ (ht.comp ζ₀ (hs w))
  have ha₁ (w : Q.PhaseModelSpace) :=
    ((ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace).contMDiff (n := ∞) _).comp ζ₀ (ha w)
  have ha₂ (w : Q.PhaseModelSpace) :=
    ((ContinuousLinearMap.snd ℝ Q.ModelSpace Q.CotangentModelSpace).contMDiff (n := ∞) _).comp ζ₀ (ha w)
  have hp := (((contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ)).sub
    contDiff_snd).contMDiff _).comp ζ₀
      (((ha₂ v).clm_apply (ha₁ u)).prodMk_space ((ha₂ u).clm_apply (ha₁ v)))
  apply hp.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds he, φ.cotangentChart.open_source.mem_nhds hφ]
    with ζ heζ hφζ
  rw [inCoordinates_apply_eq₂ heζ heζ (Set.mem_univ _)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]
  have hq : ζ.proj ∈ φ.chart.source := by
    simpa only [φ.cotangentChart_spec.2.1, Set.mem_ofPred_eq] using hφζ
  change form Q ζ (e.symm ζ u) (e.symm ζ v) =
    (a v ζ).2 (a u ζ).1 - (a u ζ).2 (a v ζ).1
  dsimp only [a]
  rw [e.symmL_apply heζ, e.symmL_apply heζ]
  exact (coordinate_form Q φ ζ hq (e.symm ζ u) (e.symm ζ v)).2

/-- The inverse symplectic lowering map, constructed from nondegeneracy. -/
def sharp (ζ : Q.PhaseSpace) : Covector Q ζ →L[ℝ] Tangent Q ζ :=
  ((LinearEquiv.ofBijective (form Q ζ).toLinearMap (nondegenerate Q ζ)).toContinuousLinearEquiv).symm.toContinuousLinearMap

@[simp] theorem form_sharp (ζ : Q.PhaseSpace) (p : Covector Q ζ) : form Q ζ (sharp Q ζ p) = p :=
  ((LinearEquiv.ofBijective (form Q ζ).toLinearMap (nondegenerate Q ζ)).toContinuousLinearEquiv).apply_symm_apply p

/-- Nondegeneracy identifies each phase tangent fiber with its dual. -/
def formEquiv (ζ : Q.PhaseSpace) : Tangent Q ζ ≃L[ℝ] Covector Q ζ :=
  (LinearEquiv.ofBijective (form Q ζ).toLinearMap (nondegenerate Q ζ)).toContinuousLinearEquiv

theorem form_inCoordinates_invertible (ζ₀ ζ : Q.PhaseSpace)
    (hv : ζ ∈ (trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀).baseSet)
    (hc : ζ ∈ (trivializationAt (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀).baseSet) :
    (ContinuousLinearMap.inCoordinates Q.PhaseModelSpace (TangentSpace Q.cotangentModel)
      (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀ ζ ζ₀ ζ (form Q ζ)).IsInvertible := by
  let ev := (trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀).continuousLinearEquivAt ℝ ζ hv
  let ec := (trivializationAt (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀).continuousLinearEquivAt ℝ ζ hc
  refine ⟨(ev.symm.trans (formEquiv Q ζ)).trans ec, ?_⟩
  rw [ContinuousLinearMap.inCoordinates_eq hv hc]
  rfl

theorem sharp_inCoordinates (ζ₀ ζ : Q.PhaseSpace)
    (hv : ζ ∈ (trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀).baseSet)
    (hc : ζ ∈ (trivializationAt (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀).baseSet) :
    ContinuousLinearMap.inCoordinates (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q)
      Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀ ζ ζ₀ ζ (sharp Q ζ) =
      (ContinuousLinearMap.inCoordinates Q.PhaseModelSpace (TangentSpace Q.cotangentModel)
        (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀ ζ ζ₀ ζ (form Q ζ)).inverse := by
  let ev := (trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀).continuousLinearEquivAt ℝ ζ hv
  let ec := (trivializationAt (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀).continuousLinearEquivAt ℝ ζ hc
  let A := (ev.symm.trans (formEquiv Q ζ)).trans ec
  have hA : (A : Q.PhaseModelSpace →L[ℝ] (Q.PhaseModelSpace →L[ℝ] ℝ)) =
      ContinuousLinearMap.inCoordinates Q.PhaseModelSpace (TangentSpace Q.cotangentModel)
        (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀ ζ ζ₀ ζ (form Q ζ) := by
    rw [ContinuousLinearMap.inCoordinates_eq hv hc]
    rfl
  rw [← hA, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inCoordinates_eq hc hv]
  rfl

/-- Inversion of the nondegenerate canonical form is smooth in local Hom coordinates. -/
theorem sharp_smooth : ContMDiff Q.cotangentModel
    (Q.cotangentModel.prod 𝓘(ℝ, (Q.PhaseModelSpace →L[ℝ] ℝ) →L[ℝ] Q.PhaseModelSpace)) ∞
    (fun ζ => (⟨ζ, sharp Q ζ⟩ : Bundle.TotalSpace
      ((Q.PhaseModelSpace →L[ℝ] ℝ) →L[ℝ] Q.PhaseModelSpace)
      (fun ζ => Covector Q ζ →L[ℝ] Tangent Q ζ))) := by
  intro ζ₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  have hf := ((contMDiffAt_hom_bundle _).mp (form_regular Q ζ₀)).2
  have hi := form_inCoordinates_invertible Q ζ₀ ζ₀
    (mem_baseSet_trivializationAt _ _ _) (mem_baseSet_trivializationAt _ _ _)
  have hinv := hi.contDiffAt_map_inverse (n := ∞)
  apply (hinv.contMDiffAt.comp ζ₀ hf).congr_of_eventuallyEq
  filter_upwards [(trivializationAt Q.PhaseModelSpace (TangentSpace Q.cotangentModel) ζ₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ _),
    (trivializationAt (Q.PhaseModelSpace →L[ℝ] ℝ) (Covector Q) ζ₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)] with ζ hv hc
  exact sharp_inCoordinates Q ζ₀ ζ hv hc

/-- Pairing a phase tangent vector with an inverse-chart vector gives the canonical coordinate pairing. -/
theorem form_inverseChart (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hζ : ζ.proj ∈ φ.chart.source) (X : Tangent Q ζ) (w : Q.PhaseModelSpace) :
    form Q ζ X (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
      φ.cotangentChart.symm (φ.cotangentChart ζ) w) =
      w.2 (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).1 -
        (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).2 w.1 := by
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have h := (coordinate_form Q φ ζ hζ X
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm (φ.cotangentChart ζ) w)).2
  have hi := φ.cotangentChart_mdifferentiable.comp_symm_deriv (φ.cotangentChart.map_source hs)
  rw [φ.cotangentChart.left_inv hs] at hi
  have hw := congrArg (fun A => A w) hi
  simp only [ContinuousLinearMap.comp_apply] at hw
  exact h.trans (congrArg (fun b : Q.PhaseModelSpace =>
    b.2 (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).1 -
      (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).2 b.1) hw)

/-- The inverse symplectic map is characterized by the two coordinate Hamilton equations. -/
theorem eq_sharp_iff_coordinates (φ : ConfigurationChart Q) (ζ : Q.PhaseSpace)
    (hζ : ζ.proj ∈ φ.chart.source) (p : Covector Q ζ) (X : Tangent Q ζ) :
    X = sharp Q ζ p ↔
      (∀ r : Q.CotangentModelSpace,
        r (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).1 =
          p (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
            φ.cotangentChart.symm (φ.cotangentChart ζ) (0, r))) ∧
      (∀ u : Q.ModelSpace,
        (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ X).2 u =
          -p (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
            φ.cotangentChart.symm (φ.cotangentChart ζ) (u, 0))) := by
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hζ
  have hc := form_inverseChart Q φ ζ hζ (sharp Q ζ p)
  have hp (w : Q.PhaseModelSpace) := congrArg (fun A : Covector Q ζ => A
    (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm (φ.cotangentChart ζ) w))
      (form_sharp Q ζ p)
  have h₁ (r : Q.CotangentModelSpace) := (hp (0, r)).symm.trans (hc (0, r))
  have h₂ (u : Q.ModelSpace) := (hp (u, 0)).symm.trans (hc (u, 0))
  simp only [map_zero, sub_zero] at h₁
  simp only [zero_apply, zero_sub] at h₂
  constructor
  · rintro rfl
    exact ⟨fun r => (h₁ r).symm, fun u => by linarith [h₂ u]⟩
  · rintro ⟨hr, hu⟩
    apply φ.cotangentChart_mdifferentiable.mfderiv_bijective hs |>.1
    apply Prod.ext
    · apply PiLp.ext
      intro i
      exact (hr (PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i)).trans (h₁ _)
    · apply ContinuousLinearMap.ext
      intro u
      exact (hu u).trans (by linarith [h₂ u])
end Canonical

end AOCM
