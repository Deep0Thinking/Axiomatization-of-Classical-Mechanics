module

public import AOCM.Examples.CartesianPhase
public import AOCM.Hamiltonian.Coordinates

/-!
# Momentum shifts and the damping obstruction
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace MomentumShift
variable {Q : ConfigurationManifold}
abbrev Scalar (Q : ConfigurationManifold) := ContMDiffMap Q.model 𝓘(ℝ, ℝ) Q.Carrier ℝ ∞

def differential (χ : Scalar Q) (q : Q.Carrier) : Q.Covector q :=
  mfderiv Q.model 𝓘(ℝ, ℝ) χ q

def shift (χ : Scalar Q) (ζ : Q.PhaseSpace) : Q.PhaseSpace :=
  ⟨ζ.proj, ζ.snd + differential χ ζ.proj⟩

def inverse (χ : Scalar Q) (ζ : Q.PhaseSpace) : Q.PhaseSpace :=
  ⟨ζ.proj, ζ.snd - differential χ ζ.proj⟩

theorem inverse_shift (χ : Scalar Q) (ζ : Q.PhaseSpace) : inverse χ (shift χ ζ) = ζ := by
  cases ζ
  simp [shift, inverse]

theorem shift_inverse (χ : Scalar Q) (ζ : Q.PhaseSpace) : shift χ (inverse χ ζ) = ζ := by
  cases ζ
  simp [shift, inverse]

/-- The scalar generating function expressed in a configuration chart. -/
def scalarInChart (χ : Scalar Q) (φ : ConfigurationChart Q) : Q.ModelSpace → ℝ := χ ∘ φ.chart.symm

/-- The generating function is smooth on the chart target. -/
theorem scalarInChart_contDiffAt (χ : Scalar Q) (φ : ConfigurationChart Q)
    {x : Q.ModelSpace} (hx : x ∈ φ.chart.target) : ContDiffAt ℝ ∞ (scalarInChart χ φ) x :=
  ((χ.contMDiff _).comp x ((φ.smooth_symm x hx).contMDiffAt (φ.chart.open_target.mem_nhds hx))).contDiffAt

/-- The derivative of the chart expression is the actual differential on inverse-chart vectors. -/
theorem scalarInChart_fderiv (χ : Scalar Q) (φ : ConfigurationChart Q)
    (q : Q.Carrier) (hq : q ∈ φ.chart.source) :
    fderiv ℝ (scalarInChart χ φ) (φ.chart q) =
      (differential χ q).comp (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart q)) := by
  have hx := φ.chart.map_source hq
  have hc := mfderiv_comp (φ.chart q) (χ.mdifferentiable (φ.chart.symm (φ.chart q)))
    (((φ.smooth_symm (φ.chart q) hx).contMDiffAt (φ.chart.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [φ.chart.left_inv hq, mfderiv_eq_fderiv] at hc
  exact hc

/-- In coordinates, an exact momentum shift adds the gradient covector and leaves position fixed. -/
def shiftInChart (χ : Scalar Q) (φ : ConfigurationChart Q) (y : Q.PhaseModelSpace) : Q.PhaseModelSpace :=
  (y.1, y.2 + fderiv ℝ (scalarInChart χ φ) y.1)

/-- The coordinate shift represents the original cotangent-bundle map. -/
theorem shift_chart (χ : Scalar Q) (φ : ConfigurationChart Q)
    (ζ : Q.PhaseSpace) (hζ : ζ.proj ∈ φ.chart.source) :
    φ.cotangentChart (shift χ ζ) = shiftInChart χ φ (φ.cotangentChart ζ) := by
  rw [φ.cotangentChart_spec.1, φ.cotangentChart_spec.1]
  change (φ.chart ζ.proj, (ζ.snd + differential χ ζ.proj).comp
    (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart ζ.proj))) =
    (φ.chart ζ.proj, (ζ.snd.comp (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart ζ.proj)) : Q.CotangentModelSpace) +
      fderiv ℝ (scalarInChart χ φ) (φ.chart ζ.proj))
  rw [scalarInChart_fderiv χ φ ζ.proj hζ]
  rfl

/-- Smoothness of the coordinate shift follows from smoothness of the actual first derivative. -/
theorem shiftInChart_contDiffAt (χ : Scalar Q) (φ : ConfigurationChart Q)
    {y : Q.PhaseModelSpace} (hy : y.1 ∈ φ.chart.target) :
    ContDiffAt ℝ ∞ (shiftInChart χ φ) y := by
  have hd := (scalarInChart_contDiffAt χ φ hy).fderiv_right (m := ∞) (by simp)
  exact contDiffAt_fst.prodMk (contDiffAt_snd.add (hd.comp y contDiffAt_fst))

/-- The momentum shift is smooth as a map of the actual cotangent bundle. -/
theorem shift_contMDiff (χ : Scalar Q) :
    ContMDiff Q.cotangentModel Q.cotangentModel ∞ (shift χ) := by
  intro ζ
  let φ := ConfigurationChart.centeredAt ζ.proj
  have hq : ζ.proj ∈ φ.chart.source := mem_chart_source Q.ModelSpace ζ.proj
  have hs : ζ ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact hq
  have hs' : shift χ ζ ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact hq
  have hy : (φ.cotangentChart ζ).1 ∈ φ.chart.target := by
    rw [φ.cotangentChart_spec.1]
    exact φ.chart.map_source hq
  have hlocal : shift χ =ᶠ[𝓝 ζ] φ.cotangentChart.symm ∘ shiftInChart χ φ ∘ φ.cotangentChart := by
    filter_upwards [φ.cotangentChart.open_source.mem_nhds hs] with η hη
    have hηq : η.proj ∈ φ.chart.source := by rwa [φ.cotangentChart_spec.2.1] at hη
    have hηs : shift χ η ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact hηq
    exact (φ.cotangentChart.left_inv hηs).symm.trans (congrArg φ.cotangentChart.symm (shift_chart χ φ η hηq))
  have hmid := ((shiftInChart_contDiffAt χ φ hy).contMDiffAt).comp ζ (φ.cotangentChart_contMDiffAt hs)
  have hout := (φ.cotangentChart_symm_contMDiffAt (φ.cotangentChart.map_source hs')).comp_of_eq
    hmid (shift_chart χ φ ζ hq).symm
  exact hout.congr_of_eventuallyEq hlocal

/-- Subtracting the exact differential is the shift generated by the negative scalar. -/
theorem inverse_eq_shift_neg (χ : Scalar Q) : inverse χ = shift (-χ) := by
  funext ζ
  have hd : differential (-χ) ζ.proj = -differential χ ζ.proj := by
    change mfderiv Q.model 𝓘(ℝ, ℝ) (-χ) ζ.proj = -mfderiv Q.model 𝓘(ℝ, ℝ) χ ζ.proj
    rw [ContMDiffMap.coe_neg, mfderiv_neg]
  change (⟨ζ.proj, ζ.snd - differential χ ζ.proj⟩ : Q.PhaseSpace) =
    ⟨ζ.proj, ζ.snd + differential (-χ) ζ.proj⟩
  rw [hd, sub_eq_add_neg]

/-- The exact momentum shift and its given inverse form a smooth diffeomorphism. -/
def diffeomorph (χ : Scalar Q) : Diffeomorph Q.cotangentModel Q.cotangentModel Q.PhaseSpace Q.PhaseSpace ∞ where
  toFun := shift χ
  invFun := inverse χ
  left_inv := inverse_shift χ
  right_inv := shift_inverse χ
  contMDiff_toFun := shift_contMDiff χ
  contMDiff_invFun := by
    change ContMDiff Q.cotangentModel Q.cotangentModel ∞ (inverse χ)
    rw [inverse_eq_shift_neg]
    exact shift_contMDiff (-χ)

/-- Differentiating the unchanged base projection identifies the shift's effect on base tangent vectors. -/
theorem projection_derivative (χ : Scalar Q) (ζ : Q.PhaseSpace) (v : Canonical.Tangent Q ζ) :
    mfderiv Q.cotangentModel Q.model Q.phaseProjection (shift χ ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v) =
        mfderiv Q.cotangentModel Q.model Q.phaseProjection ζ v := by
  have hp : ContMDiff Q.cotangentModel Q.model ∞ Q.phaseProjection := Bundle.contMDiff_proj Q.Covector
  have hc := mfderiv_comp_apply ζ ((hp _).mdifferentiableAt (by simp))
    ((shift_contMDiff χ ζ).mdifferentiableAt (by simp)) v
  exact hc.symm

/-- The Liouville form changes by the pullback of the generating scalar's differential. -/
theorem liouville_shift (χ : Scalar Q) (ζ : Q.PhaseSpace) (v : Canonical.Tangent Q ζ) :
    Canonical.liouville Q (shift χ ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v) =
    Canonical.liouville Q ζ v + differential χ ζ.proj
      (mfderiv Q.cotangentModel Q.model Q.phaseProjection ζ v) := by
  change (ζ.snd + differential χ ζ.proj)
    (mfderiv Q.cotangentModel Q.model Q.phaseProjection (shift χ ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v)) = _
  rw [projection_derivative χ ζ v]
  rfl

/-- The coordinate derivative adds the Hessian of the generating scalar to the momentum component. -/
theorem shiftInChart_fderiv (χ : Scalar Q) (φ : ConfigurationChart Q)
    {y : Q.PhaseModelSpace} (hy : y.1 ∈ φ.chart.target) (u : Q.PhaseModelSpace) :
    fderiv ℝ (shiftInChart χ φ) y u =
      (u.1, u.2 + fderiv ℝ (fderiv ℝ (scalarInChart χ φ)) y.1 u.1) := by
  have hχ : ContDiffAt ℝ 2 (scalarInChart χ φ) y.1 :=
    (scalarInChart_contDiffAt χ φ hy).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd := ((hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hc := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).add (hd.comp y (hasFDerivAt_fst (𝕜 := ℝ))))
  exact congrArg (fun A => A u) hc.fderiv

/-- Differentiating the local chart equality gives the coordinate representation of the actual tangent map. -/
theorem shift_derivative_inChart (χ : Scalar Q) (φ : ConfigurationChart Q)
    (ζ : Q.PhaseSpace) (hq : ζ.proj ∈ φ.chart.source) (v : Canonical.Tangent Q ζ) :
    mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart (shift χ ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v) =
    fderiv ℝ (shiftInChart χ φ) (φ.cotangentChart ζ)
      (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v) := by
  have hs : ζ ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact hq
  have hs' : shift χ ζ ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact hq
  have hy : (φ.cotangentChart ζ).1 ∈ φ.chart.target := by
    rw [φ.cotangentChart_spec.1]
    exact φ.chart.map_source hq
  have he : (φ.cotangentChart ∘ shift χ) =ᶠ[𝓝 ζ] (shiftInChart χ φ ∘ φ.cotangentChart) := by
    filter_upwards [φ.cotangentChart.open_source.mem_nhds hs] with η hη
    have hηq : η.proj ∈ φ.chart.source := by rwa [φ.cotangentChart_spec.2.1] at hη
    exact shift_chart χ φ η hηq
  have h₁ := mfderiv_comp_apply ζ ((φ.cotangentChart_contMDiffAt hs').mdifferentiableAt (by simp))
    ((shift_contMDiff χ ζ).mdifferentiableAt (by simp)) v
  have h₂ := mfderiv_comp_apply ζ
    ((shiftInChart_contDiffAt χ φ hy).contMDiffAt.mdifferentiableAt (by simp))
    ((φ.cotangentChart_contMDiffAt hs).mdifferentiableAt (by simp)) v
  simp only [mfderiv_eq_fderiv] at h₂
  exact h₁.symm.trans ((congrArg (fun A => A v) (he.mfderiv_eq (I := Q.cotangentModel)
    (I' := 𝓘(ℝ, Q.PhaseModelSpace)))).trans h₂)

/-- Symmetry of the generating Hessian makes an exact momentum shift symplectic. -/
theorem form_shift (χ : Scalar Q) (ζ : Q.PhaseSpace) (v w : Canonical.Tangent Q ζ) :
    Canonical.form Q (shift χ ζ)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v)
      (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ w) = Canonical.form Q ζ v w := by
  let φ := ConfigurationChart.centeredAt ζ.proj
  have hq : ζ.proj ∈ φ.chart.source := mem_chart_source Q.ModelSpace ζ.proj
  have hy : (φ.cotangentChart ζ).1 ∈ φ.chart.target := by
    rw [φ.cotangentChart_spec.1]
    exact φ.chart.map_source hq
  have hχ : ContDiffAt ℝ 2 (scalarInChart χ φ) (φ.cotangentChart ζ).1 :=
    (scalarInChart_contDiffAt χ φ hy).of_le (WithTop.coe_le_coe.mpr le_top)
  let a := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ v
  let b := mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart ζ w
  have h₁ := (Canonical.coordinate_form Q φ (shift χ ζ) hq
    (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v)
    (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ w)).2
  have h₂ := (Canonical.coordinate_form Q φ ζ hq v w).2
  rw [shift_derivative_inChart χ φ ζ hq v, shift_derivative_inChart χ φ ζ hq w,
    shiftInChart_fderiv χ φ hy, shiftInChart_fderiv χ φ hy] at h₁
  rw [h₁, h₂]
  change (b.2 a.1 + fderiv ℝ (fderiv ℝ (scalarInChart χ φ)) (φ.cotangentChart ζ).1 b.1 a.1) -
    (a.2 b.1 + fderiv ℝ (fderiv ℝ (scalarInChart χ φ)) (φ.cotangentChart ζ).1 a.1 b.1) =
      b.2 a.1 - a.2 b.1
  rw [(hχ.isSymmSndFDerivAt (by simp)).eq b.1 a.1]
  ring

/-- An exact momentum shift has the stated Liouville-form change and is symplectic. -/
theorem canonical (χ : Scalar Q) :
    (∃ Ψ : Diffeomorph Q.cotangentModel Q.cotangentModel Q.PhaseSpace Q.PhaseSpace ∞,
      (∀ ζ, Ψ ζ = shift χ ζ) ∧ (∀ ζ, Ψ.symm ζ = inverse χ ζ)) ∧
    (∀ ζ (v : Canonical.Tangent Q ζ),
      Canonical.liouville Q (shift χ ζ)
          (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v) =
        Canonical.liouville Q ζ v +
          differential χ ζ.proj
            (mfderiv Q.cotangentModel Q.model Q.phaseProjection ζ v)) ∧
    (∀ ζ (v w : Canonical.Tangent Q ζ),
      Canonical.form Q (shift χ ζ)
          (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ v)
          (mfderiv Q.cotangentModel Q.cotangentModel (shift χ) ζ w) = Canonical.form Q ζ v w) := by
  exact ⟨⟨diffeomorph χ, fun _ => rfl, fun _ => rfl⟩, liouville_shift χ, form_shift χ⟩
end MomentumShift



namespace DampingObstruction
abbrev Q := Cartesian.configuration 1
abbrev e : Cartesian.Space 1 := EuclideanSpace.single 0 1

def coordinateField (m k β : ℝ) (ζ : Q.PhaseSpace) : Q.PhaseModelSpace :=
  ((ζ.snd e / m) • e, (-k * (show Cartesian.Space 1 from ζ.proj) 0 - β * ζ.snd e) • innerSL ℝ e)

/-- A Hamiltonian for the proposed field would have these two specified phase partial derivatives. -/
theorem required_partials (m k β : ℝ) {Ω : PhaseDomain Q} (H : Hamiltonian Ω)
    (hH : ∀ z : Ω.Point,
      mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) (Cartesian.chart 1).cotangentChart z.val.2
        (H.field z) = coordinateField m k β z.val.2) (z : Ω.Point) :
    fderiv ℝ (H.inChart (Cartesian.chart 1)) (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
      (0, (e, 0)) = k * (show Cartesian.Space 1 from z.val.2.proj) 0 + β * z.val.2.snd e ∧
    fderiv ℝ (H.inChart (Cartesian.chart 1)) (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
      (0, (0, innerSL ℝ e)) = z.val.2.snd e / m := by
  have hc := (H.field_iff_coordinates z (Cartesian.chart 1) (Set.mem_univ _) (H.field z)).mp rfl
  rw [hH z] at hc
  have hq := hc.2 e
  have hp := hc.1 (innerSL ℝ e)
  change ((-k * (show Cartesian.Space 1 from z.val.2.proj) 0 - β * z.val.2.snd e) • innerSL ℝ e) e = _ at hq
  change innerSL ℝ e ((z.val.2.snd e / m) • e) = _ at hp
  simp only [smul_apply, map_smul, smul_eq_mul, innerSL_apply_apply,
    e, EuclideanSpace.inner_single_left, map_one, PiLp.single_apply, ite_true, mul_one] at hq hp
  constructor
  · linarith [hq]
  · exact hp.symm

/-- Linear damping in the fixed canonical phase variables admits no Hamiltonian
on any nonempty open time–phase domain. -/
theorem no_hamiltonian (m k β : ℝ) (hm : 0 < m) (hk : 0 < k) (hβ : 0 < β)
    (Ω : PhaseDomain Q) : ¬ ∃ H : Hamiltonian Ω, ∀ z : Ω.Point,
      mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) (Cartesian.chart 1).cotangentChart z.val.2
        (H.field z) = coordinateField m k β z.val.2 := by
  rintro ⟨H, hH⟩
  obtain ⟨z₀, hz₀⟩ := Ω.nonempty
  let z : Ω.Point := ⟨z₀, hz₀⟩
  let y₀ : ℝ × Q.PhaseModelSpace := (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
  let G := H.inChart (Cartesian.chart 1)
  let Ψ : ℝ × Q.PhaseModelSpace → Q.ExtendedPhaseSpace :=
    fun y => (y.1, (Cartesian.chart 1).cotangentChart.symm y.2)
  let u : ℝ × Q.PhaseModelSpace := (0, (e, 0))
  let v : ℝ × Q.PhaseModelSpace := (0, (0, innerSL ℝ e))
  let phase := ContinuousLinearMap.snd ℝ ℝ Q.PhaseModelSpace
  let pos := ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace
  let mom := ContinuousLinearMap.snd ℝ Q.ModelSpace Q.CotangentModelSpace
  let A : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ := (innerSL ℝ e).comp (pos.comp phase)
  let B : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp (mom.comp phase)
  have hA (y : ℝ × Q.PhaseModelSpace) : A y = (show Cartesian.Space 1 from y.2.1) 0 := by
    change innerSL ℝ e y.2.1 = _
    simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hB (y : ℝ × Q.PhaseModelSpace) : B y = y.2.2 e := rfl
  have hy₀ : y₀.2 ∈ (Cartesian.chart 1).cotangentChart.target := by
    rw [Cartesian.cotangentChart_target]
    exact Set.mem_univ _
  have hΨ : ContinuousAt Ψ y₀ := continuousAt_fst.prodMk
    (((Cartesian.chart 1).cotangentChart.continuousAt_symm hy₀).comp continuousAt_snd)
  have hbase : Ψ y₀ = z.val := by
    change (z.val.1, (Cartesian.chart 1).cotangentChart.symm ((Cartesian.chart 1).cotangentChart z.val.2)) = z.val
    rw [Cartesian.cotangentChart_apply, Cartesian.cotangentChart_symm_apply]
  have hΩ : Ψ y₀ ∈ Ω.openSet := by rw [hbase]; exact z.property
  have hn := hΨ.preimage_mem_nhds (Ω.openSet.isOpen.mem_nhds hΩ)
  have hloc : (fun y => fderiv ℝ G y u) =ᶠ[𝓝 y₀] ⇑(k • A + β • B) ∧
      (fun y => fderiv ℝ G y v) =ᶠ[𝓝 y₀] ⇑((m⁻¹ : ℝ) • B) := by
    have hpair : ∀ᶠ y in 𝓝 y₀,
        fderiv ℝ G y u = (k • A + β • B) y ∧
        fderiv ℝ G y v = ((m⁻¹ : ℝ) • B) y := by
      filter_upwards [hn] with y hy
      let x : Ω.Point := ⟨Ψ y, hy⟩
      have hp := required_partials m k β H hH x
      have hcoords : (x.val.1, (Cartesian.chart 1).cotangentChart x.val.2) = y := by
        change (y.1, (Cartesian.chart 1).cotangentChart ((Cartesian.chart 1).cotangentChart.symm y.2)) = y
        rw [Cartesian.cotangentChart_symm_apply, Cartesian.cotangentChart_apply]
        rfl
      have hq : (show Cartesian.Space 1 from x.val.2.proj) 0 = (show Cartesian.Space 1 from y.2.1) 0 := by
        change (show Cartesian.Space 1 from ((Cartesian.chart 1).cotangentChart.symm y.2).proj) 0 = _
        rw [Cartesian.cotangentChart_symm_apply]
      have hmom : x.val.2.snd e = y.2.2 e := by
        change ((Cartesian.chart 1).cotangentChart.symm y.2).snd e = _
        rw [Cartesian.cotangentChart_symm_apply]
        rfl
      rw [hcoords, hq, hmom] at hp
      constructor
      · simpa only [add_apply, smul_apply, smul_eq_mul, hA, hB] using hp.1
      · simpa only [smul_apply, smul_eq_mul, hB, div_eq_mul_inv, mul_comm] using hp.2
    exact ⟨hpair.mono fun _ h => h.1, hpair.mono fun _ h => h.2⟩
  have hG : ContDiffAt ℝ 2 G y₀ :=
    (H.inChart_contDiffAt z (Cartesian.chart 1) (Set.mem_univ _)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have heval (a b : ℝ × Q.PhaseModelSpace) :
      fderiv ℝ (fun y => fderiv ℝ G y a) y₀ b = fderiv ℝ (fderiv ℝ G) y₀ b a := by
    have hc := ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp y₀ hd).fderiv
    exact congrArg (fun D => D b) hc
  have hq := congrArg (fun D : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ => D v) (hloc.1.fderiv_eq (𝕜 := ℝ))
  have hp := congrArg (fun D : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ => D u) (hloc.2.fderiv_eq (𝕜 := ℝ))
  rw [heval, (k • A + β • B).fderiv] at hq
  rw [heval, ((m⁻¹ : ℝ) • B).fderiv] at hp
  have hsym := (hG.isSymmSndFDerivAt (by simp)).eq v u
  have hbeta : β = 0 := by
    rw [hq, hp] at hsym
    have hAv : A v = 0 := by rw [hA]; rfl
    have hBv : B v = 1 := by
      change innerSL ℝ e e = 1
      simp [e, innerSL_apply_apply]
    have hBu : B u = 0 := rfl
    change k * A v + β * B v = m⁻¹ * B u at hsym
    rw [hAv, hBv, hBu] at hsym
    simpa only [mul_zero, mul_one, zero_add] using hsym
  have hpos := mul_pos (mul_pos hm hk) hβ
  rw [hbeta, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

end DampingObstruction

end AOCM
