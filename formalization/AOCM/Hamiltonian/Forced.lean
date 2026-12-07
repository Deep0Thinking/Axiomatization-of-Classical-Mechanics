/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Motion

/-!
# Hamilton equations with an external force

A force at a phase state is a covector on its configuration fiber. Pulling it
back by the phase projection gives the semibasic work one-form. The forced
field is the canonical sharp of `dH - work`, giving `q̇ = ∂H/∂p` and
`ṗ = -∂H/∂q + F`. The equations themselves need no regularity assumption on
the force family; existence is not asserted here. Legendre transport supplies
the force family from an independently specified C¹ configuration-state law.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- The phase projection and its actual differential determine the force fibers.
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- Configuration covectors parametrized by admitted time–phase states. -/
abbrev PhaseForce {Q : ConfigurationManifold} (Ω : PhaseDomain Q) :=
  (z : Ω.Point) → Q.Covector z.val.2.proj

namespace ConfigurationChart
variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- The inverse cotangent chart projects to the inverse configuration chart. -/
theorem phaseProjection_inverse_derivative (ζ : Q.PhaseSpace)
    (hz : ζ.proj ∈ φ.chart.source) (u : Q.PhaseModelSpace) :
    mfderiv Q.cotangentModel Q.model Q.phaseProjection ζ
      (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
        φ.cotangentChart.symm (φ.cotangentChart ζ) u) =
      mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart ζ.proj) u.1 := by
  have hs : ζ ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hz
  let y := φ.cotangentChart ζ
  have hy := φ.cotangentChart.map_source hs
  have ht : y ∈ φ.chart.target ×ˢ Set.univ := φ.cotangentChart_spec.2.2.1 ▸ hy
  have hp : ContMDiff Q.cotangentModel Q.model ∞ Q.phaseProjection :=
    Bundle.contMDiff_proj Q.Covector
  have he := φ.cotangentChart_symm_contMDiffAt hy
  have hi := (φ.smooth_symm y.1 ht.1).contMDiffAt (φ.chart.open_target.mem_nhds ht.1)
  have hproj : (Q.phaseProjection ∘ φ.cotangentChart.symm) =ᶠ[𝓝 y]
      (φ.chart.symm ∘ (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace)) := by
    filter_upwards [φ.cotangentChart.open_target.mem_nhds hy] with z hz
    rw [Function.comp_apply, φ.cotangentChart_symm_apply z hz]
    rfl
  have hd : (mfderiv Q.cotangentModel Q.model Q.phaseProjection
      (φ.cotangentChart.symm y)).comp
      (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel φ.cotangentChart.symm y) =
        (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm y.1).comp
          (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace) := by
    rw [← mfderiv_comp y ((hp _).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp)), hproj.mfderiv_eq]
    have hf : MDifferentiableAt 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.ModelSpace)
        (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace) y :=
      (ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace).mdifferentiableAt
    have hc := mfderiv_comp y (hi.mdifferentiableAt (by simp)) hf
    simp only [mfderiv_eq_fderiv, fderiv_fst] at hc
    convert! hc using 1
  rw [φ.cotangentChart.left_inv hs] at hd
  have hy1 : y.1 = φ.chart ζ.proj := congrArg Prod.fst (φ.cotangentChart_spec.1 ζ)
  rw [hy1] at hd
  exact congrArg (fun A => A u) hd

end ConfigurationChart

namespace Hamiltonian
variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q}
  (H : Hamiltonian Ω) (F : PhaseForce Ω)

/-- External virtual work pulled back to the phase tangent space. -/
def externalWork (z : Ω.Point) : Canonical.Covector Q z.val.2 :=
  (F z).comp (mfderiv Q.cotangentModel Q.model Q.phaseProjection z.val.2)

/-- External work evaluates only the configuration component in a phase chart. -/
theorem externalWork_inChart (z : Ω.Point) (φ : ConfigurationChart Q)
    (hz : z.val.2.proj ∈ φ.chart.source) (w : Q.PhaseModelSpace) :
    externalWork F z (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
      φ.cotangentChart.symm (φ.cotangentChart z.val.2) w) =
        F z (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm
          (φ.chart z.val.2.proj) w.1) := by
  convert! congrArg (F z) (φ.phaseProjection_inverse_derivative z.val.2 hz w) using 1

/-- The intrinsic forced field; the minus sign produces a positive momentum force. -/
def forcedField (z : Ω.Point) : Canonical.Tangent Q z.val.2 :=
  Canonical.sharp Q z.val.2 (H.phaseDifferential z - externalWork F z)

/-- A C¹ phase history satisfying the actual intrinsic forced tangent equation. -/
def IsForcedMotion {I : TimeInterval} (σ : History Q I) : Prop :=
  ∀ t : I.Point, ∃ ht : (t.val, σ t) ∈ Ω.openSet,
    mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ) =
      H.forcedField F ⟨(t.val, σ t), ht⟩

/-- Zero external force recovers the existing Hamiltonian motion predicate. -/
@[simp] theorem forcedMotion_zero {I : TimeInterval} (σ : History Q I) :
    H.IsForcedMotion (fun _ => 0) σ ↔ H.IsMotion σ := by
  simp only [IsForcedMotion, IsMotion, forcedField, externalWork,
    ContinuousLinearMap.zero_comp, sub_zero, field]

-- Reducing both induced cotangent derivatives expands dependent manifold instances.
set_option maxHeartbeats 1000000 in
/-- The intrinsic forced equation is precisely the two forced Hamilton equations. -/
theorem forcedField_iff_coordinates (z : Ω.Point) (φ : ConfigurationChart Q)
    (hz : z.val.2.proj ∈ φ.chart.source) (X : Canonical.Tangent Q z.val.2) :
    X = H.forcedField F z ↔
      (∀ p : Q.CotangentModelSpace,
        p (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
          φ.cotangentChart z.val.2 X).1 =
            fderiv ℝ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) (0, (0, p))) ∧
      (∀ u : Q.ModelSpace,
        (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace)
          φ.cotangentChart z.val.2 X).2 u =
            -fderiv ℝ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) (0, (u, 0)) +
              F z (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm
                (φ.chart z.val.2.proj) u)) := by
  rw [forcedField, Canonical.eq_sharp_iff_coordinates Q φ z.val.2 hz]
  simp only [sub_apply, H.phaseDifferential_chart z φ hz,
    externalWork_inChart F z φ hz, map_zero, sub_zero, neg_sub]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun u => by linarith [h₂ u]⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun u => by linarith [h₂ u]⟩

/-- The intrinsic forced motion equation is equivalent to forced Hamilton equations in every chart. -/
theorem forcedMotion_iff_coordinates {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet) : H.IsForcedMotion F σ ↔
    ∀ (φ : ConfigurationChart Q) (t : I.Point), (σ t).proj ∈ φ.chart.source →
      let y := φ.cotangentChart (σ t)
      let dy := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ)
      (∀ p : Q.CotangentModelSpace, p dy.1 = fderiv ℝ (H.inChart φ) (t.val, y) (0, (0, p))) ∧
      (∀ u : Q.ModelSpace, dy.2 u = -fderiv ℝ (H.inChart φ) (t.val, y) (0, (u, 0)) +
        F ⟨(t.val, σ t), hσ t⟩ (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model
          φ.chart.symm (φ.chart (σ t).proj) u)) := by
  have hd (φ : ConfigurationChart Q) (t : I.Point)
      (ht : (σ t).proj ∈ φ.chart.source) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ) =
        mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart (σ t)
          (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) := by
    have hs : σ t ∈ φ.cotangentChart.source := by
      rw [φ.cotangentChart_spec.2.1]
      exact ht
    exact mfderiv_comp_apply t (φ.cotangentChart_mdifferentiable.mdifferentiableAt hs)
      (σ.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
  constructor
  · intro h φ t ht
    obtain ⟨hz, hv⟩ := h t
    have hc := (H.forcedField_iff_coordinates F ⟨(t.val, σ t), hz⟩ φ ht
      (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ))).mp hv
    simpa only [hd φ t ht] using hc
  · intro h t
    refine ⟨hσ t, ?_⟩
    let φ := ConfigurationChart.centeredAt (σ t).proj
    have ht : (σ t).proj ∈ φ.chart.source := mem_chart_source _ _
    apply (H.forcedField_iff_coordinates F ⟨(t.val, σ t), hσ t⟩ φ ht _).mpr
    simpa only [hd φ t ht] using h φ t ht

end Hamiltonian
end AOCM
