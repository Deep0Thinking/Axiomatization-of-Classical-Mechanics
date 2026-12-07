/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Construction
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Acceleration under a change of configuration coordinates

The second derivative is the derivative of the Fréchet derivative, evaluated
twice on the velocity. All formulas use actual derivatives of the chart transition.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tangent lift of a configuration change, leaving physical time fixed. -/
def transition (f : E → E) (z : State E) : State E :=
  (z.1, (f z.2.1, fderiv ℝ f z.2.1 z.2.2))

/-- The derivative of the lifted transition on an arbitrary state tangent. -/
theorem transition_fderiv (f : E → E) (z : State E) (hf : ContDiffAt ℝ 2 f z.2.1)
    (w : State E) :
    fderiv ℝ (transition f) z w =
      (w.1, (fderiv ℝ f z.2.1 w.2.1,
        fderiv ℝ f z.2.1 w.2.2 + fderiv ℝ (fderiv ℝ f) z.2.1 w.2.1 z.2.2)) := by
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have hdf := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).comp z hx
  have hpos := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp z hx
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (hpos.prodMk (hdf.clm_apply hu))
  have he := congrArg (fun L => L w) h.fderiv
  convert! he using 1

/-- The lifted coordinate transition is differentiable whenever f is C² locally. -/
theorem transition_differentiableAt (f : E → E) (z : State E)
    (hf : ContDiffAt ℝ 2 f z.2.1) : DifferentiableAt ℝ (transition f) z := by
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have hdf := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt).comp z hx
  have hpos := (hf.differentiableAt (by norm_num)).hasFDerivAt.comp z hx
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    (hpos.prodMk (hdf.clm_apply hu))).differentiableAt

end AOCM.Coordinates

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ ψ : ConfigurationChart Q) {D : EvolutionDomain Q}

/-- The configuration transition ψ∘φ⁻¹, used only on the chart overlap. -/
def transition : Q.ModelSpace → Q.ModelSpace := ψ.chart ∘ φ.chart.symm

theorem transition_contDiffAt (q : Q.Carrier)
    (hφ : q ∈ φ.chart.source) (hψ : q ∈ ψ.chart.source) :
    ContDiffAt ℝ ∞ (φ.transition ψ) (φ.chart q) := by
  have hi := (φ.smooth_symm (φ.chart q) (φ.chart.map_source hφ)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hφ))
  have hp : ContMDiffAt Q.model 𝓘(ℝ, Q.ModelSpace) ∞ ψ.chart (φ.chart.symm (φ.chart q)) := by
    rw [φ.chart.left_inv hφ]
    exact (ψ.smooth q hψ).contMDiffAt (ψ.chart.open_source.mem_nhds hψ)
  exact (hp.comp _ hi).contDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem transition_velocity (q : Q.Carrier) (v : Q.Velocity q)
    (hφ : q ∈ φ.chart.source) (hψ : q ∈ ψ.chart.source) :
    fderiv ℝ (φ.transition ψ) (φ.chart q)
        (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v) =
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) ψ.chart q v := by
  have hφd : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hψd := ((ψ.smooth q hψ).contMDiffAt
    (ψ.chart.open_source.mem_nhds hψ)).mdifferentiableAt (by simp)
  have hψi : MDifferentiableAt Q.model 𝓘(ℝ, Q.ModelSpace) ψ.chart (φ.chart.symm (φ.chart q)) := by
    rwa [φ.chart.left_inv hφ]
  have hc := mfderiv_comp (φ.chart q) hψi
    (hφd.mdifferentiableAt_symm (φ.chart.map_source hφ))
  rw [φ.chart.left_inv hφ] at hc
  have hi := congrArg (fun L => L v) (hφd.symm_comp_deriv hφ)
  have hnorm : mfderiv 𝓘(ℝ, Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
      (φ.transition ψ) (φ.chart q) = fderiv ℝ (φ.transition ψ) (φ.chart q) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hnorm]
  change mfderiv 𝓘(ℝ, Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace) (ψ.chart ∘ φ.chart.symm)
    (φ.chart q) (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v) = _
  rw [hc]
  change mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) ψ.chart q
    ((mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart q))
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v)) = _
  rw [show (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart q))
      (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q v) = v from hi]

/-- The tangent lift of the configuration transition equals the actual state transition. -/
theorem transition_state (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    Coordinates.transition (φ.transition ψ) (φ.stateChart D z) = ψ.stateChart D z := by
  rw [φ.stateChart_apply, ψ.stateChart_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact congrArg ψ.chart (φ.chart.left_inv hφ)
    · exact φ.transition_velocity ψ _ _ hφ hψ

set_option backward.isDefEq.respectTransparency false in
/-- Differentiating the actual state-chart transition transports every tangent vector. -/
theorem stateDerivative_change (z : D.Point) (v : TangentSpace Q.evolutionModel z)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    ψ.stateDerivative z v =
      fderiv ℝ (Coordinates.transition (φ.transition ψ)) (φ.stateChart D z)
        (φ.stateDerivative z v) := by
  have he : (ψ.stateChart D) =ᶠ[𝓝 z] Coordinates.transition (φ.transition ψ) ∘ φ.stateChart D := by
    filter_upwards [(φ.stateChart D).open_source.mem_nhds ((φ.mem_stateChart_source D z).mpr hφ),
      (ψ.stateChart D).open_source.mem_nhds ((ψ.mem_stateChart_source D z).mpr hψ)] with y hyφ hyψ
    exact (φ.transition_state ψ y ((φ.mem_stateChart_source D y).mp hyφ)
      ((ψ.mem_stateChart_source D y).mp hyψ)).symm
  have hf := (contDiffAt_infty.mp (φ.transition_contDiffAt ψ _ hφ hψ)) 2
  have hd := (Coordinates.transition_differentiableAt (φ.transition ψ) (φ.stateChart D z) hf).mdifferentiableAt
  have hc := mfderiv_comp z hd ((φ.stateChart_contMDiffAt z hφ).mdifferentiableAt (by simp))
  have h := congrArg (fun L => L v) (he.mfderiv_eq.trans hc)
  convert! h using 1
  rw [mfderiv_eq_fderiv]
  rfl

/-- The second-order coordinate form acquires the quadratic velocity term. -/
theorem secondOrder_transition (z : D.Point) (v : TangentSpace Q.evolutionModel z)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (a : Q.ModelSpace)
    (hv : φ.stateDerivative z v = (1, ((φ.stateChart D z).2.2, a))) :
    ψ.stateDerivative z v = (1, ((ψ.stateChart D z).2.2,
      fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) a +
      fderiv ℝ (fderiv ℝ (φ.transition ψ)) (φ.chart (D.configuration z))
        (φ.stateChart D z).2.2 (φ.stateChart D z).2.2)) := by
  rw [φ.stateDerivative_change ψ z v hφ hψ, hv,
    Coordinates.transition_fderiv _ _ ((contDiffAt_infty.mp
      (φ.transition_contDiffAt ψ _ hφ hψ)) 2)]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2)
        (φ.transition_state ψ z hφ hψ)
    · rfl

/-- Coordinate covariance (`prop:chart-change`): the actual C¹ coordinate accelerations obey the second-derivative rule. -/
theorem acceleration_transform (Γ : SecondOrderField D) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    ψ.acceleration Γ (ψ.coordinateState z hψ) =
      fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z))
        (φ.acceleration Γ (φ.coordinateState z hφ)) +
      fderiv ℝ (fderiv ℝ (φ.transition ψ)) (φ.chart (D.configuration z))
        (φ.stateChart D z).2.2 (φ.stateChart D z).2.2 := by
  rw [ψ.acceleration_at_state]
  exact congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2)
    (φ.secondOrder_transition ψ z (Γ.toFun z) hφ hψ _ (φ.stateDerivative_eq Γ z hφ))

end AOCM.ConfigurationChart
