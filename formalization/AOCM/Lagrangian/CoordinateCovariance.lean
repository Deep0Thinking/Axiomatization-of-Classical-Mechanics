/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Transformation
public import AOCM.Lagrangian.CoordinateDynamics

/-!
# Covariance of the Euler–Lagrange equations

The coordinate momentum and configuration-partial transformation laws are
differentiated on actual chart overlaps. Symmetry of the chart transition's
second derivative cancels the extra terms. The residual is a covector, so the
local regular-Lagrangian fields agree as intrinsic tangent vectors.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Coordinate momentum transforms by the dual configuration-chart derivative. -/
theorem coordinateMomentum_transition (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (u : Q.ModelSpace) :
    L.coordinateMomentum φ (φ.stateChart D z) u =
      L.coordinateMomentum ψ (ψ.stateChart D z)
        (fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u) := by
  have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp),φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hi := congrArg (fun A => A u) (hd.comp_symm_deriv (φ.chart.map_source hφ))
  rw [φ.chart.left_inv hφ] at hi
  have hv := φ.transition_velocity ψ (D.configuration z)
    (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)) u) hφ hψ
  change fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z))
    (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (D.configuration z)
      (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)) u)) = _ at hv
  rw [show mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (D.configuration z)
      (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)) u) = u from hi] at hv
  rw [L.coordinateMomentum_apply φ z hφ,L.momentum_coordinate ψ z hψ]
  exact congrArg (L.coordinateMomentum ψ (ψ.stateChart D z)) hv.symm

/-- Coordinate Lagrangians agree through the actual tangent-lifted transition near an admitted overlap state. -/
theorem inChart_transition_eventually_eq (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    L.inChart φ =ᶠ[𝓝 (φ.stateChart D z)]
      (fun y => L.inChart ψ (Coordinates.transition (φ.transition ψ) y)) := by
  have hs := (φ.mem_stateChart_source D z).mpr hφ
  have hy := (φ.stateChart D).map_source hs
  have hψs : (φ.stateChart D).symm (φ.stateChart D z) ∈ (ψ.stateChart D).source := by
    rw [(φ.stateChart D).left_inv hs]
    exact (ψ.mem_stateChart_source D z).mpr hψ
  filter_upwards [(φ.stateChart D).open_target.mem_nhds hy,
    (φ.stateChart D).continuousAt_symm hy ((ψ.stateChart D).open_source.mem_nhds hψs)] with y hy hψy
  let w := (φ.stateChart D).symm y
  have hwφ := (φ.mem_stateChart_source D w).mp ((φ.stateChart D).map_target hy)
  have hwψ := (ψ.mem_stateChart_source D w).mp hψy
  have ht := φ.transition_state ψ w hwφ hwψ
  rw [(φ.stateChart D).right_inv hy] at ht
  rw [ht,L.inChart_at ψ w hwψ]
  rfl

/-- The coordinate momentum transformation holds on an open overlap neighborhood and may be differentiated there. -/
theorem coordinateMomentum_transition_eventually_eq (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (u : Q.ModelSpace) :
    (fun y => L.coordinateMomentum φ y u) =ᶠ[𝓝 (φ.stateChart D z)]
      (fun y => L.coordinateMomentum ψ (Coordinates.transition (φ.transition ψ) y)
        (fderiv ℝ (φ.transition ψ) y.2.1 u)) := by
  have hs := (φ.mem_stateChart_source D z).mpr hφ
  have hy := (φ.stateChart D).map_source hs
  have hψs : (φ.stateChart D).symm (φ.stateChart D z) ∈ (ψ.stateChart D).source := by
    rw [(φ.stateChart D).left_inv hs]
    exact (ψ.mem_stateChart_source D z).mpr hψ
  filter_upwards [(φ.stateChart D).open_target.mem_nhds hy,
    (φ.stateChart D).continuousAt_symm hy ((ψ.stateChart D).open_source.mem_nhds hψs)] with y hy hψy
  let w := (φ.stateChart D).symm y
  have hwφ := (φ.mem_stateChart_source D w).mp ((φ.stateChart D).map_target hy)
  have hwψ := (ψ.mem_stateChart_source D w).mp hψy
  have ht := φ.transition_state ψ w hwφ hwψ
  rw [(φ.stateChart D).right_inv hy] at ht
  have hp := L.coordinateMomentum_transition φ ψ w hwφ hwψ u
  have hq := congrArg (fun s => s.2.1) ((φ.stateChart D).right_inv hy)
  rw [(φ.stateChart D).right_inv hy] at hp
  rw [ht]
  change φ.chart (D.configuration w) = y.2.1 at hq
  rw [← hq]
  exact hp

/-- Changing configuration coordinates adds the second-derivative momentum term to the configuration partial. -/
theorem coordinateConfigurationPartial_transition (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (u : Q.ModelSpace) :
    L.coordinateConfigurationPartial φ (φ.stateChart D z) u =
      L.coordinateConfigurationPartial ψ (ψ.stateChart D z)
        (fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u) +
      L.coordinateMomentum ψ (ψ.stateChart D z)
        (fderiv ℝ (fderiv ℝ (φ.transition ψ)) (φ.chart (D.configuration z)) u (φ.stateChart D z).2.2) := by
  let y := φ.stateChart D z
  have hyψ := (ψ.stateChart D).map_source ((ψ.mem_stateChart_source D z).mpr hψ)
  have hf := (contDiffAt_infty.mp (φ.transition_contDiffAt ψ _ hφ hψ)) 2
  have hT := (Coordinates.transition_differentiableAt (φ.transition ψ) y hf).hasFDerivAt
  have hL : DifferentiableAt ℝ (L.inChart ψ) (Coordinates.transition (φ.transition ψ) y) := by
    rw [φ.transition_state ψ z hφ hψ]
    exact (L.inChart_contDiffAt ψ hyψ).differentiableAt (by simp)
  have hc := hL.hasFDerivAt.comp y hT
  have hd := ((L.inChart_transition_eventually_eq φ ψ z hφ hψ).fderiv_eq (𝕜 := ℝ)).trans hc.fderiv
  have hu := congrArg (fun A => A (0,(u,0))) hd
  change fderiv ℝ (L.inChart φ) y (0,(u,0)) =
    fderiv ℝ (L.inChart ψ) (Coordinates.transition (φ.transition ψ) y)
      (fderiv ℝ (Coordinates.transition (φ.transition ψ)) y (0,(u,0))) at hu
  rw [Coordinates.transition_fderiv _ _ hf,φ.transition_state ψ z hφ hψ] at hu
  simp only [map_zero,zero_add] at hu
  change L.coordinateConfigurationPartial φ y u = _ at hu
  rw [hu]
  change fderiv ℝ (L.inChart ψ) (ψ.stateChart D z)
      (0,(fderiv ℝ (φ.transition ψ) y.2.1 u,
        fderiv ℝ (fderiv ℝ (φ.transition ψ)) y.2.1 u y.2.2)) =
    fderiv ℝ (L.inChart ψ) (ψ.stateChart D z) (0,(fderiv ℝ (φ.transition ψ) y.2.1 u,0)) +
      fderiv ℝ (L.inChart ψ) (ψ.stateChart D z)
        (0,(0,fderiv ℝ (fderiv ℝ (φ.transition ψ)) y.2.1 u y.2.2))
  rw [← map_add]
  congr 1
  simp

/-- The momentum derivative acquires the corresponding second-derivative term under a chart change. -/
theorem coordinateMomentum_fderiv_transition (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (X : Coordinates.State Q.ModelSpace) (u : Q.ModelSpace) :
    fderiv ℝ (L.coordinateMomentum φ) (φ.stateChart D z) X u =
      fderiv ℝ (L.coordinateMomentum ψ) (ψ.stateChart D z)
        (fderiv ℝ (Coordinates.transition (φ.transition ψ)) (φ.stateChart D z) X)
        (fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u) +
      L.coordinateMomentum ψ (ψ.stateChart D z)
        (fderiv ℝ (fderiv ℝ (φ.transition ψ)) (φ.chart (D.configuration z)) X.2.1 u) := by
  let y := φ.stateChart D z
  have hyφ := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hφ)
  have hyψ := (ψ.stateChart D).map_source ((ψ.mem_stateChart_source D z).mpr hψ)
  have hf := (contDiffAt_infty.mp (φ.transition_contDiffAt ψ _ hφ hψ)) 2
  have hT := (Coordinates.transition_differentiableAt (φ.transition ψ) y hf).hasFDerivAt
  have hPφ := ((L.coordinateMomentum_contDiffAt φ hyφ).differentiableAt (by simp)).hasFDerivAt
  have hPψ : DifferentiableAt ℝ (L.coordinateMomentum ψ) (Coordinates.transition (φ.transition ψ) y) := by
    rw [φ.transition_state ψ z hφ hψ]
    exact (L.coordinateMomentum_contDiffAt ψ hyψ).differentiableAt (by simp)
  have hP := hPψ.hasFDerivAt.comp y hT
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fst
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hU := (hdf.comp y hx).clm_apply (hasFDerivAt_const u y)
  have hleft := hPφ.clm_apply (hasFDerivAt_const u y)
  have hright := hP.clm_apply hU
  have hd := hleft.fderiv.symm.trans
    (((L.coordinateMomentum_transition_eventually_eq φ ψ z hφ hψ u).fderiv_eq (𝕜 := ℝ)).trans hright.fderiv)
  have hh := congrArg (fun A => A X) hd
  change L.coordinateMomentum φ y 0 + fderiv ℝ (L.coordinateMomentum φ) y X u =
    L.coordinateMomentum ψ (Coordinates.transition (φ.transition ψ) y)
      (fderiv ℝ (φ.transition ψ) y.2.1 0 + fderiv ℝ (fderiv ℝ (φ.transition ψ)) y.2.1 X.2.1 u) +
      fderiv ℝ (L.coordinateMomentum ψ) (Coordinates.transition (φ.transition ψ) y)
        (fderiv ℝ (Coordinates.transition (φ.transition ψ)) y X)
        (fderiv ℝ (φ.transition ψ) y.2.1 u) at hh
  simp only [map_zero,zero_add] at hh
  rw [φ.transition_state ψ z hφ hψ] at hh
  exact hh.trans (add_comm _ _)

/-- The component Euler–Lagrange equations are the single covector momentum equation. -/
theorem coordinateEulerLagrange_iff_momentum (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target)
    (X : Coordinates.State Q.ModelSpace) :
    (∀ i : Fin Q.dim, fderiv ℝ (L.partialV φ i) y X = L.partialX φ i y) ↔
      fderiv ℝ (L.coordinateMomentum φ) y X = L.coordinateConfigurationPartial φ y := by
  simp only [L.partialV_fderiv φ hy]
  constructor
  · intro h
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    simpa [coordinateConfigurationPartial,partialX] using h i
  · intro h i
    exact congrArg (fun p => p (EuclideanSpace.single i 1)) h

/-- For a state tangent with the correct configuration velocity, the Euler–Lagrange residual transforms as a covector. -/
theorem eulerLagrangeResidual_transition (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (X : TangentSpace Q.evolutionModel z)
    (hq : mfderiv Q.evolutionModel Q.model D.configuration z X = D.velocity z)
    (u : Q.ModelSpace) :
    fderiv ℝ (L.coordinateMomentum φ) (φ.stateChart D z) (φ.stateDerivative z X) u -
        L.coordinateConfigurationPartial φ (φ.stateChart D z) u =
      fderiv ℝ (L.coordinateMomentum ψ) (ψ.stateChart D z) (ψ.stateDerivative z X)
          (fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u) -
        L.coordinateConfigurationPartial ψ (ψ.stateChart D z)
          (fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u) := by
  have hχq : (φ.stateDerivative z X).2.1 = (φ.stateChart D z).2.2 := by
    rw [φ.stateDerivative_configuration z hφ,hq]
    rfl
  have hp := L.coordinateMomentum_fderiv_transition φ ψ z hφ hψ (φ.stateDerivative z X) u
  rw [← φ.stateDerivative_change ψ z X hφ hψ,hχq] at hp
  have hc := L.coordinateConfigurationPartial_transition φ ψ z hφ hψ u
  have hf := (contDiffAt_infty.mp (φ.transition_contDiffAt ψ _ hφ hψ)) 2
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq (φ.stateChart D z).2.2 u
  rw [hsym] at hp
  linarith

/-- The Euler–Lagrange equations transfer between configuration charts on the original overlap. -/
theorem coordinateEulerLagrange_transfer (φ ψ : ConfigurationChart Q) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source)
    (X : TangentSpace Q.evolutionModel z)
    (hq : mfderiv Q.evolutionModel Q.model D.configuration z X = D.velocity z)
    (hE : ∀ i : Fin Q.dim, fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z X) =
      L.partialX φ i (φ.stateChart D z)) :
    ∀ i : Fin Q.dim, fderiv ℝ (L.partialV ψ i) (ψ.stateChart D z) (ψ.stateDerivative z X) =
      L.partialX ψ i (ψ.stateChart D z) := by
  have hyφ := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hφ)
  have hyψ := (ψ.stateChart D).map_source ((ψ.mem_stateChart_source D z).mpr hψ)
  have hP := (L.coordinateEulerLagrange_iff_momentum φ hyφ (φ.stateDerivative z X)).mp hE
  apply (L.coordinateEulerLagrange_iff_momentum ψ hyψ (ψ.stateDerivative z X)).mpr
  apply ContinuousLinearMap.ext
  intro w
  have hd : ψ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
    ⟨ψ.smooth.mdifferentiableOn (by simp),ψ.smooth_symm.mdifferentiableOn (by simp)⟩
  let v := mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model ψ.chart.symm (ψ.chart (D.configuration z)) w
  let u := mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart (D.configuration z) v
  have hu : fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z)) u = w := by
    have hv := φ.transition_velocity ψ (D.configuration z) v hφ hψ
    have hi := congrArg (fun A => A w) (hd.comp_symm_deriv (ψ.chart.map_source hψ))
    rw [ψ.chart.left_inv hψ] at hi
    exact hv.trans hi
  have he := L.eulerLagrangeResidual_transition φ ψ z hφ hψ X hq u
  rw [hP,sub_self,hu] at he
  exact sub_eq_zero.mp he.symm

/-- Regular local Lagrangian fields agree as intrinsic tangent vectors on chart overlaps. -/
theorem regularFieldInChart_eq (hL : L.IsRegular) (φ ψ : ConfigurationChart Q)
    (z : D.Point) (hφ : D.configuration z ∈ φ.chart.source)
    (hψ : D.configuration z ∈ ψ.chart.source) :
    L.regularFieldInChart φ z = L.regularFieldInChart ψ z := by
  have hs := L.regularFieldInChart_secondOrder φ z hφ
  apply (L.secondOrder_eulerLagrange_iff_eq_regularFieldInChart hL ψ z hψ
    (L.regularFieldInChart φ z) hs.1 hs.2).mp
  exact L.coordinateEulerLagrange_transfer φ ψ z hφ hψ (L.regularFieldInChart φ z) hs.2
    (L.regularFieldInChart_eulerLagrange hL φ z hφ)

/-- A configuration chart covering a history suffices to test the intrinsic stationary-action criterion. -/
theorem stationary_iff_eulerLagrange_chart {I : TimeInterval} (γ : AdmissibleHistory D I)
    (φ : ConfigurationChart Q) (hφ : ∀ t, γ.history t ∈ φ.chart.source) :
    L.IsStationary γ ↔ ∀ (t : I.Point) (i : Fin Q.dim),
      I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
        L.partialX φ i (φ.stateChart D (γ.stateHistory t)) := by
  rw [L.stationary_iff_eulerLagrange]
  constructor
  · intro h t i
    exact h φ t (hφ t) i
  · intro h ψ t hψ i
    rw [L.partialV_scalarDeriv_eq_stateDerivative γ ψ t hψ]
    apply L.coordinateEulerLagrange_transfer φ ψ (γ.stateHistory t) (hφ t) hψ
      (γ.stateTangent t) (γ.stateTangent_configuration t)
    intro j
    rw [← L.partialV_scalarDeriv_eq_stateDerivative γ φ t (hφ t)]
    exact h t j

end AOCM.Lagrangian
