/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Forced

/-!
# Noether momentum for time-preserving configuration symmetries

The momentum paired with a configuration vector field has a rate determined by
the infinitesimal variation of the Lagrangian and the applied force. Vanishing
variation therefore gives conservation along stationary histories. Neither a
regular velocity Hessian nor a global symmetry flow is required.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

-- Tangent and cotangent fibers retain their configuration base points.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- The coordinate components of a configuration vector field. -/
def vectorFieldInChart (Y : VectorField Q) (x : Q.ModelSpace) : Q.ModelSpace :=
  (φ.kinematicChart ⟨φ.chart.symm x, Y (φ.chart.symm x)⟩).2

/-- On the chart source, these components are the actual chart differential. -/
theorem vectorFieldInChart_at (Y : VectorField Q) (q : Q.Carrier)
    (hq : q ∈ φ.chart.source) :
    φ.vectorFieldInChart Y (φ.chart q) =
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart q (Y q) := by
  change (fun r => mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart r (Y r))
    (φ.chart.symm (φ.chart q)) = _
  exact congrArg (fun r => mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart r (Y r))
    (φ.chart.left_inv hq)

/-- A C¹ tangent section has C¹ coordinate components on every chart target. -/
theorem vectorFieldInChart_contDiffAt (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (x : Q.ModelSpace) (hx : x ∈ φ.chart.target) :
    ContDiffAt ℝ 1 (φ.vectorFieldInChart Y) x := by
  have hq := φ.chart.map_target hx
  have hy : (⟨φ.chart.symm x, Y (φ.chart.symm x)⟩ : Q.KinematicState) ∈
      φ.kinematicChart.source := by
    simpa only [kinematicChart_source, Set.mem_preimage] using hq
  have hk : ContMDiffAt Q.model.tangent 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) 1
      φ.kinematicChart ⟨φ.chart.symm x, Y (φ.chart.symm x)⟩ :=
    ((φ.kinematicChart_smooth _ hy).contMDiffAt
      (φ.kinematicChart.open_source.mem_nhds hy)).of_le (by simp)
  have hi : ContMDiffAt 𝓘(ℝ, Q.ModelSpace) Q.model 1 φ.chart.symm x :=
    ((φ.smooth_symm x hx).contMDiffAt
      (φ.chart.open_target.mem_nhds hx)).of_le (by simp)
  have hc : ContMDiffAt Q.model 𝓘(ℝ, Q.ModelSpace × Q.ModelSpace) 1
      (fun q => φ.kinematicChart ⟨q, Y q⟩) (φ.chart.symm x) :=
    hk.comp (φ.chart.symm x) (hY (φ.chart.symm x))
  exact (hc.comp x hi).contDiffAt.snd

end AOCM.ConfigurationChart

namespace AOCM.Lagrangian

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The momentum conjugate to a configuration vector field. -/
def noetherMomentum (Y : VectorField Q) (z : D.Point) : ℝ :=
  L.momentum z (Y (D.configuration z))

/-- The infinitesimal Lagrangian variation induced by a time-preserving point field. -/
def noetherVariation (Y : VectorField Q) (φ : ConfigurationChart Q) (z : D.Point) : ℝ :=
  let x := φ.stateChart D z
  fderiv ℝ (L.inChart φ) x
    (0, (φ.vectorFieldInChart Y x.2.1,
      fderiv ℝ (φ.vectorFieldInChart Y) x.2.1 x.2.2))

/-- Infinitesimal invariance under a time-preserving configuration field in every valid chart. -/
def IsNoetherSymmetry (Y : VectorField Q) : Prop :=
  ∀ (φ : ConfigurationChart Q) (z : D.Point), D.configuration z ∈ φ.chart.source →
    L.noetherVariation Y φ z = 0

/-- Noether momentum is C¹ for a C¹ configuration field. -/
theorem noetherMomentum_contMDiff (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState))) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 (L.noetherMomentum Y) := by
  intro z
  have hF : ContMDiffAt Q.evolutionModel Q.cotangentModel 1
      (fun y => (⟨D.configuration y, L.momentum y⟩ : Q.CotangentBundle)) z :=
    (L.momentum_smooth.of_le (by simp)) z
  have hV := (hY.comp (D.configuration_smooth.of_le (by simp))) z
  have h : ContMDiffAt Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) 1
      (fun y => (⟨D.configuration y, L.noetherMomentum Y y⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) z :=
    hF.clm_bundle_apply hV
  convert! (Bundle.contMDiffAt_totalSpace.mp h).2 using 1

/-- The intrinsic charge is the coordinate momentum paired with the coordinate generator. -/
theorem noetherMomentum_inChart (Y : VectorField Q) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    L.noetherMomentum Y z = L.coordinateMomentum φ (φ.stateChart D z)
      (φ.vectorFieldInChart Y (φ.stateChart D z).2.1) := by
  rw [noetherMomentum, L.momentum_coordinate φ z hz]
  change _ = L.coordinateMomentum φ (φ.stateChart D z)
    (φ.vectorFieldInChart Y (φ.chart (D.configuration z)))
  rw [φ.vectorFieldInChart_at Y _ hz]
  rfl

/-- Euler–Lagrange dynamics gives the Noether momentum balance in any valid chart. -/
theorem noether_balance (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (F : GeneralizedForceLaw D) {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.SatisfiesForcedEulerLagrange F γ) (φ : ConfigurationChart Q)
    (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) :
    I.scalarDeriv (L.noetherMomentum Y ∘ γ.stateHistory) t =
      L.noetherVariation Y φ (γ.stateHistory t) +
        F.toFun (γ.stateHistory t) (Y (D.configuration (γ.stateHistory t))) := by
  let Z : ℝ → Coordinates.State Q.ModelSpace :=
    fun s => φ.stateChart D (I.extend γ.stateHistory s)
  let P : ℝ → Q.ModelSpace →L[ℝ] ℝ := fun s => L.coordinateMomentum φ (Z s)
  let ξ := φ.vectorFieldInChart Y
  let J : ℝ → ℝ := fun s => P s (ξ (Z s).2.1)
  have hZ : ContDiffAt ℝ 1 Z t := stateHistory_inChart_contDiffAt φ γ t.property
    (by simpa only [I.extend_apply] using hφ)
  have hz : Z t ∈ (φ.stateChart D).target := by
    simpa only [Z, I.extend_apply] using (φ.stateChart D).map_source
      ((φ.mem_stateChart_source D (γ.stateHistory t)).mpr hφ)
  have hP : ContDiffAt ℝ 1 P t :=
    ((L.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t : ℝ) hZ
  have hξ : ContDiffAt ℝ 1 ξ (Z t).2.1 := by
    apply φ.vectorFieldInChart_contDiffAt Y hY
    simpa only [Z, I.extend_apply, ConfigurationChart.stateChart_apply,
      AdmissibleHistory.stateHistory_configuration] using
      φ.chart.map_source hφ
  have hZ' := (hZ.differentiableAt (by norm_num)).hasDerivAt
  have hP' := (hP.differentiableAt (by norm_num)).hasDerivAt
  have hξ' := (hξ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) hZ'.snd.fst
  have hv : (deriv Z t).2.1 = (Z t).2.2 := by
    simpa only [Z, I.extend_apply] using
      (φ.extendedStateHistory_deriv_components γ t hφ).2
  rw [hv] at hξ'
  have hrate : deriv P t (ξ (Z t).2.1) =
      fderiv ℝ (L.inChart φ) (Z t) (0, (ξ (Z t).2.1, 0)) +
        F.inChart φ (γ.stateHistory t) (ξ (Z t).2.1) := by
    simpa only [Z, I.extend_apply] using
      L.coordinateMomentum_forced_history_rate F γ hγ φ t hφ (ξ (Z t).2.1)
  have hforce : F.inChart φ (γ.stateHistory t) (ξ (Z t).2.1) =
      F.toFun (γ.stateHistory t) (Y (D.configuration (γ.stateHistory t))) := by
    have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
      ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
    have hi := congrArg (fun A => A (Y (D.configuration (γ.stateHistory t))))
      (hd.symm_comp_deriv (show D.configuration (γ.stateHistory t) ∈ φ.chart.source from hφ))
    simp only [Z, I.extend_apply, ConfigurationChart.stateChart_apply, ξ,
      GeneralizedForceLaw.inChart,
      ContinuousLinearMap.comp_apply]
    rw [φ.vectorFieldInChart_at Y (D.configuration (γ.stateHistory t)) (by exact hφ)]
    exact congrArg (F.toFun (γ.stateHistory t)) hi
  have hJ : HasDerivAt J (L.noetherVariation Y φ (γ.stateHistory t) +
      F.toFun (γ.stateHistory t) (Y (D.configuration (γ.stateHistory t)))) t := by
    convert! hP'.clm_apply hξ' using 1
    simp only [Function.comp_apply]
    rw [hrate, hforce]
    change fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t))
      (0, (ξ (φ.stateChart D (γ.stateHistory t)).2.1,
        fderiv ℝ ξ (φ.stateChart D (γ.stateHistory t)).2.1
          (φ.stateChart D (γ.stateHistory t)).2.2)) + _ = _
    simp only [Z, I.extend_apply, P, Lagrangian.coordinateMomentum,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    let x := φ.stateChart D (γ.stateHistory t)
    let u := ξ x.2.1
    let w := fderiv ℝ ξ x.2.1 x.2.2
    have hsplit : ((0 : ℝ), (u, w)) = (0, (u, 0)) + (0, (0, w)) := by simp
    change fderiv ℝ (L.inChart φ) x (0, (u, w)) + _ = _
    rw [hsplit, map_add]
    ring
  have heq : (L.noetherMomentum Y ∘ γ.stateHistory) =ᶠ[𝓝 t]
      (fun s : I.Point => J s) := by
    filter_upwards [γ.history.contMDiff.continuous.continuousAt
      (φ.chart.open_source.mem_nhds hφ)] with s hs
    simpa only [J, P, Z, ξ, I.extend_apply, Function.comp_def] using
      L.noetherMomentum_inChart Y φ (γ.stateHistory s) hs
  rw [I.scalarDeriv_congr heq]
  have hscalar := hJ.hasFDerivAt.hasMFDerivAt.comp t (I.hasMFDerivAt_val t)
  convert! congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hscalar.mfderiv using 1
  change _ = (1 : ℝ) * _
  exact (one_mul _).symm

/-- An infinitesimal symmetry gives the applied-force balance for its momentum. -/
theorem noether_forced_balance (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (hSym : L.IsNoetherSymmetry Y) (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : L.SatisfiesForcedEulerLagrange F γ) (t : I.Point) :
    I.scalarDeriv (L.noetherMomentum Y ∘ γ.stateHistory) t =
      F.toFun (γ.stateHistory t) (Y (D.configuration (γ.stateHistory t))) := by
  let φ := ConfigurationChart.centeredAt (γ.history t)
  have hφ : γ.history t ∈ φ.chart.source := mem_chart_source _ _
  rw [L.noether_balance Y hY F γ hγ φ t hφ,
    hSym φ (γ.stateHistory t) hφ, zero_add]

/-- Noether momentum is constant on a chart-contained stationary history. -/
theorem noether_momentum_constant_inChart (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : L.IsStationary γ)
    (φ : ConfigurationChart Q) (hchart : ∀ t, γ.history t ∈ φ.chart.source)
    (hSym : ∀ z : D.Point, D.configuration z ∈ φ.chart.source →
      L.noetherVariation Y φ z = 0) :
    ∀ s t : I.Point, L.noetherMomentum Y (γ.stateHistory s) =
      L.noetherMomentum Y (γ.stateHistory t) := by
  apply (I.scalarDeriv_zero_iff_constant _
    ((L.noetherMomentum_contMDiff Y hY).comp γ.stateHistory_contMDiff)).mp
  intro t
  have hforced := (L.forcedEulerLagrange_zero γ).mpr (L.eulerLagrange_of_stationary γ hγ)
  rw [L.noether_balance Y hY (GeneralizedForceLaw.zero D) γ hforced φ t (hchart t),
    hSym (γ.stateHistory t) (hchart t), GeneralizedForceLaw.zero_apply, zero_apply,
    add_zero]

/-- Noether's first theorem for time-preserving infinitesimal configuration symmetries. -/
theorem noether_momentum_constant (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (hSym : L.IsNoetherSymmetry Y) {I : TimeInterval}
    (γ : AdmissibleHistory D I) (hγ : L.IsStationary γ) :
    ∀ s t : I.Point, L.noetherMomentum Y (γ.stateHistory s) =
      L.noetherMomentum Y (γ.stateHistory t) := by
  apply (I.scalarDeriv_zero_iff_constant _
    ((L.noetherMomentum_contMDiff Y hY).comp γ.stateHistory_contMDiff)).mp
  intro t
  have hforced := (L.forcedEulerLagrange_zero γ).mpr (L.eulerLagrange_of_stationary γ hγ)
  simpa only [GeneralizedForceLaw.zero_apply, zero_apply] using
    L.noether_forced_balance Y hY hSym (GeneralizedForceLaw.zero D) γ hforced t

end AOCM.Lagrangian
