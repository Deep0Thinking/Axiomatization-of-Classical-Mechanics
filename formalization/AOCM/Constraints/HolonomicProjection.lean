/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.HolonomicBasic
public import AOCM.Lagrangian.NaturalResidual
public import AOCM.Lagrangian.PullbackCalculus

/-!
# Ambient–intrinsic Levi–Civita acceleration

Pull back the actual kinetic Lagrangian and its momentum through the
embedding. Their coordinate residuals identify the metric-lowered connectors,
and differentiating an embedded C² history gives the original projection
identity. The choice-defined induced metric is retained.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

/-- The embedding expressed in arbitrary compatible configuration charts. -/
def inCharts (φ : ConfigurationChart Q) (ψ : ConfigurationChart M) : Q.ModelSpace → M.ModelSpace :=
  ψ.chart ∘ i.toFun ∘ φ.chart.symm

theorem inCharts_smooth (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (q : Q.Carrier) (hφ : q ∈ φ.chart.source) (hψ : i.toFun q ∈ ψ.chart.source) :
    ContDiffAt ℝ ∞ (i.inCharts φ ψ) (φ.chart q) := by
  have hi := (φ.smooth_symm (φ.chart q) (φ.chart.map_source hφ)).contMDiffAt
    (φ.chart.open_target.mem_nhds (φ.chart.map_source hφ))
  have hf : ContMDiffAt Q.model 𝓘(ℝ,M.ModelSpace) ∞ (ψ.chart ∘ i.toFun)
      (φ.chart.symm (φ.chart q)) := by
    rw [φ.chart.left_inv hφ]
    exact ((ψ.smooth _ hψ).contMDiffAt (ψ.chart.open_source.mem_nhds hψ)).comp q
      (i.embedding.contMDiff q)
  exact (hf.comp _ hi).contDiffAt

/-- The chart derivative represents the actual tangent map of the embedding. -/
theorem inCharts_velocity (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (q : Q.Carrier) (v : Q.Velocity q)
    (hφ : q ∈ φ.chart.source) (hψ : i.toFun q ∈ ψ.chart.source) :
    fderiv ℝ (i.inCharts φ ψ) (φ.chart q)
        (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart q v) =
      mfderiv M.model 𝓘(ℝ,M.ModelSpace) ψ.chart (i.toFun q) (i.differential q v) := by
  have hφd : φ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp),φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hψd := ((ψ.smooth _ hψ).contMDiffAt (ψ.chart.open_source.mem_nhds hψ)).mdifferentiableAt (by simp)
  have hid := i.embedding.contMDiff.mdifferentiable (by simp) q
  have hcomp : MDifferentiableAt Q.model 𝓘(ℝ,M.ModelSpace) (ψ.chart ∘ i.toFun)
      (φ.chart.symm (φ.chart q)) := by
    rw [φ.chart.left_inv hφ]
    exact hψd.comp q hid
  have hc := mfderiv_comp (φ.chart q) hcomp
    (hφd.mdifferentiableAt_symm (φ.chart.map_source hφ))
  rw [φ.chart.left_inv hφ, mfderiv_comp q hψd hid] at hc
  have hi := congrArg (fun A => A v) (hφd.symm_comp_deriv hφ)
  have hnorm : mfderiv 𝓘(ℝ,Q.ModelSpace) 𝓘(ℝ,M.ModelSpace) (i.inCharts φ ψ)
      (φ.chart q) = fderiv ℝ (i.inCharts φ ψ) (φ.chart q) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← hnorm]
  change mfderiv 𝓘(ℝ,Q.ModelSpace) 𝓘(ℝ,M.ModelSpace) ((ψ.chart ∘ i.toFun) ∘ φ.chart.symm)
    (φ.chart q) (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart q v) = _
  rw [hc]
  change mfderiv M.model 𝓘(ℝ,M.ModelSpace) ψ.chart (i.toFun q)
    (i.differential q ((mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart q))
      (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart q v))) = _
  rw [show (mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart q))
      (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart q v) = v from hi]

/-- The admitted-state lift on the full domains. -/
def fullStateMap (z : (Examples.fullDomain Q).Point) : (Examples.fullDomain M).Point :=
  ⟨i.stateMap z.val, Set.mem_univ _⟩

theorem fullStateMap_smooth : ContMDiff Q.evolutionModel M.evolutionModel ∞ i.fullStateMap := by
  have h : ContMDiff Q.evolutionModel M.evolutionModel ∞
      (fun z : (Examples.fullDomain Q).Point => i.stateMap z.val) :=
    (contMDiff_fst.prodMk
      ((i.embedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp contMDiff_snd)).comp
        contMDiff_subtype_val
  intro z
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ z).mp (h z)

theorem inCharts_state (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (z : (Examples.fullDomain Q).Point)
    (hφ : z.val.2.proj ∈ φ.chart.source) (hψ : i.toFun z.val.2.proj ∈ ψ.chart.source) :
    Coordinates.tangentLift (i.inCharts φ ψ) (φ.stateChart (Examples.fullDomain Q) z) =
      ψ.stateChart (Examples.fullDomain M) (i.fullStateMap z) := by
  rw [φ.stateChart_apply, ψ.stateChart_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact congrArg (ψ.chart ∘ i.toFun) (φ.chart.left_inv hφ)
    · exact i.inCharts_velocity φ ψ _ _ hφ hψ

end AOCM.HolonomicConstraint

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M) (h : MassMetric M)

theorem kineticLagrangian_pullback (z : (Examples.fullDomain Q).Point) :
    (i.inducedMetric h).kineticLagrangian z = h.kineticLagrangian (i.fullStateMap z) := by
  rw [MassMetric.kineticLagrangian_apply, MassMetric.kineticLagrangian_apply, i.inducedMetric_apply]
  rfl

theorem kineticMomentum_inCharts (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (z : (Examples.fullDomain Q).Point)
    (hφ : z.val.2.proj ∈ φ.chart.source) (hψ : i.toFun z.val.2.proj ∈ ψ.chart.source)
    (u : Q.ModelSpace) :
    (i.inducedMetric h).kineticLagrangian.coordinateMomentum φ (φ.stateChart (Examples.fullDomain Q) z) u =
      h.kineticLagrangian.coordinateMomentum ψ (ψ.stateChart (Examples.fullDomain M) (i.fullStateMap z))
        (fderiv ℝ (i.inCharts φ ψ) (φ.chart z.val.2.proj) u) := by
  have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp),φ.smooth_symm.mdifferentiableOn (by simp)⟩
  let v := mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart z.val.2.proj) u
  have hi := congrArg (fun A => A u) (hd.comp_symm_deriv (φ.chart.map_source hφ))
  rw [φ.chart.left_inv hφ] at hi
  have hv := i.inCharts_velocity φ ψ z.val.2.proj v hφ hψ
  change fderiv ℝ (i.inCharts φ ψ) (φ.chart z.val.2.proj)
    (mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart z.val.2.proj v) = _ at hv
  rw [show mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart z.val.2.proj v = u from hi] at hv
  rw [(i.inducedMetric h).kineticLagrangian.coordinateMomentum_apply φ z hφ]
  change ((i.inducedMetric h).naturalLagrangian (ContMDiffMap.const (0 : ℝ)) (Examples.fullDomain Q)).momentum z v = _
  rw [MassMetric.natural_momentum]
  change (i.inducedMetric h).form z.val.2.proj z.val.2.snd v = _
  rw [i.inducedMetric_apply, hv]
  have hp := congrArg (fun p => p (i.differential z.val.2.proj v))
    (h.kineticLagrangian.momentum_coordinate ψ (i.fullStateMap z) hψ)
  change (h.naturalLagrangian (ContMDiffMap.const (0 : ℝ)) (Examples.fullDomain M)).momentum
    (i.fullStateMap z) (i.differential z.val.2.proj v) = _ at hp
  rw [MassMetric.natural_momentum] at hp
  exact hp

end AOCM.HolonomicConstraint

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

theorem inCharts_stateDerivative (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (z : (Examples.fullDomain Q).Point) (W : TangentSpace Q.evolutionModel z)
    (hφ : z.val.2.proj ∈ φ.chart.source) (hψ : i.toFun z.val.2.proj ∈ ψ.chart.source) :
    ψ.stateDerivative (i.fullStateMap z)
        (mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap z W) =
      fderiv ℝ (Coordinates.tangentLift (i.inCharts φ ψ)) (φ.stateChart (Examples.fullDomain Q) z)
        (φ.stateDerivative z W) := by
  have hs := (φ.mem_stateChart_source (Examples.fullDomain Q) z).mpr hφ
  have he : (ψ.stateChart (Examples.fullDomain M)) ∘ i.fullStateMap =ᶠ[𝓝 z]
      Coordinates.tangentLift (i.inCharts φ ψ) ∘ φ.stateChart (Examples.fullDomain Q) := by
    have hbase := i.embedding.contMDiff.comp (Examples.fullDomain Q).configuration_smooth
    filter_upwards [(φ.stateChart (Examples.fullDomain Q)).open_source.mem_nhds hs,
      hbase.continuous.continuousAt.preimage_mem_nhds (ψ.chart.open_source.mem_nhds hψ)] with w hwφ hwψ
    exact (i.inCharts_state φ ψ w ((φ.mem_stateChart_source _ w).mp hwφ) hwψ).symm
  have hf := (contDiffAt_infty.mp (i.inCharts_smooth φ ψ z.val.2.proj hφ hψ)) 2
  have hT := (Coordinates.tangentLift_hasFDerivAt (i.inCharts φ ψ)
    (φ.stateChart (Examples.fullDomain Q) z) hf).differentiableAt.mdifferentiableAt
  have hd := he.mfderiv_eq (I := Q.evolutionModel) (I' := 𝓘(ℝ,Coordinates.State M.ModelSpace))
  rw [mfderiv_comp z ((ψ.stateChart_contMDiffAt (i.fullStateMap z) hψ).mdifferentiableAt (by simp))
      (i.fullStateMap_smooth.mdifferentiable (by simp) z),
    mfderiv_comp z hT ((φ.stateChart_contMDiffAt z hφ).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at hd
  exact congrArg (fun A => A W) hd

/-- A common coordinate neighborhood supports both the scalar and momentum pullback identities. -/
theorem kinetic_inCharts_eventually (h : MassMetric M)
    (φ : ConfigurationChart Q) (ψ : ConfigurationChart M)
    (z : (Examples.fullDomain Q).Point)
    (hφ : z.val.2.proj ∈ φ.chart.source) (hψ : i.toFun z.val.2.proj ∈ ψ.chart.source) :
    ∀ᶠ y in 𝓝 (φ.stateChart (Examples.fullDomain Q) z),
      (i.inducedMetric h).kineticLagrangian.inChart φ y =
        h.kineticLagrangian.inChart ψ (Coordinates.tangentLift (i.inCharts φ ψ) y) ∧
      ∀ u, (i.inducedMetric h).kineticLagrangian.coordinateMomentum φ y u =
        h.kineticLagrangian.coordinateMomentum ψ (Coordinates.tangentLift (i.inCharts φ ψ) y)
          (fderiv ℝ (i.inCharts φ ψ) y.2.1 u) := by
  have hs := (φ.mem_stateChart_source (Examples.fullDomain Q) z).mpr hφ
  have hy := (φ.stateChart (Examples.fullDomain Q)).map_source hs
  have hc := i.fullStateMap_smooth.continuous.continuousAt.comp
    ((φ.stateChart (Examples.fullDomain Q)).continuousAt_symm hy)
  have hsource : i.fullStateMap ((φ.stateChart (Examples.fullDomain Q)).symm
      (φ.stateChart (Examples.fullDomain Q) z)) ∈ (ψ.stateChart (Examples.fullDomain M)).source := by
    rw [(φ.stateChart (Examples.fullDomain Q)).left_inv hs]
    exact (ψ.mem_stateChart_source _ (i.fullStateMap z)).mpr hψ
  filter_upwards [(φ.stateChart (Examples.fullDomain Q)).open_target.mem_nhds hy,
    hc.preimage_mem_nhds ((ψ.stateChart (Examples.fullDomain M)).open_source.mem_nhds hsource)] with y hy hψy
  let w := (φ.stateChart (Examples.fullDomain Q)).symm y
  have hwφ := (φ.mem_stateChart_source _ w).mp ((φ.stateChart (Examples.fullDomain Q)).map_target hy)
  have hwψ := (ψ.mem_stateChart_source _ (i.fullStateMap w)).mp hψy
  have ht := i.inCharts_state φ ψ w hwφ hwψ
  rw [(φ.stateChart (Examples.fullDomain Q)).right_inv hy] at ht
  constructor
  · rw [ht, h.kineticLagrangian.inChart_at ψ (i.fullStateMap w) hwψ]
    change (i.inducedMetric h).kineticLagrangian w = _
    exact i.kineticLagrangian_pullback h w
  · intro u
    have hp := i.kineticMomentum_inCharts h φ ψ w hwφ hwψ u
    have hq := congrArg (fun s => s.2.1) ((φ.stateChart (Examples.fullDomain Q)).right_inv hy)
    rw [(φ.stateChart (Examples.fullDomain Q)).right_inv hy] at hp
    rw [ht]
    change φ.chart w.val.2.proj = y.2.1 at hq
    rw [← hq]
    exact hp

end AOCM.HolonomicConstraint

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

theorem fullStateMap_configurationDerivative (z : (Examples.fullDomain Q).Point)
    (W : TangentSpace Q.evolutionModel z) :
    mfderiv M.evolutionModel M.model (Examples.fullDomain M).configuration (i.fullStateMap z)
        (mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap z W) =
      i.differential z.val.2.proj
        (mfderiv Q.evolutionModel Q.model (Examples.fullDomain Q).configuration z W) := by
  have he : (Examples.fullDomain M).configuration ∘ i.fullStateMap =
      i.toFun ∘ (Examples.fullDomain Q).configuration := rfl
  have hd := congrArg (fun f => mfderiv Q.evolutionModel M.model f z W) he
  rw [mfderiv_comp_apply z ((Examples.fullDomain M).configuration_smooth.mdifferentiable (by simp) _)
      (i.fullStateMap_smooth.mdifferentiable (by simp) z),
    mfderiv_comp_apply z (i.embedding.contMDiff.mdifferentiable (by simp) _)
      ((Examples.fullDomain Q).configuration_smooth.mdifferentiable (by simp) z)] at hd
  exact hd

/-- The metric-lowered ambient connector pulls back to the intrinsic connector. -/
theorem induced_connector (h : MassMetric M) (z : (Examples.fullDomain Q).Point)
    (W : TangentSpace Q.evolutionModel z)
    (hW : mfderiv Q.evolutionModel Q.model (Examples.fullDomain Q).configuration z W = z.val.2.snd)
    (v : Q.Velocity z.val.2.proj) :
    h.form (i.toFun z.val.2.proj)
        (h.leviCivita.connector (i.fullStateMap z)
          (mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap z W))
        (i.differential z.val.2.proj v) =
      (i.inducedMetric h).form z.val.2.proj ((i.inducedMetric h).leviCivita.connector z W) v := by
  let φ := ConfigurationChart.centeredAt z.val.2.proj
  let ψ := ConfigurationChart.centeredAt (i.toFun z.val.2.proj)
  have hφ : z.val.2.proj ∈ φ.chart.source := mem_chart_source _ _
  have hψ : i.toFun z.val.2.proj ∈ ψ.chart.source := mem_chart_source _ _
  let K := (i.inducedMetric h).kineticLagrangian
  let L := h.kineticLagrangian
  let y := φ.stateChart (Examples.fullDomain Q) z
  let X := φ.stateDerivative z W
  let u := mfderiv Q.model 𝓘(ℝ,Q.ModelSpace) φ.chart z.val.2.proj v
  let W' := mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap z W
  have hW' : mfderiv M.evolutionModel M.model (Examples.fullDomain M).configuration
      (i.fullStateMap z) W' = (i.fullStateMap z).val.2.snd := by
    rw [i.fullStateMap_configurationDerivative z W, hW]
    rfl
  have hy := (φ.stateChart (Examples.fullDomain Q)).map_source ((φ.mem_stateChart_source _ z).mpr hφ)
  have hy' := (ψ.stateChart (Examples.fullDomain M)).map_source
    ((ψ.mem_stateChart_source _ (i.fullStateMap z)).mpr hψ)
  have hf := (contDiffAt_infty.mp (i.inCharts_smooth φ ψ z.val.2.proj hφ hψ)) 2
  have hl : DifferentiableAt ℝ (L.inChart ψ) (Coordinates.tangentLift (i.inCharts φ ψ) y) := by
    rw [i.inCharts_state φ ψ z hφ hψ]
    exact (L.inChart_contDiffAt ψ hy').differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (L.coordinateMomentum ψ) (Coordinates.tangentLift (i.inCharts φ ψ) y) := by
    rw [i.inCharts_state φ ψ z hφ hψ]
    exact (L.coordinateMomentum_contDiffAt ψ hy').differentiableAt (by simp)
  have he := i.kinetic_inCharts_eventually h φ ψ z hφ hψ
  have hx : X.2.1 = y.2.2 := by
    rw [φ.stateDerivative_configuration z hφ, hW]
    rfl
  have hres := Coordinates.residual_tangentLift (i.inCharts φ ψ) (K.inChart φ) (L.inChart ψ)
    (K.coordinateMomentum φ) (L.coordinateMomentum ψ) y X u hf hl
    ((K.coordinateMomentum_contDiffAt φ hy).differentiableAt (by simp)) hr
    (he.mono (fun _ ht => ht.1)) (he.mono (fun _ ht => ht.2 u)) (fun _ => rfl) hx
  rw [i.inCharts_state φ ψ z hφ hψ,
    ← i.inCharts_stateDerivative φ ψ z W hφ hψ] at hres
  have hQ := (i.inducedMetric h).kinetic_residual_tangent φ z hφ W hW u
  have hM := h.kinetic_residual_tangent ψ (i.fullStateMap z) hψ W' hW'
    (fderiv ℝ (i.inCharts φ ψ) (φ.chart z.val.2.proj) u)
  have hdφ : φ.chart.MDifferentiable Q.model 𝓘(ℝ,Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp),φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hdψ : ψ.chart.MDifferentiable M.model 𝓘(ℝ,M.ModelSpace) :=
    ⟨ψ.smooth.mdifferentiableOn (by simp),ψ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hv := congrArg (fun A => A v) (hdφ.symm_comp_deriv hφ)
  have hv' := congrArg (fun A => A (i.differential z.val.2.proj v)) (hdψ.symm_comp_deriv hψ)
  rw [show mfderiv 𝓘(ℝ,Q.ModelSpace) Q.model φ.chart.symm (φ.chart z.val.2.proj) u = v from hv] at hQ
  have hvinverse : mfderiv 𝓘(ℝ,M.ModelSpace) M.model ψ.chart.symm
      (ψ.chart (i.fullStateMap z).val.2.proj)
      (fderiv ℝ (i.inCharts φ ψ) (φ.chart z.val.2.proj) u) = i.differential z.val.2.proj v := by
    rw [i.inCharts_velocity φ ψ z.val.2.proj v hφ hψ]
    exact hv'
  rw [hvinverse] at hM
  exact hM.symm.trans (hres.symm.trans hQ)

theorem mapHistory_velocity {I : TimeInterval} (γ : ConfigurationHistory Q I) (t : I.Point) :
    (i.mapHistory γ).velocity t = i.differential (γ t) (γ.velocity t) := by
  exact mfderiv_comp_apply t (i.embedding.contMDiff.mdifferentiable (by simp) _)
    (γ.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)

/-- The induced Levi–Civita acceleration identity for arbitrary C² histories. -/
theorem induced_acceleration (h : MassMetric M) {I : TimeInterval}
    (γ : ConfigurationHistory Q I) (t : I.Point) (w : Q.Velocity (γ t)) :
    h.form (i.toFun (γ t)) (h.leviCivita.acceleration (i.mapHistory γ) t) (i.differential (γ t) w) =
      (i.inducedMetric h).form (γ t) ((i.inducedMetric h).leviCivita.acceleration γ t) w := by
  let γQ : AdmissibleHistory (Examples.fullDomain Q) I := ⟨γ, fun _ => Set.mem_univ _⟩
  let γM : AdmissibleHistory (Examples.fullDomain M) I := ⟨i.mapHistory γ, fun _ => Set.mem_univ _⟩
  have he : i.fullStateMap ∘ γQ.stateHistory = γM.stateHistory := by
    funext s
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (⟨i.toFun (γ s), i.differential (γ s) (γ.velocity s)⟩ : M.KinematicState) =
        ⟨i.toFun (γ s), (i.mapHistory γ).velocity s⟩
      rw [i.mapHistory_velocity]
  have hz : i.fullStateMap (γQ.stateHistory t) = γM.stateHistory t := congrFun he t
  have hd := mfderiv_comp_apply t (i.fullStateMap_smooth.mdifferentiable (by simp) (γQ.stateHistory t))
    (γQ.stateHistory_contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
  rw [he] at hd
  change γM.stateTangent t = mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap
    (γQ.stateHistory t) (γQ.stateTangent t) at hd
  have hp := i.induced_connector h (γQ.stateHistory t) (γQ.stateTangent t)
    (γQ.stateTangent_configuration t) w
  change h.form (i.toFun (γ t))
    (h.leviCivita.connector (i.fullStateMap (γQ.stateHistory t))
      (mfderiv Q.evolutionModel M.evolutionModel i.fullStateMap (γQ.stateHistory t) (γQ.stateTangent t)))
    (i.differential (γ t) w) = _ at hp
  rw [← hd, hz, h.leviCivita.connector_stateTangent γM t,
    (i.inducedMetric h).leviCivita.connector_stateTangent γQ t] at hp
  exact hp

end AOCM.HolonomicConstraint
