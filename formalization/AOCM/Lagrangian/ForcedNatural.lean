/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.ForcedCriterion
public import AOCM.Lagrangian.PotentialForces

/-!
# Forced natural mechanics on open potential domains

The actual Euler–Lagrange residual is metric-lowered covariant acceleration
plus the configuration differential of the potential. This identifies forced
variational equations with the already constructed C¹ force model, for arbitrary
admitted histories and without assuming that a history is already a motion.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Tangent and cotangent fibers are retained through the coordinate calculation.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} {B : PotentialDomain Q} {D : EvolutionDomain Q}
  (g : MassMetric Q) (U : SmoothPotentialOn B) (hD : B.Covers D)

/-- The natural momentum derivative identity for every compatible state tangent. -/
theorem naturalOn_partialV_tangent (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (φ : ConfigurationChart Q) (z : D.Point) (W : TangentSpace Q.evolutionModel z)
    (hW : mfderiv Q.evolutionModel Q.model D.configuration z W = D.velocity z)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    fderiv ℝ ((g.naturalLagrangianOn U hD).partialV φ i) (φ.stateChart D z)
      (φ.stateDerivative z W) =
      g.form (D.configuration z) (conn.connector z W) (φ.coordinateVector i (D.configuration z)) +
      g.form (D.configuration z) (D.velocity z)
        (conn.cov (φ.coordinateVector i) (D.configuration z) (D.velocity z)) := by
  let L := g.naturalLagrangianOn U hD
  have hs := (φ.mem_stateChart_source D z).mpr hz
  have hP := ((L.partialV_contDiffAt φ ((φ.stateChart D).map_source hs) i).differentiableAt
    (by simp)).mdifferentiableAt
  have hφ := (φ.stateChart_contMDiffAt z hz).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply z hP hφ W
  rw [mfderiv_eq_fderiv] at hd
  change D.scalarRate (L.partialV φ i ∘ (φ.stateChart D)) z W =
    fderiv ℝ (L.partialV φ i) (φ.stateChart D z) (φ.stateDerivative z W) at hd
  rw [← hd]
  have heq : L.partialV φ i ∘ (φ.stateChart D) =ᶠ[𝓝 z]
      (fun y => g.form (D.configuration y) (D.velocity y) (φ.coordinateVector i (D.configuration y))) := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (φ.chart.open_source.mem_nhds hz)] with y hy
    exact g.naturalOn_partialV_at U hD φ y hy i
  rw [D.scalarRate_congr W heq]
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have he : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hE := ((φ.coordinateVector_smooth i (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  have hv := D.velocity_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z
  have hEV := hE.comp z (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z)
  rw [g.compatible_pairing_rate conn hc e b D.velocity
    (fun y => φ.coordinateVector i (D.configuration y)) z W he hv hEV,
    conn.localStateDerivative_restriction e b (φ.coordinateVector i) z W he
      (hE.mdifferentiableAt (by norm_num)), hW]
  rfl

/-- The forced natural Euler–Lagrange equations are exactly the covariant
Newton equations with conservative and external forces, on the same domain. -/
theorem naturalOn_forced_iff_Newton (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalLagrangianOn U hD).SatisfiesForcedEulerLagrange F γ ↔
      ∀ t, g.flat (γ.history t) (g.leviCivita.acceleration γ.history t) =
        (U.forceWithResidual hD F).toFun (γ.stateHistory t) := by
  let L := g.naturalLagrangianOn U hD
  have hres (φ : ConfigurationChart Q) (t : I.Point)
      (ht : γ.history t ∈ φ.chart.source) (i : Fin Q.dim) :
      I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t -
        L.partialX φ i (φ.stateChart D (γ.stateHistory t)) =
          g.form (γ.history t) (g.leviCivita.acceleration γ.history t)
            (φ.coordinateVector i (γ.history t)) +
          U.configurationDifferential t.val (γ.history t)
            (φ.coordinateVector i (γ.history t)) := by
    rw [L.partialV_scalarDeriv_eq_stateDerivative γ φ t ht]
    rw [g.naturalOn_partialV_tangent U hD g.leviCivita g.leviCivita_compatible
      φ (γ.stateHistory t) (γ.stateTangent t) (γ.stateTangent_configuration t) ht i,
      g.naturalOn_partialX_at U hD g.leviCivita g.leviCivita_compatible φ (γ.stateHistory t) ht i,
      g.leviCivita.connector_stateTangent γ t]
    ring_nf
    rfl
  constructor
  · intro h t
    let φ := ConfigurationChart.centeredAt (γ.history t)
    have ht : γ.history t ∈ φ.chart.source := mem_chart_source _ _
    apply ContinuousLinearMap.ext
    intro w
    rw [φ.coordinateVector_expansion (γ.history t) ht w]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have he := h φ t ht i
    have hr := hres φ t ht i
    change g.form (γ.history t) (g.leviCivita.acceleration γ.history t)
      (φ.coordinateVector i (γ.history t)) =
        -U.configurationDifferential t.val (γ.history t)
          (φ.coordinateVector i (γ.history t)) +
        F.toFun (γ.stateHistory t) (φ.coordinateVector i (γ.history t))
    linarith
  · intro h φ t ht i
    have he := congrArg (fun p => p (φ.coordinateVector i (γ.history t))) (h t)
    change g.form (γ.history t) (g.leviCivita.acceleration γ.history t)
      (φ.coordinateVector i (γ.history t)) =
        -U.configurationDifferential t.val (γ.history t)
          (φ.coordinateVector i (γ.history t)) +
        F.toFun (γ.stateHistory t) (φ.coordinateVector i (γ.history t)) at he
    have hr := hres φ t ht i
    change I.scalarDeriv _ t = L.partialX φ i _ + _
    linarith

/-- Forced Euler–Lagrange motion is motion of the existing natural force model. -/
theorem naturalOn_forced_iff_motion (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalLagrangianOn U hD).SatisfiesForcedEulerLagrange F γ ↔
      γ.IsMotion (U.newtonianModel hD F g g.leviCivita).model.law := by
  rw [g.naturalOn_forced_iff_Newton U hD F γ]
  exact (g.isMotion_iff_Newton g.leviCivita (U.forceWithResidual hD F) γ).symm

/-- Lagrange–d'Alembert is equivalent to motion of the natural force model,
including an arbitrary C¹ external covector. -/
theorem naturalOn_lagrangeDAlembert_iff_motion (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalLagrangianOn U hD).SatisfiesLagrangeDAlembert F γ ↔
      γ.IsMotion (U.newtonianModel hD F g g.leviCivita).model.law :=
  ((g.naturalLagrangianOn U hD).lagrangeDAlembert_iff_forcedEulerLagrange F γ).trans
    (g.naturalOn_forced_iff_motion U hD F γ)

/-- The energy derivative along forced natural motion is explicit potential
time dependence plus external mechanical power. -/
theorem naturalOn_forced_energy_balance (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : (g.naturalLagrangianOn U hD).SatisfiesForcedEulerLagrange F γ) (t : I.Point) :
    I.scalarDeriv ((g.naturalLagrangianOn U hD).energy ∘ γ.stateHistory) t =
      U.timeDerivative t.val (γ.history t) + F.power (γ.stateHistory t) := by
  have he : (g.naturalLagrangianOn U hD).energy =
      (U.decompositionWithResidual hD F).mechanicalEnergy g := by
    funext z
    rw [g.naturalOn_energy]
    rfl
  rw [he]
  rw [(U.newtonianModel hD F g g.leviCivita).model.law.observableRate_on_motion _
    ((U.decompositionWithResidual hD F).mechanicalEnergy_contMDiff g) γ
    ((g.naturalOn_forced_iff_motion U hD F γ).mp hγ),
    U.newtonianModel_energy_balance hD F g g.leviCivita g.leviCivita_compatible]
  rfl

end AOCM.MassMetric
