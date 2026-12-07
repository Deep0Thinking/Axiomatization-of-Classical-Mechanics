/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Basic
public import AOCM.Energy.FirstIntegral
public import AOCM.Force.NewtonEquation
public import AOCM.Geometry.Connection.Metric

/-!
# Metric compatibility, potentials and energy balance

All definitions use actual manifold derivatives. A local-frame product rule
transfers metric compatibility to the admitted state domain and proves the
kinetic-energy derivative identity and its energy-balance consequences.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) {D : EvolutionDomain Q}

/-- Metric compatibility extends to vector families over the admitted state domain. -/
theorem compatible_pairing_rate (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    {ι : Type} [Fintype ι] (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace)
    (W V : (y : D.Point) → Q.Velocity (D.configuration y))
    (z : D.Point) (w : TangentSpace Q.evolutionModel z) (hz : D.configuration z ∈ e.baseSet)
    (hW : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W y⟩ : Q.KinematicState)) z)
    (hV : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, V y⟩ : Q.KinematicState)) z) :
    D.scalarRate (fun y => g.form (D.configuration y) (W y) (V y)) z w =
      g.form (D.configuration z) (conn.localStateDerivative e b W z w) (V z) +
        g.form (D.configuration z) (W z) (conn.localStateDerivative e b V z w) := by
  classical
  let a := StateVector.coefficient W e b
  let c := StateVector.coefficient V e b
  let m (i j : ι) (q : Q.Carrier) := g.form q (e.localFrame b i q) (e.localFrame b j q)
  let d (i j : ι) := m i j ∘ D.configuration
  let p (i j : ι) := (a i * c j) * d i j
  have hE (i : ι) := contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b i hz
  have ha (i : ι) :=
    (StateVector.coefficient_contMDiffAt e b W i z hz hW).mdifferentiableAt (by norm_num)
  have hc (i : ι) :=
    (StateVector.coefficient_contMDiffAt e b V i z hz hV).mdifferentiableAt (by norm_num)
  have hm (i j : ι) : ContMDiffAt Q.model 𝓘(ℝ, ℝ) 1 (m i j) (D.configuration z) := by
    have h := (((g.regular.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp))
      (D.configuration z)).clm_bundle_apply (hE i)).clm_bundle_apply (hE j)
    convert! (Bundle.contMDiffAt_totalSpace.mp h).2 using 1
  have hd (i j : ι) : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (d i j) z :=
    ((hm i j).mdifferentiableAt (by norm_num)).comp z
      (D.configuration_smooth.mdifferentiable (by simp) z)
  have hp (i j : ι) : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (p i j) z :=
    ((ha i).mul (hc j)).mul (hd i j)
  have hmrate (i j : ι) : D.scalarRate (d i j) z w =
      g.form (D.configuration z)
        (conn.cov (e.localFrame b i) (D.configuration z)
          (mfderiv Q.evolutionModel Q.model D.configuration z w))
        (e.localFrame b j (D.configuration z)) +
      g.form (D.configuration z) (e.localFrame b i (D.configuration z))
        (conn.cov (e.localFrame b j) (D.configuration z)
          (mfderiv Q.evolutionModel Q.model D.configuration z w)) := by
    exact (mfderiv_comp_apply z ((hm i j).mdifferentiableAt (by norm_num))
      (D.configuration_smooth.mdifferentiable (by simp) z) w).trans
      (hconn _ _ _ ((hE i).mdifferentiableAt (by norm_num))
        ((hE j).mdifferentiableAt (by norm_num)) _)
  have hexp : (fun y => g.form (D.configuration y) (W y) (V y)) =ᶠ[𝓝 z]
      ∑ i, ∑ j, p i j := by
    filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hz)] with y hy
    simp only [Finset.sum_apply]
    rw [StateVector.frame_sum W e b y hy, StateVector.frame_sum V e b y hy]
    simp only [map_sum, sum_apply, map_smul,
      smul_apply, smul_eq_mul, p, a, c, d, m,
      Pi.mul_apply, Function.comp_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hprate (i j : ι) : D.scalarRate (p i j) z w =
      (a i z * c j z) * D.scalarRate (d i j) z w +
        (a i z * D.scalarRate (c j) z w + D.scalarRate (a i) z w * c j z) * d i j z := by
    change D.scalarRate ((a i * c j) * d i j) z w = _
    rw [D.scalarRate_mul w ((ha i).mul (hc j)) (hd i j),
      D.scalarRate_mul w (ha i) (hc j)]
    rfl
  rw [D.scalarRate_congr w hexp, D.scalarRate_sum Finset.univ _ z w
    (fun i _ => MDifferentiableAt.sum (fun j _ => hp i j))]
  simp_rw [D.scalarRate_sum Finset.univ _ z w (fun j _ => hp _ j)]
  simp_rw [hprate, hmrate]
  rw [StateVector.frame_sum V e b z hz, StateVector.frame_sum W e b z hz]
  simp only [ReferenceConnection.localStateDerivative, map_sum,
    sum_apply, map_add, add_apply,
    map_smul, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [a, c, d, m, Function.comp_apply]
  ring

/-- Metric compatibility differentiates the kinetic quadratic form. -/
theorem compatible_kinetic_rate (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    (Γ : SecondOrderField D) (z : D.Point) :
    Γ.observableRate (g.kineticEnergy D) z =
      g.flat (D.configuration z) (conn.lawAcceleration Γ z) (D.velocity z) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv := D.velocity_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z
  have hpair := g.compatible_pairing_rate conn hconn e b D.velocity D.velocity
    z (Γ.toFun z) hz hv hv
  have hs : ContMDiff Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : D.Point => (⟨D.configuration y,
        g.form (D.configuration y) (D.velocity y) (D.velocity y)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) :=
    ((g.regular.comp D.configuration_smooth).clm_bundle_apply D.velocity_smooth).clm_bundle_apply
      D.velocity_smooth
  have hp := (scalar_contMDiff_of_section D.configuration _ hs).mdifferentiable (by simp) z
  change D.scalarRate ((fun _ => (1 / 2 : ℝ)) *
    (fun y => g.form (D.configuration y) (D.velocity y) (D.velocity y))) z (Γ.toFun z) = _
  rw [D.scalarRate_mul (Γ.toFun z) mdifferentiableAt_const hp]
  have hzero : D.scalarRate (fun _ => (1 / 2 : ℝ)) z (Γ.toFun z) = 0 := by
    simp [EvolutionDomain.scalarRate, mfderiv_const]
  rw [hzero, zero_mul, add_zero, hpair, g.symmetric (D.configuration z) (D.velocity z),
    conn.lawAcceleration_eq_connector]
  change (1 / 2 : ℝ) *
    (g.form (D.configuration z) (conn.connector z (Γ.toFun z)) (D.velocity z) +
      g.form (D.configuration z) (conn.connector z (Γ.toFun z)) (D.velocity z)) =
    g.form (D.configuration z) (conn.connector z (Γ.toFun z)) (D.velocity z)
  ring

/-- The kinetic differential pairs the connector with velocity in any state direction. -/
theorem compatible_kinetic_scalarRate (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g)
    (z : D.Point) (w : TangentSpace Q.evolutionModel z) :
    D.scalarRate (g.kineticEnergy D) z w =
      g.form (D.configuration z) (D.velocity z) (conn.connector z w) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv := D.velocity_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp) z
  have hpair := g.compatible_pairing_rate conn hc e b D.velocity D.velocity z w hz hv hv
  have hs : ContMDiff Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : D.Point => (⟨D.configuration y,
        g.form (D.configuration y) (D.velocity y) (D.velocity y)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) :=
    ((g.regular.comp D.configuration_smooth).clm_bundle_apply D.velocity_smooth).clm_bundle_apply
      D.velocity_smooth
  have hp := (scalar_contMDiff_of_section D.configuration _ hs).mdifferentiable (by simp) z
  change D.scalarRate ((fun _ => (1 / 2 : ℝ)) *
    (fun y => g.form (D.configuration y) (D.velocity y) (D.velocity y))) z w = _
  rw [D.scalarRate_mul w mdifferentiableAt_const hp]
  have hzero : D.scalarRate (fun _ => (1 / 2 : ℝ)) z w = 0 := by
    simp [EvolutionDomain.scalarRate, mfderiv_const]
  rw [hzero, zero_mul, add_zero, hpair]
  change (1 / 2 : ℝ) * (g.form (D.configuration z) (conn.connector z w) (D.velocity z) +
    g.form (D.configuration z) (D.velocity z) (conn.connector z w)) = _
  rw [g.symmetric (D.configuration z) (conn.connector z w)]
  ring


/-- `thm:kinetic-balance`, state formulation. -/
theorem work_energy (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D)
    (hconn : conn.IsMetricCompatible g) (z : D.Point) :
    (g.lawOfForce conn F).observableRate (g.kineticEnergy D) z = F.power z := by
  rw [g.compatible_kinetic_rate conn hconn, g.lawOfForce_acceleration, g.flat_sharp]
  rfl

/-- `thm:kinetic-balance`, the corresponding differential identity along every actual motion. -/
theorem work_energy_on_motion (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D)
    (hconn : conn.IsMetricCompatible g) {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : γ.IsMotion (g.lawOfForce conn F)) (t : I.Point) :
    TimeInterval.scalarDeriv (g.kineticEnergy D ∘ γ.stateHistory) t =
      F.toFun (γ.stateHistory t) (γ.history.velocity t) := by
  rw [(g.lawOfForce conn F).observableRate_on_motion _
    (g.kineticEnergy_smooth.of_le (by simp)) γ hγ t, g.work_energy conn F hconn]
  rfl

end MassMetric

/-- A globally defined C² potential. The paper permits potentials on open base
domains; that general interface is `PotentialOn` in `Energy.PotentialDomain`. -/
abbrev Potential (Q : ConfigurationManifold) :=
  ContMDiffMap (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) (ℝ × Q.Carrier) ℝ 2

namespace Potential

variable {Q : ConfigurationManifold} (U : Potential Q)

/-- Partial time derivative: the total differential on the time-direction vector. -/
def timeDerivative (t : ℝ) (q : Q.Carrier) : ℝ :=
  mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (t, q) (1, 0)

/-- Configuration differential: restriction of the total differential to (0,v). -/
def configurationDifferential (t : ℝ) (q : Q.Carrier) : Q.Covector q :=
  (mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (t, q)).comp
    (ContinuousLinearMap.inr ℝ ℝ (Q.Velocity q))

def onStates (D : EvolutionDomain Q) (z : D.Point) : ℝ := U (D.time z, D.configuration z)

theorem onStates_contMDiff (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 2 (U.onStates D) :=
  U.contMDiff.comp ((D.time_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).prodMk
    (D.configuration_smooth.of_le (WithTop.coe_le_coe.mpr le_top)))

theorem rate_onStates {D : EvolutionDomain Q} (Γ : SecondOrderField D) (z : D.Point) :
    Γ.observableRate (U.onStates D) z = U.timeDerivative (D.time z) (D.configuration z) +
      U.configurationDifferential (D.time z) (D.configuration z) (D.velocity z) := by
  have ht := D.time_smooth.mdifferentiable (by simp) z
  have hq := D.configuration_smooth.mdifferentiable (by simp) z
  have h := mfderiv_comp_apply z (U.contMDiff.mdifferentiable (by norm_num) _)
    (ht.prodMk hq) (Γ.toFun z)
  rw [mfderiv_prodMk ht hq] at h
  change Γ.observableRate (U.onStates D) z =
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (D.time z, D.configuration z)
      (mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z (Γ.toFun z),
       mfderiv Q.evolutionModel Q.model D.configuration z (Γ.toFun z)) at h
  rw [Γ.time_component, Γ.configuration_component] at h
  rw [h]
  change _ = _ + _
  rw [show ((1 : ℝ), D.velocity z) = (1, 0) + (0, D.velocity z) by simp, map_add]
  rfl

end Potential

/-- Global-domain specialization of potential decomposition. The paper's open-domain
version is `PotentialDecompositionOn` in `Energy.PotentialDomain`. -/
structure PotentialDecomposition {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (F : GeneralizedForceLaw D) where
  potential : Potential Q
  residual : GeneralizedForceLaw D
  equation : ∀ z, F.toFun z =
    -potential.configurationDifferential (D.time z) (D.configuration z) + residual.toFun z

namespace PotentialDecomposition

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {F : GeneralizedForceLaw D}
  (V : PotentialDecomposition F) (g : MassMetric Q)

/-- `def:energy`: mechanical energy depends on the chosen potential decomposition. -/
def mechanicalEnergy (z : D.Point) : ℝ := g.kineticEnergy D z + V.potential.onStates D z

theorem mechanicalEnergy_contMDiff :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 (V.mechanicalEnergy g) :=
  (g.kineticEnergy_smooth.of_le (by simp)).add
    ((V.potential.onStates_contMDiff D).of_le (by norm_num))

/-- `prop:mechanical-energy`: the rate includes explicit time dependence and residual-force power. -/
theorem mechanicalEnergy_balance (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    (z : D.Point) :
    (g.lawOfForce conn F).observableRate (V.mechanicalEnergy g) z =
      V.potential.timeDerivative (D.time z) (D.configuration z) + V.residual.power z := by
  let Γ := g.lawOfForce conn F
  have h := D.scalarRate_add (Γ.toFun z)
    (g.kineticEnergy_smooth.mdifferentiable (by simp) z)
    ((V.potential.onStates_contMDiff D).mdifferentiable (by norm_num) z)
  change Γ.observableRate (V.mechanicalEnergy g) z =
    Γ.observableRate (g.kineticEnergy D) z + Γ.observableRate (V.potential.onStates D) z at h
  rw [h, g.work_energy conn F hconn, V.potential.rate_onStates]
  have hf := congrArg (fun f : Q.Covector (D.configuration z) => f (D.velocity z)) (V.equation z)
  change F.power z = -V.potential.configurationDifferential (D.time z) (D.configuration z)
    (D.velocity z) + V.residual.power z at hf
  rw [hf]
  ring

/-- `cor:energy-conservation`: the stated sufficient conditions give a first integral. -/
theorem mechanicalEnergy_conserved (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    (ht : ∀ t q, V.potential.timeDerivative t q = 0)
    (hr : V.residual = GeneralizedForceLaw.zero D) :
    (g.lawOfForce conn F).IsFirstIntegral (V.mechanicalEnergy g) := by
  refine ⟨V.mechanicalEnergy_contMDiff g, fun z => ?_⟩
  rw [V.mechanicalEnergy_balance g conn hconn, ht, hr, GeneralizedForceLaw.zero_power, add_zero]

end PotentialDecomposition

end AOCM
