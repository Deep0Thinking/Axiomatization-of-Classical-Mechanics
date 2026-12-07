/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Force

/-!
# Energy of the constrained, driven and damped cart–pendulum model

The potential is pulled back only over admitted configurations. The induced
metric gives the sum of the five particle kinetic energies. Driving supplies
power and drag removes it; ideal constraint reactions do no work.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.CartChainBenchmark

local instance : ChartedSpace E Ambient.Carrier :=
  inferInstanceAs (ChartedSpace Ambient.ModelSpace Ambient.Carrier)

local instance : ChartedSpace Ambient.ModelSpace E :=
  inferInstanceAs (ChartedSpace E E)

namespace Parameters
variable (P : Parameters)

/-- The physical potential restricted to the admitted constrained configurations. -/
def potential : SmoothPotentialOn P.baseDomain :=
  ⟨fun x => P.potentialValue (P.constraint.toFun x.val.2), by
    intro x
    apply (contMDiffAt_subtype_iff (U := P.baseDomain.openSet)
      (f := fun y : ℝ × P.configuration.Carrier =>
        P.potentialValue (P.constraint.toFun y.2))).mpr
    have hi : ContMDiffAt (𝓘(ℝ, ℝ).prod P.configuration.model) Ambient.model ∞
        (fun y : ℝ × P.configuration.Carrier => P.constraint.toFun y.2) x.val :=
      (P.constraint.embedding.contMDiff.comp contMDiff_snd) x.val
    exact (P.potentialValue_contDiffAt x.property).contMDiffAt.comp x.val hi⟩

theorem potential_extend_eventuallyEq {t : ℝ} {q : P.configuration.Carrier}
    (hq : CollisionFree (P.constraint.toFun q)) :
    P.potential.extend =ᶠ[𝓝 (t, q)]
      (fun x => P.potentialValue (P.constraint.toFun x.2)) := by
  filter_upwards [P.baseDomain.openSet.isOpen.mem_nhds hq] with x hx
  exact P.potential.extend_at ⟨x, hx⟩

/-- The constrained differential is the ambient physical differential composed with the embedding. -/
theorem potential_differential (t : ℝ) {q : P.configuration.Carrier}
    (hq : CollisionFree (P.constraint.toFun q)) :
    P.potential.configurationDifferential t q =
      (P.potentialDifferential (P.constraint.toFun q)).comp (P.constraint.differential q) := by
  rw [P.potential.configurationDifferential_eq_mfderiv t q hq]
  have he : (fun r => P.potential.extend (t, r)) =ᶠ[𝓝 q]
      (fun r => P.potentialValue (P.constraint.toFun r)) := by
    filter_upwards [(collisionFree_isOpen.preimage
      P.constraint.embedding.contMDiff.continuous).mem_nhds hq] with r hr
    exact P.potential.extend_at ⟨(t, r), hr⟩
  rw [he.mfderiv_eq (I := P.configuration.model) (I' := 𝓘(ℝ, ℝ))]
  have hp := (P.potentialValue_contDiffAt hq).contMDiffAt.mdifferentiableAt (by simp)
  have hi := P.constraint.embedding.contMDiff.mdifferentiable (by simp) q
  erw [mfderiv_comp q hp hi, mfderiv_eq_fderiv, (P.potentialValue_hasFDerivAt hq).fderiv]
  rfl

/-- This potential has no explicit time dependence on its declared domain. -/
theorem potential_timeDerivative (t : ℝ) {q : P.configuration.Carrier}
    (hq : CollisionFree (P.constraint.toFun q)) : P.potential.timeDerivative t q = 0 := by
  have he := (P.potential_extend_eventuallyEq (t := t) hq).mfderiv_eq
    (I := 𝓘(ℝ, ℝ).prod P.configuration.model) (I' := 𝓘(ℝ, ℝ))
  unfold DomainPotential.timeDerivative
  rw [he]
  have hu : MDifferentiableAt P.configuration.model 𝓘(ℝ, ℝ)
      (fun r => P.potentialValue (P.constraint.toFun r)) q :=
    ((P.potentialValue_contDiffAt hq).contMDiffAt.comp q
      (P.constraint.embedding.contMDiff q)).mdifferentiableAt (by simp)
  change mfderiv (𝓘(ℝ, ℝ).prod P.configuration.model) 𝓘(ℝ, ℝ)
    ((fun r => P.potentialValue (P.constraint.toFun r)) ∘ Prod.snd) (t, q) (1, 0) = 0
  rw [mfderiv_comp (t, q) hu mdifferentiableAt_snd, mfderiv_snd]
  change (mfderiv P.configuration.model 𝓘(ℝ, ℝ)
    (fun r => P.potentialValue (P.constraint.toFun r)) q) 0 = 0
  exact map_zero _

/-- The actual applied force splits into the restricted potential and the drag/drive residual. -/
def potentialDecomposition : PotentialDecompositionOn P.mechanicalModel.inducedForce where
  domain := P.baseDomain
  covers := P.baseDomain.covers_evolutionDomain
  potential := P.potential.toPotential
  residual := P.residual
  equation z := by
    change (P.mechanicalModel.applied z).comp (P.constraint.differential (P.domain.configuration z)) =
      -P.potential.configurationDifferential (P.domain.time z) (P.domain.configuration z) +
        (P.ambientResidualValue (P.ambientState z)).comp
          (P.constraint.differential (P.domain.configuration z))
    rw [P.applied_eq]
    erw [P.potential_differential (P.domain.time z) (q := P.domain.configuration z) z.property]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.neg_comp]
    rfl

/-- Mechanical energy of the five moving masses and the prescribed potentials. -/
def energy (z : P.domain.Point) : ℝ :=
  P.potentialDecomposition.mechanicalEnergy P.mechanicalModel.metric z

/-- The induced kinetic metric recovers the sum of the five physical kinetic energies. -/
theorem energy_formula (z : P.domain.Point) :
    P.energy z = (1 / 2 : ℝ) * (∑ i, P.mass i * ‖pos i (P.velocity z)‖ ^ 2) +
      P.potentialValue (P.position z) := by
  change P.mechanicalModel.metric.kineticEnergy P.domain z +
    P.potential.toPotential.extend (P.domain.time z, P.domain.configuration z) = _
  rw [P.potential.toPotential.extend_at
    ⟨(P.domain.time z, P.domain.configuration z), z.property⟩]
  change (1 / 2 : ℝ) * (P.constraint.inducedMetric P.ambientMetric).form
    (P.domain.configuration z) (P.domain.velocity z) (P.domain.velocity z) +
      P.potentialValue (P.position z) = _
  rw [P.constraint.inducedMetric_apply]
  change (1 / 2 : ℝ) * (Particles.massMetric 5 3 P.mass P.mass_pos).form
    (P.position z) (P.velocity z) (P.velocity z) + _ = _
  rw [Particles.massMetric_apply]
  simp only [real_inner_self_eq_norm_sq, pos]

/-- Exact driving and dissipation balance at every admitted state of the constructed model. -/
theorem energy_balance (z : P.domain.Point) :
    P.model.law.observableRate P.energy z =
      P.drive (P.domain.time z) * coord 0 0 (P.velocity z) -
        ∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2 := by
  have h := P.potentialDecomposition.mechanicalEnergy_balance P.mechanicalModel.metric
    P.mechanicalModel.metric.leviCivita P.mechanicalModel.metric.leviCivita_compatible z
  change P.model.law.observableRate P.energy z = P.potential.timeDerivative
    (P.domain.time z) (P.domain.configuration z) + P.residual.power z at h
  erw [P.potential_timeDerivative (P.domain.time z) (q := P.domain.configuration z) z.property,
    zero_add, P.residual_power] at h
  exact h

/-- With the drive switched off, the mechanical-energy rate is nonpositive. -/
theorem energy_rate_nonpos (hA : P.driveAmplitude = 0) (z : P.domain.Point) :
    P.model.law.observableRate P.energy z ≤ 0 := by
  rw [P.energy_balance]
  have hd : 0 ≤ ∑ i, P.drag i * ‖pos i (P.velocity z)‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (P.drag_nonneg i) (sq_nonneg _))
  simp only [drive, hA, zero_mul, zero_sub]
  exact neg_nonpos.mpr hd

/-- Without driving or drag, this same model has conserved mechanical energy. -/
theorem energy_conserved (hA : P.driveAmplitude = 0) (hη : ∀ i, P.drag i = 0) :
    P.model.law.IsFirstIntegral P.energy := by
  refine ⟨P.potentialDecomposition.mechanicalEnergy_contMDiff P.mechanicalModel.metric, ?_⟩
  intro z
  rw [P.energy_balance]
  simp only [drive, hA, hη, zero_mul, Finset.sum_const_zero, sub_zero]

end Parameters
end AOCM.CartChainBenchmark
