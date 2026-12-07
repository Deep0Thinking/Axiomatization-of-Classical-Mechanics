/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.RayleighQuadratic
public import AOCM.Particles.AppliedForces

/-!
# Rayleigh potentials for particlewise viscous drag

The existing weighted bilinear-form constructor is reused with damping
coefficients, not masses. Nonnegative coefficients may vanish. The negative
actual velocity differential recovers the existing linear-drag force law.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles
variable {N d : ℕ} (D : EvolutionDomain (Configuration N d)) (η : Fin N → ℝ)

/-- The particle Rayleigh potential on an arbitrary admitted state domain. -/
def rayleighPotential : RayleighPotential D :=
  ⟨fun z => RayleighQuadratic.potential (massForm N d η) (D.velocity z),
    (((RayleighQuadratic.potential_contDiff (massForm N d η)).contMDiff.comp
      (velocityProjection_smooth D)).of_le (WithTop.coe_le_coe.mpr le_top))⟩

/-- The familiar sum of one half damping coefficient times squared speed. -/
theorem rayleighPotential_apply (z : D.Point) :
    rayleighPotential D η z = (1 / 2 : ℝ) *
      ∑ i, η i * ‖component N d i (D.velocity z)‖ ^ 2 := by
  simp only [rayleighPotential, RayleighQuadratic.potential,
    massForm_apply, real_inner_self_eq_norm_sq]
  rfl

/-- Nonnegative particle damping gives a nonnegative Rayleigh potential. -/
theorem rayleighPotential_nonnegative (hη : ∀ i, 0 ≤ η i) (z : D.Point) :
    0 ≤ rayleighPotential D η z := by
  rw [rayleighPotential_apply]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hη i) (sq_nonneg _)))

/-- The velocity differential is computed on the open admitted fiber. -/
theorem rayleighPotential_fiberDerivative (z : D.Point) :
    (rayleighPotential D η).fiberDerivative z = massForm N d η (D.velocity z) := by
  let : NormedAddCommGroup ((Configuration N d).Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup (ConfigurationSpace N d))
  let : NormedSpace ℝ ((Configuration N d).Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ (ConfigurationSpace N d))
  have he : (rayleighPotential D η).fiberFunction (D.time z) (D.configuration z) =ᶠ[𝓝 (D.velocity z)]
      RayleighQuadratic.potential (massForm N d η) := by
    filter_upwards [D.eventually_state_mem z] with v hv
    unfold RayleighPotential.fiberFunction RayleighPotential.extend
    rw [dite_eq_left hv]
    rfl
  rw [RayleighPotential.fiberDerivative, he.fderiv_eq]
  exact (RayleighQuadratic.potential_hasFDerivAt (massForm N d η)
    (massForm_symmetric N d η) (D.velocity z)).fderiv

/-- Rayleigh's construction gives exactly the existing independently specified drag law. -/
theorem rayleighPotential_force : (rayleighPotential D η).force = dragLaw D η := by
  apply GeneralizedForceLaw.ext
  funext z
  change -(rayleighPotential D η).fiberDerivative z = (dragLaw D η).toFun z
  rw [rayleighPotential_fiberDerivative]
  ext w
  simp only [dragLaw, covectorLaw, linearDrag, neg_apply,
    sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  change -(massForm N d η (D.velocity z) w) = _
  rw [massForm_apply]
  rfl

/-- Linear drag loses twice the Rayleigh potential as mechanical power. -/
theorem dragLaw_rayleigh_power (z : D.Point) :
    (dragLaw D η).power z = -2 * rayleighPotential D η z := by
  change linearDrag η (D.velocity z) (D.velocity z) = _
  rw [linearDrag_power, rayleighPotential_apply]
  ring

end AOCM.Particles
