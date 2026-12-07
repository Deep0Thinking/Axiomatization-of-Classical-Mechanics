/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Basic

/-!
# Momentum representatives for the particle mass metric

The Euclidean representative of metric momentum is the particlewise product
of mass and velocity. Its inverse divides each momentum by that particle's
positive mass. The induced kinetic energy on covectors is therefore the sum
of the usual squared-momentum terms.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

/-- Metric momentum has Euclidean representatives `m i • v i` for each particle. -/
theorem massMetric_flat (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (q : ConfigurationSpace N d) (v : (Configuration N d).Velocity q) :
    (massMetric N d m hm).flat q v =
      forceCovector (fun i => m i • component N d i v) := by
  apply ContinuousLinearMap.ext
  intro w
  erw [MassMetric.flat_apply, massMetric_apply]
  erw [forceCovector_apply]
  simp only [real_inner_smul_left]

/-- The inverse mass metric divides the Euclidean momentum of each particle by its mass. -/
theorem massMetric_sharp_forceCovector (N d : ℕ) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (q : ConfigurationSpace N d) (p : Fin N → Space d) :
    (massMetric N d m hm).sharp q (forceCovector p) =
      assemble N d (fun i => (m i)⁻¹ • p i) := by
  apply (massMetric N d m hm).flat_injective q
  erw [MassMetric.flat_sharp, massMetric_flat]
  congr 1
  funext i
  rw [component_assemble, smul_smul, mul_inv_cancel₀ (ne_of_gt (hm i)), one_smul]

/-- The dual kinetic energy is the sum of squared particle momenta divided by twice mass. -/
theorem massMetric_dual_kinetic_energy (N d : ℕ) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (q : ConfigurationSpace N d) (p : Fin N → Space d) :
    (1 / 2 : ℝ) * forceCovector p ((massMetric N d m hm).sharp q (forceCovector p)) =
      ∑ i, ‖p i‖ ^ 2 / (2 * m i) := by
  rw [massMetric_sharp_forceCovector, forceCovector_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [component_assemble, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Every Cartesian covector has Euclidean particle representatives. -/
theorem forceCovector_surjective (N d : ℕ) :
    Function.Surjective (forceCovector (N := N) (d := d)) := by
  intro p
  let g := massMetric N d (fun _ => 1) (fun _ => zero_lt_one)
  let q : ConfigurationSpace N d := 0
  refine ⟨fun i => component N d i (g.sharp q p), ?_⟩
  have h := massMetric_flat N d (fun _ => 1) (fun _ => zero_lt_one) q (g.sharp q p)
  simp only [one_smul] at h
  exact h.symm.trans (g.flat_sharp q p)

end AOCM.Particles
