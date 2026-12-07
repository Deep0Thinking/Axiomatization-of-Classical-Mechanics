/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.ScalarDifferential
public import AOCM.Kinematics.FullDomain
public import AOCM.Lagrangian.Natural

/-!
# Prescribed gravity
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff NNReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
namespace Gravity
/-- The prescribed potential needs only C² regularity. -/
abbrev Potential (Q : ConfigurationManifold) := ContMDiffMap Q.model 𝓘(ℝ, ℝ) Q.Carrier ℝ 2

variable {Q : ConfigurationManifold} (h : MassMetric Q) (Φ : Potential Q)

def differential (q : Q.Carrier) : Q.Covector q := mfderiv Q.model 𝓘(ℝ, ℝ) Φ q

def gradient (q : Q.Carrier) : Q.Velocity q := h.sharp q (differential Φ q)

theorem force_regular (μ : ℝ) :
    ContMDiff Q.evolutionModel Q.cotangentModel 1
      (fun z : (Examples.fullDomain Q).Point =>
        (⟨z.val.2.proj, (-μ) • differential Φ z.val.2.proj⟩ : Q.CotangentBundle)) := by
  have hd : ContMDiff Q.model Q.cotangentModel 1
      (fun q => (⟨q, differential Φ q⟩ : Q.CotangentBundle)) :=
    fun q => scalarDifferential_contMDiffAt_of_succ (n := 1) (Φ.contMDiff q)
  let F : GeneralizedForceLaw (Examples.fullDomain Q) := {
    toFun := fun z => differential Φ z.val.2.proj
    regular := hd.comp ((Examples.fullDomain Q).configuration_smooth.of_le (by simp)) }
  exact GeneralizedForceLaw.smul_regular (-μ) F

def force (μ : ℝ) : GeneralizedForceLaw (Examples.fullDomain Q) where
  toFun := fun z => (-μ) • differential Φ z.val.2.proj
  regular := force_regular Φ μ

/-- The prescribed-field example keeps inertial mass m and passive gravitational mass μ separate. -/
def mechanicalModel (m : ℝ) (hm : 0 < m) (μ : ℝ) : NewtonianModel :=
  ⟨Q, Examples.fullDomain Q, h.scaled m hm, h.leviCivita, force Φ μ⟩

/-- Scaling the inertial metric divides the acceleration produced by the same covector. -/
theorem scaled_metric_gravity (m μ : ℝ) (hm : 0 < m) (q : Q.Carrier) :
    (h.scaled m hm).sharp q ((-μ) • differential Φ q) =
      (-(μ / m)) • gradient h Φ q := by
  apply (h.scaled m hm).flat_injective q
  rw [(h.scaled m hm).flat_sharp, MassMetric.scaled_flat, map_smul]
  change (-μ) • differential Φ q = m • ((-(μ / m)) • h.flat q (h.sharp q (differential Φ q)))
  rw [h.flat_sharp, smul_smul]
  congr 1
  field_simp

/-- The gravitational acceleration equation, for every admissible C² history. -/
theorem acceleration_equation (m μ : ℝ) (hm : 0 < m) (_hμ : 0 < μ)
    {I : TimeInterval} (γ : AdmissibleHistory (Examples.fullDomain Q) I) :
    γ.IsMotion (mechanicalModel h Φ m hm μ).model.law ↔
      ∀ t, h.leviCivita.acceleration γ.history t = (-(μ / m)) • gradient h Φ (γ.history t) := by
  rw [(mechanicalModel h Φ m hm μ).isMotion_iff_Newton γ]
  apply forall_congr'
  intro t
  change (h.scaled m hm).flat (γ.history t) (h.leviCivita.acceleration γ.history t) =
      (-μ) • differential Φ (γ.history t) ↔ _
  rw [(h.scaled m hm).flat_eq_iff, scaled_metric_gravity h Φ m μ hm]

theorem law_acceleration (m μ : ℝ) (hm : 0 < m) (z : (Examples.fullDomain Q).Point) :
    h.leviCivita.lawAcceleration (mechanicalModel h Φ m hm μ).model.law z =
      (-(μ / m)) • gradient h Φ z.val.2.proj := by
  change h.leviCivita.lawAcceleration
    ((h.scaled m hm).lawOfForce h.leviCivita (force Φ μ)) z = _
  rw [MassMetric.lawOfForce_acceleration]
  exact scaled_metric_gravity h Φ m μ hm z.val.2.proj

/-- The universality criterion compares the actual laws at the same nonzero-field state. -/
theorem universality_iff_ratio (m₁ μ₁ m₂ μ₂ : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (_hμ₁ : 0 < μ₁) (_hμ₂ : 0 < μ₂) (z : (Examples.fullDomain Q).Point)
    (hgrad : gradient h Φ z.val.2.proj ≠ 0) :
    h.leviCivita.lawAcceleration (mechanicalModel h Φ m₁ hm₁ μ₁).model.law z =
        h.leviCivita.lawAcceleration (mechanicalModel h Φ m₂ hm₂ μ₂).model.law z ↔
      μ₁ / m₁ = μ₂ / m₂ := by
  rw [law_acceleration, law_acceleration, smul_left_injective ℝ hgrad |>.eq_iff]
  exact neg_inj
end Gravity

end AOCM
