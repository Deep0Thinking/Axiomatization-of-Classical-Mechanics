/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Basic

/-!
# Kinetic energy and power

Kinetic energy, force power, and their regularity. These constructions use only supplied
mass and force data; no conservation or work–energy theorem is asserted here.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- Extracting the scalar component of a smooth section of a trivial real bundle. -/
theorem scalar_contMDiff_of_section {n : ℕ∞ω} (b : D.Point → Q.Carrier) (f : D.Point → ℝ)
    (h : ContMDiff Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) n
      (fun z => (⟨b z, f z⟩ : Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ)))) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) n f := by
  intro z
  have h' := (Bundle.contMDiffAt_totalSpace.mp (h z)).2
  convert! h' using 1

namespace MassMetric

/-- `def:kinetic`: the metric's kinetic energy on the specified admitted domain. -/
def kineticEnergy (g : MassMetric Q) (D : EvolutionDomain Q) (z : D.Point) : ℝ :=
  (1 / 2 : ℝ) * g.form (D.configuration z) (D.velocity z) (D.velocity z)

theorem kineticEnergy_smooth (g : MassMetric Q) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ (g.kineticEnergy D) := by
  have hv : ContMDiff Q.evolutionModel Q.model.tangent ∞
      (fun z : D.Point => (⟨D.configuration z, D.velocity z⟩ : Q.KinematicState)) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have h : ContMDiff Q.evolutionModel (Q.model.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : D.Point => (⟨D.configuration z,
        g.form (D.configuration z) (D.velocity z) (D.velocity z)⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) :=
    ((g.regular.comp D.configuration_smooth).clm_bundle_apply hv).clm_bundle_apply hv
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 : ℝ) * x) := contDiff_const.mul contDiff_id
  exact hc.contMDiff.comp (scalar_contMDiff_of_section D.configuration _ h)

theorem kineticEnergy_nonnegative (g : MassMetric Q) (z : D.Point) :
    0 ≤ g.kineticEnergy D z := mul_nonneg (by norm_num) (g.nonnegative _ _)

theorem kineticEnergy_eq_zero_iff (g : MassMetric Q) (z : D.Point) :
    g.kineticEnergy D z = 0 ↔ D.velocity z = 0 := by
  simp only [kineticEnergy, mul_eq_zero, show (1 / 2 : ℝ) ≠ 0 by norm_num,
    false_or, g.self_eq_zero_iff]

end MassMetric

namespace GeneralizedForceLaw

/-- `def:power`: power is covector evaluation on the recorded velocity. -/
def power (F : GeneralizedForceLaw D) (z : D.Point) : ℝ := F.toFun z (D.velocity z)

theorem power_contMDiff (F : GeneralizedForceLaw D) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 F.power := by
  have hv : ContMDiff Q.evolutionModel Q.model.tangent 1
      (fun z : D.Point => (⟨D.configuration z, D.velocity z⟩ : Q.KinematicState)) :=
    contMDiff_snd.comp contMDiff_subtype_val
  exact scalar_contMDiff_of_section D.configuration _ (F.regular.clm_bundle_apply hv)

@[simp] theorem zero_power (z : D.Point) : (zero D).power z = 0 := rfl

theorem power_alongHistory {I : TimeInterval} (F : GeneralizedForceLaw D)
    (γ : AdmissibleHistory D I) (t : I.Point) :
    F.power (γ.stateHistory t) = (F.alongHistory γ).toFun t (γ.history.velocity t) := rfl

end GeneralizedForceLaw

end AOCM
