/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.ForceComposition
public import AOCM.Models.ParticleComponents
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Drag, prescribed drives and finite force assembly

These constructors return actual covectors and force laws on the existing
particle configuration. Nonnegative damping coefficients are needed for the
power inequality, not for smoothness. A prescribed drive has no implied
reciprocal partner inside the modeled particle family.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- Cartesian cotangent fibers are continuous linear maps on the ambient space.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

variable {N d : ℕ}

/-- Particlewise linear viscous drag, evaluated on virtual displacements. -/
def linearDrag (η : Fin N → ℝ) (v : ConfigurationSpace N d) :
    ConfigurationSpace N d →L[ℝ] ℝ :=
  -(∑ i, η i • (innerSL ℝ (component N d i v)).comp (component N d i))

/-- The drag covector is smooth as a function of the ambient velocity. -/
theorem linearDrag_contDiff (η : Fin N → ℝ) : ContDiff ℝ ∞ (linearDrag (d := d) η) := by
  apply ContDiff.neg
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ ∞ (fun v : ConfigurationSpace N d =>
      innerSL ℝ (component N d i v)) :=
    (innerSL ℝ).contDiff.comp (component N d i).contDiff
  have he : ContDiff ℝ ∞ (fun v : ConfigurationSpace N d =>
      (innerSL ℝ (component N d i v)).comp (component N d i)) :=
    hi.clm_comp contDiff_const
  exact (show ContDiff ℝ ∞ (fun _ : ConfigurationSpace N d => η i) from
    contDiff_const).smul he

/-- Drag power is the negative sum of the individual viscous losses. -/
theorem linearDrag_power (η : Fin N → ℝ) (v : ConfigurationSpace N d) :
    linearDrag η v v = -(∑ i, η i * ‖component N d i v‖ ^ 2) := by
  simp only [linearDrag, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- Nonnegative drag coefficients cannot supply power. -/
theorem linearDrag_power_nonpos (η : Fin N → ℝ) (hη : ∀ i, 0 ≤ η i)
    (v : ConfigurationSpace N d) : linearDrag η v v ≤ 0 := by
  rw [linearDrag_power]
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => mul_nonneg (hη i) (sq_nonneg _)))

/-- A sinusoidal applied force along a fixed covector, with angular frequency `frequency`. -/
def harmonicDrive (α : ConfigurationSpace N d →L[ℝ] ℝ) (A frequency t : ℝ) :
    ConfigurationSpace N d →L[ℝ] ℝ := (A * Real.cos (frequency * t)) • α

/-- A harmonic drive is smooth for every amplitude and frequency. -/
theorem harmonicDrive_contDiff (α : ConfigurationSpace N d →L[ℝ] ℝ) (A frequency : ℝ) :
    ContDiff ℝ ∞ (harmonicDrive α A frequency) :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).smul
    contDiff_const

/-- Power of the prescribed drive. -/
theorem harmonicDrive_power (α : ConfigurationSpace N d →L[ℝ] ℝ) (A frequency t : ℝ)
    (v : ConfigurationSpace N d) :
    harmonicDrive α A frequency t v = A * Real.cos (frequency * t) * α v := rfl

variable (D : EvolutionDomain (Configuration N d))

/-- Smoothness of a vector-space covector family gives smoothness in the actual bundle. -/
theorem covector_regular {n : ℕ∞ω} (hn : n ≤ ∞)
    (F : D.Point → ConfigurationSpace N d →L[ℝ] ℝ)
    (hF : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] ℝ) n F) :
    ContMDiff (Configuration N d).evolutionModel (Configuration N d).cotangentModel n
      (fun z => (⟨D.configuration z, F z⟩ : (Configuration N d).CotangentBundle)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨D.configuration_smooth.of_le hn z, ?_⟩
  convert! hF z using 1
  ext w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rfl

/-- Construct a force law from an independently specified C¹ Cartesian covector family. -/
def covectorLaw (F : D.Point → ConfigurationSpace N d →L[ℝ] ℝ)
    (hF : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] ℝ) 1 F) : GeneralizedForceLaw D :=
  ⟨F, covector_regular D (by simp) F hF⟩

/-- Linear drag remains smooth on any admitted state domain. -/
theorem linearDrag_onStates_smooth (η : Fin N → ℝ) :
    ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] ℝ) ∞
      (fun z : D.Point => linearDrag η (D.velocity z)) :=
  (linearDrag_contDiff η).contMDiff.comp (velocityProjection_smooth D)

/-- Restricting a prescribed drive to the admitted times preserves smoothness. -/
theorem harmonicDrive_onStates_smooth (α : ConfigurationSpace N d →L[ℝ] ℝ) (A frequency : ℝ) :
    ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] ℝ) ∞
      (fun z : D.Point => harmonicDrive α A frequency (D.time z)) :=
  (harmonicDrive_contDiff α A frequency).contMDiff.comp D.time_smooth

/-- The reusable drag force law. -/
def dragLaw (η : Fin N → ℝ) : GeneralizedForceLaw D :=
  covectorLaw D _ ((linearDrag_onStates_smooth D η).of_le (by simp))

/-- The reusable harmonic applied force law. -/
def driveLaw (α : ConfigurationSpace N d →L[ℝ] ℝ) (A frequency : ℝ) : GeneralizedForceLaw D :=
  covectorLaw D _ ((harmonicDrive_onStates_smooth D α A frequency).of_le (by simp))

end AOCM.Particles
