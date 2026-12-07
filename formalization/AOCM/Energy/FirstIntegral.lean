/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.LocalMotion
public import AOCM.Evolution.FirstIntegral
public import AOCM.Kinematics.ScalarDerivative
public import AOCM.Kinematics.StateDerivative

/-!
# First integrals for second-order evolution

These are the configuration-motion specializations of the general definitions
and characterization in `AOCM.Evolution.FirstIntegral`. The compatibility lemmas
below identify their observable rates and first-integral predicates.
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM



namespace SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (Γ : SecondOrderField D)

/-- Differentiation of an observable along the specified law. -/
def observableRate (H : D.Point → ℝ) (z : D.Point) : ℝ := D.scalarRate H z (Γ.toFun z)

/-- Second-order specialization of `def:first-integral`: a C¹ observable with zero rate everywhere. -/
def IsFirstIntegral (H : D.Point → ℝ) : Prop :=
  ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H ∧ ∀ z, Γ.observableRate H z = 0

/-- The configuration-level observable rate is the rate of the associated evolution model. -/
@[simp] theorem toEvolutionModel_observableRate (H : D.Point → ℝ) (z : D.Point) :
    Γ.toEvolutionModel.observableRate H z = Γ.observableRate H z := rfl

/-- The configuration-level first-integral predicate adds no condition to the generic one. -/
@[simp] theorem toEvolutionModel_isFirstIntegral_iff (H : D.Point → ℝ) :
    Γ.toEvolutionModel.IsFirstIntegral H ↔ Γ.IsFirstIntegral H := Iff.rfl

/-- For a second-order law, the generic characterization applies to every normalized
time–state motion without requiring a separately supplied configuration history. -/
theorem firstIntegral_iff_constant_on_evolution_motions (H : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) :
    Γ.IsFirstIntegral H ↔ ∀ (I : TimeInterval) (η : Γ.toEvolutionModel.Motion I),
      ∀ s t, H (η.curve s) = H (η.curve t) :=
  Γ.toEvolutionModel.firstIntegral_iff_constant_on_motions H hH

theorem observableRate_on_motion (H : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ) (t : I.Point) :
    TimeInterval.scalarDeriv (H ∘ γ.stateHistory) t = Γ.observableRate H (γ.stateHistory t) := by
  have h := mfderiv_comp_apply t (hH.mdifferentiable (by norm_num) (γ.stateHistory t))
    (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
  change TimeInterval.scalarDeriv (H ∘ γ.stateHistory) t =
    D.scalarRate H (γ.stateHistory t) (γ.stateTangent t) at h
  rw [show γ.stateTangent t = Γ.toFun (γ.stateHistory t) from hγ t] at h
  exact h

/-- Second-order specialization of `prop:first-integral`, quantified over all intervals and motions. -/
theorem firstIntegral_iff_constant_on_motions (H : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) :
    Γ.IsFirstIntegral H ↔ ∀ (I : TimeInterval) (γ : AdmissibleHistory D I),
      γ.IsMotion Γ → ∀ s t, H (γ.stateHistory s) = H (γ.stateHistory t) := by
  constructor
  · intro h I γ hγ
    apply (TimeInterval.scalarDeriv_zero_iff_constant _ (hH.comp γ.stateHistory_contMDiff)).mp
    intro t
    rw [Γ.observableRate_on_motion H hH γ hγ t]
    exact h.2 _
  · intro h
    refine ⟨hH, fun z => ?_⟩
    obtain ⟨I, γ, t, ht⟩ := exists_motion_through (MechanicalModel.mk Q D Γ) z
    have hd := (TimeInterval.scalarDeriv_zero_iff_constant _
      (hH.comp γ.admissibleHistory.stateHistory_contMDiff)).mpr
      (h I γ.admissibleHistory γ.equation)
    have hh := hd t
    rw [Γ.observableRate_on_motion H hH γ.admissibleHistory γ.equation t, ht] at hh
    exact hh

end SecondOrderField

end AOCM
