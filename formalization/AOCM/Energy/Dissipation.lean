/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.FirstIntegral
public import AOCM.Evolution.Dissipation
public import AOCM.Kinematics.HistoryRigidity

/-!
# Energy return under strict dissipation

The general energy-return theorem lives in `AOCM.Evolution.Dissipation`.
Here a second-order interpretation and the condition that zero loss forces
zero velocity imply a constant configuration. Time-independent energy then
rules out nonconstant periodic position–velocity histories.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.SecondOrderField

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (Γ : SecondOrderField D)

/-- The general energy-return obstruction specialized to a configuration motion. -/
theorem dissipation_zero_on_Icc_of_energy_eq (H δ : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, Γ.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ)
    (s t : I.Point) (hst : s.val < t.val)
    (hreturn : H (γ.stateHistory s) = H (γ.stateHistory t)) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → δ (γ.stateHistory u) = 0 :=
  Γ.toEvolutionModel.dissipation_zero_on_Icc_of_energy_eq H δ hH hδ hbalance hnonneg
    { curve := ⟨γ.stateHistory, γ.stateHistory_contMDiff⟩
      equation := hγ
      time_eq := γ.stateHistory_time } s t hst hreturn

/-- Under strict dissipation, equal endpoint energies force a constant configuration on
the intervening segment. The energy need not be autonomous or bounded below. -/
theorem configuration_constant_on_Icc_of_energy_eq (H δ : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, Γ.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    (hrest : ∀ z, δ z = 0 → D.velocity z = 0)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ)
    (s t : I.Point) (hst : s.val < t.val)
    (hreturn : H (γ.stateHistory s) = H (γ.stateHistory t)) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ.history u = γ.history s := by
  apply γ.history.constant_on_Icc_of_velocity_eq_zero s t hst
  intro u hsu hut
  exact hrest (γ.stateHistory u)
    (Γ.dissipation_zero_on_Icc_of_energy_eq H δ hH hδ hbalance hnonneg
      γ hγ s t hst hreturn u hsu.le hut.le)

/-- Return to the same position–velocity state gives energy return when the energy is
independent of time. No time-independence assumption on the evolution law is needed. -/
theorem configuration_constant_on_Icc_of_state_return (H δ : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, Γ.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    (hrest : ∀ z, δ z = 0 → D.velocity z = 0)
    (hAut : ∀ z w : D.Point, z.val.2 = w.val.2 → H z = H w)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ)
    (s t : I.Point) (hst : s.val < t.val)
    (hreturn : (γ.history.stateHistory s).2 = (γ.history.stateHistory t).2) :
    ∀ u : I.Point, s.val ≤ u.val → u.val ≤ t.val → γ.history u = γ.history s :=
  Γ.configuration_constant_on_Icc_of_energy_eq H δ hH hδ hbalance hnonneg hrest
    γ hγ s t hst (hAut _ _ hreturn)

/-- A positive-period position–velocity history on all real times is constant under strict
dissipation and time-independent energy. This excludes nonconstant periodic motion, not
arbitrary trajectories on a finite interval or convergence to rest. -/
theorem configuration_constant_of_periodic_state (H δ : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, Γ.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    (hrest : ∀ z, δ z = 0 → D.velocity z = 0)
    (hAut : ∀ z w : D.Point, z.val.2 = w.val.2 → H z = H w)
    (γ : AdmissibleHistory D TimeInterval.all) (hγ : γ.IsMotion Γ)
    (T : ℝ) (hT : 0 < T)
    (hperiodic : ∀ r : ℝ,
      (γ.history.stateHistory ⟨r + T, Set.mem_univ _⟩).2 =
        (γ.history.stateHistory ⟨r, Set.mem_univ _⟩).2) :
    ∀ s t, γ.history s = γ.history t := by
  apply γ.history.constant_of_velocity_eq_zero
  intro s
  let t : TimeInterval.all.Point := ⟨s.val + T, Set.mem_univ _⟩
  have hst : s.val < t.val := by dsimp [t]; linarith
  have hreturn : H (γ.stateHistory s) = H (γ.stateHistory t) :=
    hAut _ _ (hperiodic s.val).symm
  exact hrest (γ.stateHistory s)
    (Γ.dissipation_zero_on_Icc_of_energy_eq H δ hH hδ hbalance hnonneg
      γ hγ s t hst hreturn s le_rfl hst.le)

/-- `cor:no-periodic-dissipation` with an explicit factorization of energy through the tangent bundle.
No regularity of the factor is assumed beyond the stated C¹ regularity of its restriction. -/
theorem configuration_constant_of_periodic_state_of_factorization (H δ : D.Point → ℝ)
    (hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 H) (hδ : Continuous δ)
    (hbalance : ∀ z, Γ.observableRate H z = -δ z) (hnonneg : ∀ z, 0 ≤ δ z)
    (hrest : ∀ z, δ z = 0 → D.velocity z = 0)
    (Ebar : Q.KinematicState → ℝ) (hfactor : ∀ z : D.Point, H z = Ebar z.val.2)
    (γ : AdmissibleHistory D TimeInterval.all) (hγ : γ.IsMotion Γ)
    (T : ℝ) (hT : 0 < T)
    (hperiodic : ∀ r : ℝ,
      (γ.history.stateHistory ⟨r + T, Set.mem_univ _⟩).2 =
        (γ.history.stateHistory ⟨r, Set.mem_univ _⟩).2) :
    ∀ s t, γ.history s = γ.history t := by
  apply Γ.configuration_constant_of_periodic_state H δ hH hδ hbalance hnonneg hrest
    (fun z w h => ?_) γ hγ T hT hperiodic
  rw [hfactor z, hfactor w, h]

end AOCM.SecondOrderField
