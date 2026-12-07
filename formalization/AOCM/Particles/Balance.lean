/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Basic

/-!
# Particle interactions, momentum, center of mass and kinetic balances
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM



namespace Particles

variable {N d : ℕ}

abbrev ReferencePointHistory (I : TimeInterval) (d : ℕ) :=
  ContMDiffMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space d) I.Point (Space d) 1

/-- Angular momentum about a reference-point history: arbitrary C² particle history and C¹ reference point, without dynamics. -/
def angularMomentumAbout {I : TimeInterval} (m : Fin N → ℝ)
    (γ : ConfigurationHistory (Configuration N d) I) (R : ReferencePointHistory I d) (t : I.Point) :
    Bivector d :=
  ∑ i, wedge (component N d i (γ t) - R t)
    (m i • component N d i (IntervalCoordinates.velocity γ t))

/-- External and pair-force decomposition. The unused diagonal is extended by zero, so sums run over all labels. -/
structure Interaction (P : Model N d) where
  external : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d)
    P.domain.Point (Space d) 1
  pair : Fin N → Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d)
    P.domain.Point (Space d) 1
  diagonal_zero : ∀ i z, pair i i z = 0
  equation : ∀ i z, P.force i z = external i z + ∑ j, pair i j z

namespace Interaction

variable {P : Model N d} (F : Interaction P)

/-- Newton’s third law: pairwise reciprocity; it is not inferred from the net-force equation. -/
def Reciprocal : Prop := ∀ i j z, F.pair i j z = -F.pair j i z

/-- Central pair forces: centrality in the actual exterior square, in every spatial dimension. -/
def Central : Prop := ∀ i j z, wedge (P.position i z - P.position j z) (F.pair i j z) = 0

def resultant (z : P.domain.Point) : Space d := ∑ i, F.external i z
def torque (z : P.domain.Point) : Bivector d := ∑ i, wedge (P.position i z) (F.external i z)

/-- Reciprocal internal forces cancel in the total resultant. -/
theorem sum_force_eq_resultant (hF : F.Reciprocal) (z : P.domain.Point) :
    ∑ i, P.force i z = F.resultant z := by
  have hn : (∑ i, ∑ j, F.pair i j z) = -(∑ i, ∑ j, F.pair i j z) := by
    calc
      _ = ∑ i, ∑ j, -F.pair j i z := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hF i j z)
      _ = -(∑ i, ∑ j, F.pair i j z) := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  have hz : (∑ i, ∑ j, F.pair i j z) = 0 := by
    have ht : (2 : ℝ) • (∑ i, ∑ j, F.pair i j z) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hn
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  simp only [F.equation, Finset.sum_add_distrib, hz, add_zero, resultant]

/-- Reciprocal central pair forces cancel in the total torque. -/
theorem sum_torque_eq_torque (hF : F.Reciprocal) (hc : F.Central) (z : P.domain.Point) :
    ∑ i, wedge (P.position i z) (P.force i z) = F.torque z := by
  have hp (i j : Fin N) : wedge (P.position i z) (F.pair i j z) =
      -wedge (P.position j z) (F.pair j i z) := by
    have h := hc i j z
    rw [wedge_sub_left] at h
    rw [hF j i z, wedge_neg_right, neg_neg]
    exact sub_eq_zero.mp h
  have hn : (∑ i, ∑ j, wedge (P.position i z) (F.pair i j z)) =
      -(∑ i, ∑ j, wedge (P.position i z) (F.pair i j z)) := by
    calc
      _ = ∑ i, ∑ j, -wedge (P.position j z) (F.pair j i z) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => hp i j)
      _ = _ := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  have hz : (∑ i, ∑ j, wedge (P.position i z) (F.pair i j z)) = 0 := by
    have ht : (2 : ℝ) • (∑ i, ∑ j, wedge (P.position i z) (F.pair i j z)) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hn
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  simp only [F.equation, wedge_add_right, wedge_sum_right, Finset.sum_add_distrib,
    hz, add_zero, torque]

/-- Reciprocal pair forces contribute power through relative particle velocities. -/
theorem sum_pair_power (hF : F.Reciprocal) (z : P.domain.Point) (v : Fin N → Space d) :
    (∑ i, ∑ j, inner ℝ (F.pair i j z) (v i)) =
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        inner ℝ (F.pair i j z) (v i - v j) := by
  have split (i j : Fin N) : inner ℝ (F.pair i j z) (v i) =
      (if i < j then inner ℝ (F.pair i j z) (v i) else 0) +
      (if j < i then inner ℝ (F.pair i j z) (v i) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h]
    · subst j
      simp [F.diagonal_zero]
    · simp [h, not_lt_of_gt h]
  calc
    _ = (∑ i, ∑ j, if i < j then inner ℝ (F.pair i j z) (v i) else 0) +
        ∑ i, ∑ j, if j < i then inner ℝ (F.pair i j z) (v i) else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => split i j)
    _ = (∑ i, ∑ j, if i < j then inner ℝ (F.pair i j z) (v i) else 0) +
        ∑ i, ∑ j, if i < j then inner ℝ (F.pair j i z) (v j) else 0 := by
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [ite_eq_left hij, hF j i z, inner_neg_left]
        rw [inner_sub_right, sub_eq_add_neg]
      · simp [hij]

end Interaction

namespace Model

variable (P : Model N d)

def totalMass : ℝ := ∑ i, P.mass i

theorem totalMass_positive : 0 < P.totalMass := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp P.positive_particles
  exact Finset.sum_pos (fun i _ => P.mass_positive i) Finset.univ_nonempty

/-- Total linear momentum. -/
def linearMomentum (z : P.domain.Point) : Space d := ∑ i, P.mass i • P.velocity i z

/-- The constant linear map that sums the particle momenta. -/
def momentumMap : ConfigurationSpace N d →L[ℝ] Space d :=
  ∑ i, P.mass i • component N d i

@[simp] theorem momentumMap_apply (v : ConfigurationSpace N d) :
    P.momentumMap v = ∑ i, P.mass i • component N d i v := by
  simp [momentumMap]

/-- Center of mass, as a continuous linear map in Cartesian representatives. -/
def centerOfMass : ConfigurationSpace N d →L[ℝ] Space d :=
  P.totalMass⁻¹ • ∑ i, P.mass i • component N d i

/-- Total angular momentum, valued in mathlib's exterior square. -/
def angularMomentum (z : P.domain.Point) : Bivector d :=
  ∑ i, wedge (P.position i z) (P.mass i • P.velocity i z)

/-- The bilinear angular-momentum observation in Cartesian representatives. -/
def angularMap : ConfigurationSpace N d →L[ℝ] ConfigurationSpace N d →L[ℝ] Bivector d :=
  ∑ i, (wedgeCLM d).bilinearComp (component N d i) (P.mass i • component N d i)

@[simp] theorem angularMap_apply (q v : ConfigurationSpace N d) :
    P.angularMap q v = ∑ i, wedge (component N d i q) (P.mass i • component N d i v) := by
  simp [angularMap, wedge_smul_right]

@[simp] theorem angularMap_self (v : ConfigurationSpace N d) : P.angularMap v v = 0 := by
  simp [angularMap_apply, wedge_smul_right]

theorem linearMomentum_regular :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Space d) 1 P.linearMomentum := by
  have hv : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d) 1
      (fun z : P.domain.Point => (show ConfigurationSpace N d from P.domain.velocity z)) := by
    let : ChartedSpace (ModelProd ℝ (ModelProd (ConfigurationSpace N d)
        (ConfigurationSpace N d))) P.domain.Point :=
      inferInstanceAs (ChartedSpace (ModelProd ℝ (ModelProd (Configuration N d).ModelSpace
        (Configuration N d).ModelSpace)) P.domain.Point)
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConfigurationSpace N d).tangent)
      𝓘(ℝ, ConfigurationSpace N d) 1 _
    exact (contMDiff_snd_tangentBundle_modelSpace (ConfigurationSpace N d)
      𝓘(ℝ, ConfigurationSpace N d)).comp (contMDiff_snd.comp contMDiff_subtype_val)
  have he : P.linearMomentum = fun z => P.momentumMap (P.domain.velocity z) := by
    funext z
    exact (P.momentumMap_apply _).symm
  rw [he]
  exact P.momentumMap.contMDiff.comp hv

/-- The rate of momentum is the mass-weighted sum of actual accelerations. -/
theorem linearMomentum_rate {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (t : I.Point) :
    IntervalCoordinates.rate (P.linearMomentum ∘ γ.stateHistory) t =
      ∑ i, P.mass i • component N d i (IntervalCoordinates.acceleration γ.history t) := by
  have he : P.linearMomentum ∘ γ.stateHistory =
      P.momentumMap ∘ IntervalCoordinates.velocity γ.history := by
    funext s
    change (∑ i, P.mass i • component N d i (γ.history.velocity s)) = _
    exact (P.momentumMap_apply _).symm
  rw [he, ← P.momentumMap_apply]
  exact (IntervalCoordinates.linearMap_mfderiv (IntervalCoordinates.velocity γ.history)
    (IntervalCoordinates.velocity_contMDiff γ.history) P.momentumMap t).symm

theorem angularMomentum_regular :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Bivector d) 1 P.angularMomentum := by
  have hv : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d) 1
      (fun z : P.domain.Point => (show ConfigurationSpace N d from P.domain.velocity z)) := by
    let : ChartedSpace (ModelProd ℝ (ModelProd (ConfigurationSpace N d)
        (ConfigurationSpace N d))) P.domain.Point :=
      inferInstanceAs (ChartedSpace (ModelProd ℝ (ModelProd (Configuration N d).ModelSpace
        (Configuration N d).ModelSpace)) P.domain.Point)
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConfigurationSpace N d).tangent)
      𝓘(ℝ, ConfigurationSpace N d) 1 _
    exact (contMDiff_snd_tangentBundle_modelSpace (ConfigurationSpace N d)
      𝓘(ℝ, ConfigurationSpace N d)).comp (contMDiff_snd.comp contMDiff_subtype_val)
  have he : P.angularMomentum = fun z =>
      P.angularMap (P.domain.configuration z) (P.domain.velocity z) := by
    funext z
    exact (P.angularMap_apply _ _).symm
  rw [he]
  exact (P.angularMap.contMDiff.comp
    (P.domain.configuration_smooth.of_le (by simp))).clm_apply hv

/-- The angular-momentum derivative before imposing an equation of motion. -/
theorem angularMomentum_rate {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (t : I.Point) :
    IntervalCoordinates.rate (P.angularMomentum ∘ γ.stateHistory) t =
      ∑ i, wedge (component N d i (γ.history t))
        (P.mass i • component N d i (IntervalCoordinates.acceleration γ.history t)) := by
  have he : P.angularMomentum ∘ γ.stateHistory = fun s =>
      P.angularMap (γ.history s) (IntervalCoordinates.velocity γ.history s) := by
    funext s
    exact (P.angularMap_apply _ _).symm
  rw [he, IntervalCoordinates.rate_bilinear P.angularMap γ.history
    (IntervalCoordinates.velocity γ.history) (γ.history.contMDiff.of_le (by norm_num))
    (IntervalCoordinates.velocity_contMDiff γ.history)]
  change P.angularMap (IntervalCoordinates.velocity γ.history t)
    (IntervalCoordinates.velocity γ.history t) +
    P.angularMap (γ.history t) (IntervalCoordinates.acceleration γ.history t) = _
  rw [P.angularMap_self, zero_add, P.angularMap_apply]

/-- Linear-momentum balance: only the external resultant survives reciprocity. -/
theorem linearMomentum_balance (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    IntervalCoordinates.rate (P.linearMomentum ∘ γ.stateHistory) t = F.resultant (γ.stateHistory t) := by
  rw [P.linearMomentum_rate γ t]
  simp_rw [(P.newton_second_law γ).mp hγ t]
  exact F.sum_force_eq_resultant hF _

/-- Conservation of total linear momentum under zero external resultant. -/
theorem linearMomentum_conserved (F : Interaction P) (hF : F.Reciprocal)
    (hext : ∀ z, F.resultant z = 0) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) :
    ∀ s t, P.linearMomentum (γ.stateHistory s) = P.linearMomentum (γ.stateHistory t) := by
  apply (IntervalCoordinates.rate_zero_iff_constant _
    (P.linearMomentum_regular.comp γ.stateHistory_contMDiff)).mp
  intro t
  exact (P.linearMomentum_balance F hF γ hγ t).trans (hext _)

def centerHistory {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    IntervalCoordinates.History I (Space d) :=
  ⟨fun t => P.centerOfMass (γ.history t), P.centerOfMass.contMDiff.comp γ.history.contMDiff⟩

/-- The center-of-mass acceleration is the external resultant divided by total mass. -/
theorem centerOfMass_balance (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    P.totalMass • IntervalCoordinates.acceleration (P.centerHistory γ) t =
      F.resultant (γ.stateHistory t) := by
  have hv : IntervalCoordinates.velocity (P.centerHistory γ) =
      P.centerOfMass ∘ IntervalCoordinates.velocity γ.history := by
    funext s
    exact (IntervalCoordinates.linearMap_mfderiv (E := ConfigurationSpace N d) γ.history
      (γ.history.contMDiff.of_le (by norm_num)) P.centerOfMass s).symm
  have ha : IntervalCoordinates.acceleration (P.centerHistory γ) t =
      P.centerOfMass (IntervalCoordinates.acceleration γ.history t) := by
    unfold IntervalCoordinates.acceleration
    rw [hv]
    exact (IntervalCoordinates.linearMap_mfderiv (IntervalCoordinates.velocity γ.history)
      (IntervalCoordinates.velocity_contMDiff γ.history) P.centerOfMass t).symm
  rw [ha]
  change P.totalMass • (P.totalMass⁻¹ •
    P.momentumMap (IntervalCoordinates.acceleration γ.history t)) = _
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt P.totalMass_positive), one_smul,
    P.momentumMap_apply]
  rw [← P.linearMomentum_rate γ t]
  exact P.linearMomentum_balance F hF γ hγ t

/-- Angular-momentum balance: centrality cancels pair torques in addition to reciprocal forces. -/
theorem angularMomentum_balance (F : Interaction P) (hF : F.Reciprocal) (hc : F.Central)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    IntervalCoordinates.rate (P.angularMomentum ∘ γ.stateHistory) t = F.torque (γ.stateHistory t) := by
  rw [P.angularMomentum_rate γ t]
  simp_rw [(P.newton_second_law γ).mp hγ t]
  exact F.sum_torque_eq_torque hF hc _

/-- Conservation of total angular momentum under zero external torque. -/
theorem angularMomentum_conserved (F : Interaction P) (hF : F.Reciprocal) (hc : F.Central)
    (hext : ∀ z, F.torque z = 0) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) :
    ∀ s t, P.angularMomentum (γ.stateHistory s) = P.angularMomentum (γ.stateHistory t) := by
  apply (IntervalCoordinates.rate_zero_iff_constant _
    (P.angularMomentum_regular.comp γ.stateHistory_contMDiff)).mp
  intro t
  exact (P.angularMomentum_balance F hF hc γ hγ t).trans (hext _)

/-- Center-of-mass velocity. -/
def centerVelocity (z : P.domain.Point) : Space d := P.totalMass⁻¹ • P.linearMomentum z

/-- Center-of-mass kinetic energy. -/
def centerKineticEnergy (z : P.domain.Point) : ℝ := (1 / 2 : ℝ) * P.totalMass * ‖P.centerVelocity z‖ ^ 2

/-- Kinetic energy of motion relative to the center of mass. -/
def relativeKineticEnergy (z : P.domain.Point) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, P.mass i * ‖P.velocity i z - P.centerVelocity z‖ ^ 2

/-- The center velocity has exactly the total linear momentum. -/
theorem totalMass_smul_centerVelocity (z : P.domain.Point) :
    P.totalMass • P.centerVelocity z = P.linearMomentum z := by
  rw [centerVelocity, smul_smul, mul_inv_cancel₀ (ne_of_gt P.totalMass_positive), one_smul]

/-- The particle mass metric gives the usual sum of kinetic energies. -/
theorem kineticEnergy_eq_sum (z : P.domain.Point) :
    P.newtonianModel.massMetric.kineticEnergy P.domain z =
      (1 / 2 : ℝ) * ∑ i, P.mass i * ‖P.velocity i z‖ ^ 2 := by
  change (1 / 2 : ℝ) * (massMetric N d P.mass P.mass_positive).form
    (P.domain.configuration z) (P.domain.velocity z) (P.domain.velocity z) = _
  rw [massMetric_apply]
  simp only [real_inner_self_eq_norm_sq, velocity]

/-- König’s kinetic-energy decomposition: no force, reciprocity or centrality premise is required. -/
theorem konig (z : P.domain.Point) :
    P.newtonianModel.massMetric.kineticEnergy P.domain z =
      P.centerKineticEnergy z + P.relativeKineticEnergy z := by
  have hm : (∑ i, P.mass i * inner ℝ (P.velocity i z) (P.centerVelocity z)) =
      P.totalMass * ‖P.centerVelocity z‖ ^ 2 := by
    calc
      _ = inner ℝ (P.linearMomentum z) (P.centerVelocity z) := by
        simp [linearMomentum, sum_inner, real_inner_smul_left]
      _ = _ := by
        rw [← P.totalMass_smul_centerVelocity z, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
  rw [P.kineticEnergy_eq_sum]
  simp only [centerKineticEnergy, relativeKineticEnergy, norm_sub_sq_real]
  simp_rw [mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htwo : (∑ i, P.mass i * (2 * inner ℝ (P.velocity i z) (P.centerVelocity z))) =
      2 * (∑ i, P.mass i * inner ℝ (P.velocity i z) (P.centerVelocity z)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [htwo, hm, ← Finset.sum_mul]
  change _ = (1 / 2 : ℝ) * P.totalMass * ‖P.centerVelocity z‖ ^ 2 +
    (1 / 2 : ℝ) * ((_ - 2 * (P.totalMass * ‖P.centerVelocity z‖ ^ 2)) +
      P.totalMass * ‖P.centerVelocity z‖ ^ 2)
  ring

theorem centerVelocity_regular :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Space d) 1 P.centerVelocity := by
  have hc : ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, ℝ) 1
      (fun _ : P.domain.Point => P.totalMass⁻¹) := contMDiff_const
  exact hc.smul P.linearMomentum_regular

/-- The center kinetic energy is a quadratic function of the center velocity. -/
theorem centerKineticEnergy_regular :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, ℝ) 1 P.centerKineticEnergy := by
  have he : P.centerKineticEnergy = fun z => (1 / 2 : ℝ) * P.totalMass *
      inner ℝ (P.centerVelocity z) (P.centerVelocity z) := by
    funext z
    rw [real_inner_self_eq_norm_sq]
    rfl
  rw [he]
  have hi : ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, ℝ) 1
      (fun z => inner ℝ (P.centerVelocity z) (P.centerVelocity z)) :=
    ((innerSL ℝ).contMDiff.comp P.centerVelocity_regular).clm_apply P.centerVelocity_regular
  have hc : ContDiff ℝ 1 (fun x : ℝ => (1 / 2 : ℝ) * P.totalMass * x) :=
    contDiff_const.mul contDiff_id
  exact hc.contMDiff.comp hi

/-- The center velocity changes by external resultant divided by total mass. -/
theorem centerVelocity_balance (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    IntervalCoordinates.rate (P.centerVelocity ∘ γ.stateHistory) t =
      P.totalMass⁻¹ • F.resultant (γ.stateHistory t) := by
  have hp := P.linearMomentum_regular.comp γ.stateHistory_contMDiff
  have h := (IntervalCoordinates.linearMap_mfderiv (P.linearMomentum ∘ γ.stateHistory)
    hp (P.totalMass⁻¹ • ContinuousLinearMap.id ℝ (Space d)) t).symm
  change IntervalCoordinates.rate (P.centerVelocity ∘ γ.stateHistory) t =
    P.totalMass⁻¹ • IntervalCoordinates.rate (P.linearMomentum ∘ γ.stateHistory) t at h
  rw [h, P.linearMomentum_balance F hF γ hγ t]

/-- The center kinetic-energy rate is external resultant power at center velocity. -/
theorem centerKineticEnergy_balance (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    TimeInterval.scalarDeriv (P.centerKineticEnergy ∘ γ.stateHistory) t =
      inner ℝ (F.resultant (γ.stateHistory t)) (P.centerVelocity (γ.stateHistory t)) := by
  let B := ((1 / 2 : ℝ) * P.totalMass) • (innerSL ℝ (E := Space d))
  have he : P.centerKineticEnergy ∘ γ.stateHistory = fun s =>
      B (P.centerVelocity (γ.stateHistory s)) (P.centerVelocity (γ.stateHistory s)) := by
    funext s
    simp [B, centerKineticEnergy]
  rw [he]
  change IntervalCoordinates.rate
    (fun s => B ((P.centerVelocity ∘ γ.stateHistory) s)
      ((P.centerVelocity ∘ γ.stateHistory) s)) t = _
  rw [IntervalCoordinates.rate_bilinear B _ _
    (P.centerVelocity_regular.comp γ.stateHistory_contMDiff)
    (P.centerVelocity_regular.comp γ.stateHistory_contMDiff),
    P.centerVelocity_balance F hF γ hγ t]
  change (1 / 2 : ℝ) * P.totalMass *
      inner ℝ (P.totalMass⁻¹ • F.resultant (γ.stateHistory t))
        (P.centerVelocity (γ.stateHistory t)) +
    (1 / 2 : ℝ) * P.totalMass *
      inner ℝ (P.centerVelocity (γ.stateHistory t))
        (P.totalMass⁻¹ • F.resultant (γ.stateHistory t)) = _
  rw [real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P.centerVelocity _)]
  field_simp [ne_of_gt P.totalMass_positive]
  ring

/-- Total kinetic power is the sum of the powers of the net particle forces. -/
theorem kineticEnergy_balance {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    TimeInterval.scalarDeriv
      (P.newtonianModel.massMetric.kineticEnergy P.domain ∘ γ.stateHistory) t =
      ∑ i, inner ℝ (P.force i (γ.stateHistory t)) (P.velocity i (γ.stateHistory t)) := by
  have h := P.newtonianModel.massMetric.work_energy_on_motion
    P.newtonianModel.connection P.newtonianModel.force
    (massMetric_compatible N d P.mass P.mass_positive) γ hγ t
  change TimeInterval.scalarDeriv
      (P.newtonianModel.massMetric.kineticEnergy P.domain ∘ γ.stateHistory) t =
    forceCovector (fun i => P.force i (γ.stateHistory t))
      (show ConfigurationSpace N d from γ.history.velocity t) at h
  rw [forceCovector_apply] at h
  exact h

/-- Relative kinetic-energy balance: internal pair work remains even under reciprocity. -/
theorem relativeKineticEnergy_balance (F : Interaction P) (hF : F.Reciprocal)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    TimeInterval.scalarDeriv (P.relativeKineticEnergy ∘ γ.stateHistory) t =
      (∑ i, inner ℝ (F.external i (γ.stateHistory t))
        (P.velocity i (γ.stateHistory t) - P.centerVelocity (γ.stateHistory t))) +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        inner ℝ (F.pair i j (γ.stateHistory t))
          (P.velocity i (γ.stateHistory t) - P.velocity j (γ.stateHistory t)) := by
  have he : P.relativeKineticEnergy ∘ γ.stateHistory = fun s =>
      P.newtonianModel.massMetric.kineticEnergy P.domain (γ.stateHistory s) -
        P.centerKineticEnergy (γ.stateHistory s) := by
    funext s
    rw [P.konig]
    simp
  have hT := (P.newtonianModel.massMetric.kineticEnergy_smooth.of_le
    (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp γ.stateHistory_contMDiff
  have hC := P.centerKineticEnergy_regular.comp γ.stateHistory_contMDiff
  rw [he]
  change IntervalCoordinates.rate _ t = _
  erw [IntervalCoordinates.rate_sub _ _ hT hC]
  change TimeInterval.scalarDeriv
      (P.newtonianModel.massMetric.kineticEnergy P.domain ∘ γ.stateHistory) t -
    TimeInterval.scalarDeriv (P.centerKineticEnergy ∘ γ.stateHistory) t = _
  rw [P.kineticEnergy_balance γ hγ t, P.centerKineticEnergy_balance F hF γ hγ t]
  simp only [F.equation, inner_add_left, sum_inner, Finset.sum_add_distrib]
  rw [F.sum_pair_power hF]
  simp only [Interaction.resultant, sum_inner, inner_sub_right, Finset.sum_sub_distrib]
  ring

/-- Angular momentum about a reference point: use absolute particle momentum about the supplied reference point. -/
def angularMomentumAbout {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (R : ReferencePointHistory I d) : I.Point → Bivector d :=
  Particles.angularMomentumAbout P.mass γ.history R

def centerReferencePoint {I : TimeInterval} (γ : AdmissibleHistory P.domain I) : ReferencePointHistory I d :=
  ⟨P.centerHistory γ, (P.centerHistory γ).contMDiff.of_le (by norm_num)⟩

/-- Changing the reference point subtracts its exterior product with total momentum. -/
theorem angularMomentumAbout_eq {I : TimeInterval} (γ : AdmissibleHistory P.domain I)
    (R : ReferencePointHistory I d) (t : I.Point) :
    P.angularMomentumAbout γ R t = P.angularMomentum (γ.stateHistory t) -
      wedge (R t) (P.linearMomentum (γ.stateHistory t)) := by
  simp only [angularMomentumAbout, Particles.angularMomentumAbout,
    wedge_sub_left, Finset.sum_sub_distrib]
  rw [← wedge_sum_right]
  rfl

/-- Moving-reference-point angular-momentum balance: a moving origin contributes its velocity crossed with total momentum. -/
theorem angularMomentumAbout_balance (F : Interaction P) (hF : F.Reciprocal) (hc : F.Central)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law)
    (R : ReferencePointHistory I d) (t : I.Point) :
    IntervalCoordinates.rate (P.angularMomentumAbout γ R) t =
      (∑ i, wedge (P.position i (γ.stateHistory t) - R t) (F.external i (γ.stateHistory t))) -
      wedge (IntervalCoordinates.rate R t) (P.linearMomentum (γ.stateHistory t)) := by
  have he : P.angularMomentumAbout γ R = fun s => P.angularMomentum (γ.stateHistory s) -
      wedge (R s) (P.linearMomentum (γ.stateHistory s)) := funext (P.angularMomentumAbout_eq γ R)
  have hL := P.angularMomentum_regular.comp γ.stateHistory_contMDiff
  have hp := P.linearMomentum_regular.comp γ.stateHistory_contMDiff
  have hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Bivector d) 1
      (fun s => wedge (R s) (P.linearMomentum (γ.stateHistory s))) :=
    ((wedgeCLM d).contMDiff.comp R.contMDiff).clm_apply hp
  rw [he]
  erw [IntervalCoordinates.rate_sub _ _ hL hR]
  change IntervalCoordinates.rate (P.angularMomentum ∘ γ.stateHistory) t -
    IntervalCoordinates.rate (fun s => wedgeCLM d (R s)
      ((P.linearMomentum ∘ γ.stateHistory) s)) t = _
  rw [IntervalCoordinates.rate_bilinear (wedgeCLM d) R
    (P.linearMomentum ∘ γ.stateHistory) R.contMDiff hp,
    P.angularMomentum_balance F hF hc γ hγ t, P.linearMomentum_balance F hF γ hγ t]
  simp only [wedgeCLM_apply, wedge_sub_left, Finset.sum_sub_distrib, ← wedge_sum_right]
  change F.torque (γ.stateHistory t) -
    (wedge (IntervalCoordinates.rate R t) (P.linearMomentum (γ.stateHistory t)) +
      wedge (R t) (F.resultant (γ.stateHistory t))) =
    F.torque (γ.stateHistory t) - wedge (R t) (F.resultant (γ.stateHistory t)) -
      wedge (IntervalCoordinates.rate R t) (P.linearMomentum (γ.stateHistory t))
  abel

/-- Angular-momentum balance about the center of mass: the transport term vanishes at the center of mass. -/
theorem angularMomentumAbout_center_balance (F : Interaction P) (hF : F.Reciprocal) (hc : F.Central)
    {I : TimeInterval} (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) (t : I.Point) :
    IntervalCoordinates.rate (P.angularMomentumAbout γ (P.centerReferencePoint γ)) t =
      ∑ i, wedge (P.position i (γ.stateHistory t) - P.centerOfMass (γ.history t))
        (F.external i (γ.stateHistory t)) := by
  have hv : IntervalCoordinates.rate (P.centerReferencePoint γ) t =
      P.totalMass⁻¹ • P.linearMomentum (γ.stateHistory t) := by
    have h := (IntervalCoordinates.linearMap_mfderiv (E := ConfigurationSpace N d)
      γ.history (γ.history.contMDiff.of_le (by norm_num)) P.centerOfMass t).symm
    change IntervalCoordinates.rate (P.centerReferencePoint γ) t =
      P.centerOfMass (IntervalCoordinates.velocity γ.history t) at h
    rw [h]
    change P.totalMass⁻¹ • P.momentumMap (IntervalCoordinates.velocity γ.history t) = _
    rw [P.momentumMap_apply]
    rfl
  rw [P.angularMomentumAbout_balance F hF hc γ hγ, hv, wedge_smul_left,
    wedge_self, smul_zero, sub_zero]
  rfl

end Model

end Particles

end AOCM
