/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.LegendreCorrespondence
public import AOCM.Lagrangian.Natural

/-!
# Natural Hamiltonians and Newtonian correspondence
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q) (U : SmoothPotential Q)

omit U in
/-- The mass metric identifies the full velocity and momentum domains by a smooth inverse pair. -/
def fullLegendreDiffeomorph :
    Diffeomorph Q.evolutionModel Q.extendedPhaseModel
      (Examples.fullDomain Q).Point (PhaseDomain.full Q).Point ∞ where
  toFun z := ⟨(z.val.1, ⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩), Set.mem_univ _⟩
  invFun w := ⟨Q.state w.val.1 w.val.2.proj (g.sharp w.val.2.proj w.val.2.snd), Set.mem_univ _⟩
  left_inv z := by
    apply Subtype.ext
    change Q.state z.val.1 z.val.2.proj (g.sharp z.val.2.proj (g.flat z.val.2.proj z.val.2.snd)) = z.val
    rw [g.sharp_flat]
    rfl
  right_inv w := by
    apply Subtype.ext
    change (w.val.1, ⟨w.val.2.proj, g.flat w.val.2.proj (g.sharp w.val.2.proj w.val.2.snd)⟩) = w.val
    rw [g.flat_sharp]
  contMDiff_toFun := by
    have h := (Examples.fullDomain Q).time_smooth.prodMk
      ((g.regular.comp (Examples.fullDomain Q).configuration_smooth).clm_bundle_apply
        (Examples.fullDomain Q).velocity_smooth)
    intro z
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ z).mp (h z)
  contMDiff_invFun := by
    have ht : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
        (fun w : (PhaseDomain.full Q).Point => w.val.1) :=
      contMDiff_fst.comp contMDiff_subtype_val
    have hp : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞
        (fun w : (PhaseDomain.full Q).Point => w.val.2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    have hq : ContMDiff Q.extendedPhaseModel Q.model ∞
        (fun w : (PhaseDomain.full Q).Point => w.val.2.proj) :=
      (Bundle.contMDiff_proj Q.Covector).comp hp
    have h := ht.prodMk ((g.sharp_smooth.comp hq).clm_bundle_apply hp)
    intro w
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ w).mp (h w)

/-- The global inverse is explicitly metric index raising; no completeness assertion is included. -/
theorem natural_globalBranch :
    ∃ B : (g.naturalLagrangian U (Examples.fullDomain Q)).Branch,
      B.domain = Examples.fullDomain Q ∧ B.phaseDomain = PhaseDomain.full Q ∧
      (∀ z : B.domain.Point, (B.diffeo z).val =
        (B.domain.time z, ⟨B.domain.configuration z, g.flat (B.domain.configuration z) (B.domain.velocity z)⟩)) ∧
      (∀ w : B.phaseDomain.Point, (B.diffeo.symm w).val =
        Q.state w.val.1 w.val.2.proj (g.sharp w.val.2.proj w.val.2.snd)) := by
  let B : (g.naturalLagrangian U (Examples.fullDomain Q)).Branch :=
    { domain := Examples.fullDomain Q
      subset := le_rfl
      phaseDomain := PhaseDomain.full Q
      diffeo := g.fullLegendreDiffeomorph
      formula := by
        intro z
        change (z.val.1, (⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩ : Q.PhaseSpace)) =
          ((Examples.fullDomain Q).time z,
            (⟨(Examples.fullDomain Q).configuration z,
              (g.naturalLagrangian U (Examples.fullDomain Q)).momentum z⟩ : Q.PhaseSpace))
        rw [g.natural_momentum]
        rfl }
  exact ⟨B, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem natural_hyperregular : (g.naturalLagrangian U (Examples.fullDomain Q)).IsHyperregular := by
  let e : Diffeomorph Q.extendedPhaseModel Q.extendedPhaseModel
      (PhaseDomain.full Q).Point Q.ExtendedPhaseSpace ∞ :=
    { toFun := Subtype.val
      invFun := fun w => ⟨w, Set.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := by
        intro w
        exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ w).mp
          contMDiffWithinAt_id }
  refine ⟨g.fullLegendreDiffeomorph.trans e, ?_⟩
  intro z
  change (z.val.1, (⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩ : Q.PhaseSpace)) =
    ((Examples.fullDomain Q).time z,
      (⟨(Examples.fullDomain Q).configuration z,
        (g.naturalLagrangian U (Examples.fullDomain Q)).momentum z⟩ : Q.PhaseSpace))
  rw [g.natural_momentum]
  rfl

/-- The explicit natural Hamiltonian is a smooth scalar function on the full cotangent domain. -/
theorem naturalHamiltonian_regular :
    ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun z : (PhaseDomain.full Q).Point =>
        (1 / 2 : ℝ) * z.val.2.snd (g.sharp z.val.2.proj z.val.2.snd) + U (z.val.1, z.val.2.proj)) := by
  have ht : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun w : (PhaseDomain.full Q).Point => w.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hp : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞
      (fun w : (PhaseDomain.full Q).Point => w.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hq : ContMDiff Q.extendedPhaseModel Q.model ∞
      (fun w : (PhaseDomain.full Q).Point => w.val.2.proj) :=
    (Bundle.contMDiff_proj Q.Covector).comp hp
  have hpair := hp.clm_bundle_apply ((g.sharp_smooth.comp hq).clm_bundle_apply hp)
  have hscalar : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun w : (PhaseDomain.full Q).Point => w.val.2.snd (g.sharp w.val.2.proj w.val.2.snd)) := by
    intro w
    have h := (Bundle.contMDiffAt_totalSpace.mp (hpair w)).2
    convert! h using 1
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 : ℝ) * x) := contDiff_const.mul contDiff_id
  exact (hc.contMDiff.comp hscalar).add (U.contMDiff.comp (ht.prodMk hq))

def naturalHamiltonian : Hamiltonian (PhaseDomain.full Q) :=
  ⟨fun z => (1 / 2 : ℝ) * z.val.2.snd (g.sharp z.val.2.proj z.val.2.snd) + U (z.val.1, z.val.2.proj),
    g.naturalHamiltonian_regular U⟩

/-- The explicit natural Hamiltonian agrees with Lagrangian energy under the actual Legendre map. -/
theorem naturalHamiltonian_legendre_energy (z : (Examples.fullDomain Q).Point) :
    (g.naturalHamiltonian U)
      ⟨(g.naturalLagrangian U (Examples.fullDomain Q)).legendre z, Set.mem_univ _⟩ =
        (g.naturalLagrangian U (Examples.fullDomain Q)).energy z := by
  rw [g.natural_energy]
  change (1 / 2 : ℝ) *
    (g.naturalLagrangian U (Examples.fullDomain Q)).momentum z
      (g.sharp ((Examples.fullDomain Q).configuration z)
        ((g.naturalLagrangian U (Examples.fullDomain Q)).momentum z)) +
    U ((Examples.fullDomain Q).time z, (Examples.fullDomain Q).configuration z) = _
  rw [g.natural_momentum, g.sharp_flat]
  rfl

/-- The full natural Legendre branch with its explicit metric inverse. -/
def naturalBranch : (g.naturalLagrangian U (Examples.fullDomain Q)).Branch where
  domain := Examples.fullDomain Q
  subset := le_rfl
  phaseDomain := PhaseDomain.full Q
  diffeo := g.fullLegendreDiffeomorph
  formula := by
    intro z
    change (z.val.1, (⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩ : Q.PhaseSpace)) =
      ((Examples.fullDomain Q).time z,
        (⟨(Examples.fullDomain Q).configuration z,
          (g.naturalLagrangian U (Examples.fullDomain Q)).momentum z⟩ : Q.PhaseSpace))
    rw [g.natural_momentum]
    rfl

/-- Restricting a natural Lagrangian to its full branch changes no function. -/
theorem naturalBranch_restrictedLagrangian :
    (g.naturalBranch U).restrictedLagrangian = g.naturalLagrangian U (Examples.fullDomain Q) := by
  apply ContMDiffMap.ext
  intro z
  rfl

/-- The branch energy is exactly the explicit natural Hamiltonian. -/
theorem naturalBranch_hamiltonian : (g.naturalBranch U).hamiltonian = g.naturalHamiltonian U := by
  apply ContMDiffMap.ext
  intro w
  let z := (g.naturalBranch U).diffeo.symm w
  have hz : (⟨(g.naturalLagrangian U (Examples.fullDomain Q)).legendre z, Set.mem_univ _⟩ :
      (PhaseDomain.full Q).Point) = w := by
    apply Subtype.ext
    have hf := (g.naturalBranch U).formula z
    change ((g.naturalBranch U).diffeo z).val =
      (g.naturalLagrangian U (Examples.fullDomain Q)).legendre z at hf
    exact hf.symm.trans (congrArg Subtype.val ((g.naturalBranch U).diffeo.apply_symm_apply w))
  have h := g.naturalHamiltonian_legendre_energy U z
  rw [hz] at h
  exact h.symm

/-- The natural phase lift retains the configuration and lowers the velocity index. -/
theorem naturalBranch_phaseLift {I : TimeInterval}
    (γ : AdmissibleHistory (Examples.fullDomain Q) I) (t : I.Point) :
    (g.naturalBranch U).phaseLift γ t =
      ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩ := by
  change (⟨γ.history t, (g.naturalLagrangian U (Examples.fullDomain Q)).momentum
    (γ.stateHistory t)⟩ : Q.PhaseSpace) = _
  rw [g.natural_momentum]
  rfl

/-- Identification of all three dynamics and their energies. -/
theorem three_formulations {I : TimeInterval}
    (γ : AdmissibleHistory (Examples.fullDomain Q) I) :
    let L := g.naturalLagrangian U (Examples.fullDomain Q)
    (γ.IsMotion (g.lawOfForce g.leviCivita (U.conservativeForce (Examples.fullDomain Q))) ↔
      L.IsStationary γ) ∧
    (L.IsStationary γ ↔ ∃ σ : Hamiltonian.History Q I,
      (∀ t, σ t = ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩) ∧
      (g.naturalHamiltonian U).IsMotion σ) ∧
    (∀ z : (Examples.fullDomain Q).Point,
      (g.naturalHamiltonian U) ⟨L.legendre z, Set.mem_univ _⟩ = L.energy z ∧
      L.energy z = g.kineticEnergy (Examples.fullDomain Q) z + U.onStates (Examples.fullDomain Q) z) := by
  dsimp only
  refine ⟨?_, ?_, fun z => ⟨g.naturalHamiltonian_legendre_energy U z, g.natural_energy U _ z⟩⟩
  · rw [← g.newton_lagrange]
    exact (g.naturalLagrangian U (Examples.fullDomain Q)).dynamics_stationary (g.natural_regular U _) γ
  · have h := (g.naturalBranch U).stationary_iff_hamiltonian γ
    rw [g.naturalBranch_restrictedLagrangian, g.naturalBranch_hamiltonian] at h
    constructor
    · intro hγ
      exact ⟨(g.naturalBranch U).phaseLift γ, g.naturalBranch_phaseLift U γ, h.mp hγ⟩
    · rintro ⟨σ, he, hσ⟩
      apply h.mpr
      have hs : (g.naturalBranch U).phaseLift γ = σ := by
        apply ContMDiffMap.ext
        intro t
        exact (g.naturalBranch_phaseLift U γ t).trans (he t).symm
      rwa [hs]
end MassMetric

/-- Reconstruction of a natural configuration history from Hamiltonian motion, with the explicit natural Hamiltonian.
Every C¹ Hamiltonian motion reconstructs exactly one C² Newtonian/Lagrangian history. -/
theorem MassMetric.natural_reconstruct {Q : ConfigurationManifold} (g : MassMetric Q)
    (U : SmoothPotential Q) {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hσ : (g.naturalHamiltonian U).IsMotion σ) :
    ∃! γ : AdmissibleHistory (Examples.fullDomain Q) I,
      γ.IsMotion (g.lawOfForce g.leviCivita (U.conservativeForce (Examples.fullDomain Q))) ∧
      (g.naturalLagrangian U (Examples.fullDomain Q)).IsStationary γ ∧
      ∀ t, σ t = ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩ := by
  have hb : (g.naturalBranch U).hamiltonian.IsMotion σ := by
    rwa [g.naturalBranch_hamiltonian]
  obtain ⟨γ, hγ, hu⟩ := (g.naturalBranch U).reconstruct_unique σ hb
  have hstat := hγ.1
  rw [g.naturalBranch_restrictedLagrangian] at hstat
  have hnewton := (g.three_formulations U γ).1.mpr hstat
  refine ⟨γ, ⟨hnewton, hstat, ?_⟩, ?_⟩
  · intro t
    rw [← hγ.2.1]
    exact g.naturalBranch_phaseLift U γ t
  · intro δ hδ
    apply hu δ
    refine ⟨?_, ?_, ?_⟩
    · rw [g.naturalBranch_restrictedLagrangian]
      exact hδ.2.1
    · apply ContMDiffMap.ext
      intro t
      exact (g.naturalBranch_phaseLift U δ t).trans (hδ.2.2 t).symm
    · intro t
      rw [hδ.2.2 t]
      rfl

end AOCM
