/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.LegendreCorrespondence
public import AOCM.Lagrangian.NaturalDomain

/-!
# Natural Hamiltonians on open time–configuration domains

The metric Legendre map identifies all velocity and momentum fibers over the
same declared base domain. This is a diffeomorphism between those open domains;
no value of the potential at an excluded configuration is required.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace PotentialDomain
variable {Q : ConfigurationManifold}

/-- All momentum fibers over the potential's admitted time–configuration points. -/
def phaseDomain (B : PotentialDomain Q) : PhaseDomain Q where
  openSet := ⟨{z | (z.1, z.2.proj) ∈ B.openSet},
    B.openSet.isOpen.preimage (continuous_fst.prodMk
      ((FiberBundle.continuous_proj Q.CotangentModelSpace Q.Covector).comp continuous_snd))⟩
  nonempty := by
    obtain ⟨⟨t, q⟩, h⟩ := B.nonempty
    exact ⟨(t, ⟨q, 0⟩), h⟩

end PotentialDomain

namespace MassMetric
variable {Q : ConfigurationManifold} {B : PotentialDomain Q}
  (g : MassMetric Q) (U : SmoothPotentialOn B)

omit U in
/-- The metric identifies velocity and momentum fibers over the same open base domain. -/
def legendreDiffeomorphOn (B : PotentialDomain Q) :
    Diffeomorph Q.evolutionModel Q.extendedPhaseModel
      B.evolutionDomain.Point B.phaseDomain.Point ∞ where
  toFun z := ⟨(z.val.1, ⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩), z.property⟩
  invFun w := ⟨Q.state w.val.1 w.val.2.proj (g.sharp w.val.2.proj w.val.2.snd), w.property⟩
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
    have h := B.evolutionDomain.time_smooth.prodMk
      ((g.regular.comp B.evolutionDomain.configuration_smooth).clm_bundle_apply
        B.evolutionDomain.velocity_smooth)
    intro z
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ z).mp (h z)
  contMDiff_invFun := by
    have ht : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
        (fun w : B.phaseDomain.Point => w.val.1) :=
      contMDiff_fst.comp contMDiff_subtype_val
    have hp : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞
        (fun w : B.phaseDomain.Point => w.val.2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    have hq : ContMDiff Q.extendedPhaseModel Q.model ∞
        (fun w : B.phaseDomain.Point => w.val.2.proj) :=
      (Bundle.contMDiff_proj Q.Covector).comp hp
    have h := ht.prodMk ((g.sharp_smooth.comp hq).clm_bundle_apply hp)
    intro w
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ Set.univ w).mp (h w)

/-- The natural Hamiltonian is smooth on the momentum fibers above the admitted base domain. -/
theorem naturalHamiltonianOn_regular :
    ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun z : B.phaseDomain.Point =>
        (1 / 2 : ℝ) * z.val.2.snd (g.sharp z.val.2.proj z.val.2.snd) + U.extend (z.val.1, z.val.2.proj)) := by
  have ht : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun w : B.phaseDomain.Point => w.val.1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  have hp : ContMDiff Q.extendedPhaseModel Q.cotangentModel ∞
      (fun w : B.phaseDomain.Point => w.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hq : ContMDiff Q.extendedPhaseModel Q.model ∞
      (fun w : B.phaseDomain.Point => w.val.2.proj) :=
    (Bundle.contMDiff_proj Q.Covector).comp hp
  have hpair := hp.clm_bundle_apply ((g.sharp_smooth.comp hq).clm_bundle_apply hp)
  have hscalar : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun w : B.phaseDomain.Point => w.val.2.snd (g.sharp w.val.2.proj w.val.2.snd)) := by
    intro w
    have h := (Bundle.contMDiffAt_totalSpace.mp (hpair w)).2
    convert! h using 1
  have hc : ContDiff ℝ ∞ (fun x : ℝ => (1 / 2 : ℝ) * x) := contDiff_const.mul contDiff_id
  intro z
  exact (hc.contMDiff.comp hscalar z).add
    ((U.extend_contMDiffAt ⟨_, z.property⟩).comp z ((ht z).prodMk (hq z)))

/-- Kinetic energy in momentum coordinates plus the potential on the admitted base. -/
def naturalHamiltonianOn : Hamiltonian B.phaseDomain :=
  ⟨fun z => (1 / 2 : ℝ) * z.val.2.snd (g.sharp z.val.2.proj z.val.2.snd) + U.extend (z.val.1, z.val.2.proj),
    g.naturalHamiltonianOn_regular U⟩

/-- At an admitted state the Hamiltonian uses the potential's actual domain value. -/
theorem naturalHamiltonianOn_apply (w : B.phaseDomain.Point) :
    (g.naturalHamiltonianOn U) w =
      (1 / 2 : ℝ) * w.val.2.snd (g.sharp w.val.2.proj w.val.2.snd) +
        U ⟨(w.val.1, w.val.2.proj), w.property⟩ := by
  change (1 / 2 : ℝ) * w.val.2.snd (g.sharp w.val.2.proj w.val.2.snd) +
    U.extend (w.val.1, w.val.2.proj) = _
  rw [U.extend_at ⟨(w.val.1, w.val.2.proj), w.property⟩]

/-- The explicit natural Hamiltonian agrees with Lagrangian energy under the actual Legendre map. -/
theorem naturalHamiltonianOn_legendre_energy (z : B.evolutionDomain.Point) :
    (g.naturalHamiltonianOn U)
      ⟨(g.naturalLagrangianOn U B.covers_evolutionDomain).legendre z, z.property⟩ =
        (g.naturalLagrangianOn U B.covers_evolutionDomain).energy z := by
  rw [g.naturalOn_energy]
  change (1 / 2 : ℝ) *
    (g.naturalLagrangianOn U B.covers_evolutionDomain).momentum z
      (g.sharp (B.evolutionDomain.configuration z)
        ((g.naturalLagrangianOn U B.covers_evolutionDomain).momentum z)) +
    U.extend (B.evolutionDomain.time z, B.evolutionDomain.configuration z) = _
  rw [g.naturalOn_momentum, g.sharp_flat]
  rfl

/-- The natural Legendre branch over the declared open base, with its metric inverse. -/
def naturalBranchOn : (g.naturalLagrangianOn U B.covers_evolutionDomain).Branch where
  domain := B.evolutionDomain
  subset := le_rfl
  phaseDomain := B.phaseDomain
  diffeo := g.legendreDiffeomorphOn B
  formula := by
    intro z
    change (z.val.1, (⟨z.val.2.proj, g.flat z.val.2.proj z.val.2.snd⟩ : Q.PhaseSpace)) =
      (B.evolutionDomain.time z,
        (⟨B.evolutionDomain.configuration z,
          (g.naturalLagrangianOn U B.covers_evolutionDomain).momentum z⟩ : Q.PhaseSpace))
    rw [g.naturalOn_momentum]
    rfl

/-- The branch uses the entire admitted velocity domain, so restriction changes no function. -/
theorem naturalBranchOn_restrictedLagrangian :
    (g.naturalBranchOn U).restrictedLagrangian = g.naturalLagrangianOn U B.covers_evolutionDomain := by
  apply ContMDiffMap.ext
  intro z
  rfl

/-- The branch energy is exactly the explicit natural Hamiltonian. -/
theorem naturalBranchOn_hamiltonian : (g.naturalBranchOn U).hamiltonian = g.naturalHamiltonianOn U := by
  apply ContMDiffMap.ext
  intro w
  let z := (g.naturalBranchOn U).diffeo.symm w
  have hz : (⟨(g.naturalLagrangianOn U B.covers_evolutionDomain).legendre z, z.property⟩ :
      B.phaseDomain.Point) = w := by
    apply Subtype.ext
    have hf := (g.naturalBranchOn U).formula z
    change ((g.naturalBranchOn U).diffeo z).val =
      (g.naturalLagrangianOn U B.covers_evolutionDomain).legendre z at hf
    exact hf.symm.trans (congrArg Subtype.val ((g.naturalBranchOn U).diffeo.apply_symm_apply w))
  have h := g.naturalHamiltonianOn_legendre_energy U z
  rw [hz] at h
  exact h.symm

/-- The natural phase lift retains the configuration and lowers the velocity index. -/
theorem naturalBranchOn_phaseLift {I : TimeInterval}
    (γ : AdmissibleHistory B.evolutionDomain I) (t : I.Point) :
    (g.naturalBranchOn U).phaseLift γ t =
      ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩ := by
  change (⟨γ.history t, (g.naturalLagrangianOn U B.covers_evolutionDomain).momentum
    (γ.stateHistory t)⟩ : Q.PhaseSpace) = _
  rw [g.naturalOn_momentum]
  rfl

/-- Newtonian, Lagrangian and Hamiltonian correspondence on an open base domain. -/
theorem three_formulationsOn {I : TimeInterval}
    (γ : AdmissibleHistory B.evolutionDomain I) :
    let L := g.naturalLagrangianOn U B.covers_evolutionDomain
    (γ.IsMotion (g.lawOfForce g.leviCivita (U.conservativeForce B.covers_evolutionDomain)) ↔
      L.IsStationary γ) ∧
    (L.IsStationary γ ↔ ∃ σ : Hamiltonian.History Q I,
      (∀ t, σ t = ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩) ∧
      (g.naturalHamiltonianOn U).IsMotion σ) ∧
    (∀ z : B.evolutionDomain.Point,
      (g.naturalHamiltonianOn U) ⟨L.legendre z, z.property⟩ = L.energy z ∧
      L.energy z = g.kineticEnergy B.evolutionDomain z + U.onStates B.evolutionDomain z) := by
  dsimp only
  refine ⟨?_, ?_, fun z => ⟨g.naturalHamiltonianOn_legendre_energy U z, g.naturalOn_energy U B.covers_evolutionDomain z⟩⟩
  · rw [← g.newton_lagrangeOn]
    exact (g.naturalLagrangianOn U B.covers_evolutionDomain).dynamics_stationary (g.naturalOn_regular U B.covers_evolutionDomain) γ
  · have h := (g.naturalBranchOn U).stationary_iff_hamiltonian γ
    rw [g.naturalBranchOn_restrictedLagrangian, g.naturalBranchOn_hamiltonian] at h
    constructor
    · intro hγ
      exact ⟨(g.naturalBranchOn U).phaseLift γ, g.naturalBranchOn_phaseLift U γ, h.mp hγ⟩
    · rintro ⟨σ, he, hσ⟩
      apply h.mpr
      have hs : (g.naturalBranchOn U).phaseLift γ = σ := by
        apply ContMDiffMap.ext
        intro t
        exact (g.naturalBranchOn_phaseLift U γ t).trans (he t).symm
      rwa [hs]
end MassMetric

/-- Reconstruction of a natural configuration history from Hamiltonian motion, with the explicit natural Hamiltonian.
Every C¹ Hamiltonian motion reconstructs exactly one C² Newtonian/Lagrangian history. -/
theorem MassMetric.natural_reconstructOn {Q : ConfigurationManifold}
    {B : PotentialDomain Q} (g : MassMetric Q) (U : SmoothPotentialOn B) {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hσ : (g.naturalHamiltonianOn U).IsMotion σ) :
    ∃! γ : AdmissibleHistory B.evolutionDomain I,
      γ.IsMotion (g.lawOfForce g.leviCivita (U.conservativeForce B.covers_evolutionDomain)) ∧
      (g.naturalLagrangianOn U B.covers_evolutionDomain).IsStationary γ ∧
      ∀ t, σ t = ⟨γ.history t, g.flat (γ.history t) (γ.history.velocity t)⟩ := by
  have hb : (g.naturalBranchOn U).hamiltonian.IsMotion σ := by
    rwa [g.naturalBranchOn_hamiltonian]
  obtain ⟨γ, hγ, hu⟩ := (g.naturalBranchOn U).reconstruct_unique σ hb
  have hstat := hγ.1
  rw [g.naturalBranchOn_restrictedLagrangian] at hstat
  have hnewton := (g.three_formulationsOn U γ).1.mpr hstat
  refine ⟨γ, ⟨hnewton, hstat, ?_⟩, ?_⟩
  · intro t
    rw [← hγ.2.1]
    exact g.naturalBranchOn_phaseLift U γ t
  · intro δ hδ
    apply hu δ
    refine ⟨?_, ?_, ?_⟩
    · rw [g.naturalBranchOn_restrictedLagrangian]
      exact hδ.2.1
    · apply ContMDiffMap.ext
      intro t
      exact (g.naturalBranchOn_phaseLift U δ t).trans (hδ.2.2 t).symm
    · intro t
      rw [hδ.2.2 t]
      rfl

end AOCM
