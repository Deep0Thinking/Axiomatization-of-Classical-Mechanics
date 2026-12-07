/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Legendre
public import AOCM.Lagrangian.Conservation

/-!
# Differential calculus on a Legendre branch

The branch is the original smooth diffeomorphism between admitted open domains.
Restriction preserves momentum and energy. Its derivative is invertible, and
differentiating H ∘ FL = p(v) − L gives the full branch Hamiltonian differential.
No new regularity or inverse assumption is added to the branch definition.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM
namespace ConfigurationChart
variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- The induced time–cotangent coordinates restricted to an admitted open phase domain. -/
def phaseStateChart (Ω : PhaseDomain Q) :
    OpenPartialHomeomorph Ω.Point (ℝ × Q.PhaseModelSpace) :=
  φ.extendedCotangentChart.subtypeRestr inferInstance

/-- Restricted phase coordinates evaluate by the ambient cotangent chart. -/
@[simp] theorem phaseStateChart_apply (Ω : PhaseDomain Q) (z : Ω.Point) :
    φ.phaseStateChart Ω z = (z.val.1, φ.cotangentChart z.val.2) := rfl

/-- The restricted phase chart is available exactly above the configuration chart source. -/
@[simp] theorem mem_phaseStateChart_source (Ω : PhaseDomain Q) (z : Ω.Point) :
    z ∈ (φ.phaseStateChart Ω).source ↔ z.val.2.proj ∈ φ.chart.source := by
  simp [phaseStateChart, extendedCotangentChart, φ.cotangentChart_spec.2.1]

/-- Restricted phase coordinates are smooth on their source. -/
theorem phaseStateChart_smooth (Ω : PhaseDomain Q) :
    ContMDiffOn Q.extendedPhaseModel 𝓘(ℝ, ℝ × Q.PhaseModelSpace) ∞
      (φ.phaseStateChart Ω) (φ.phaseStateChart Ω).source := by
  have hv : ContMDiff Q.extendedPhaseModel Q.extendedPhaseModel ∞
      (Subtype.val : Ω.Point → Q.ExtendedPhaseSpace) := contMDiff_subtype_val
  apply φ.extendedCotangentChart_smooth.comp hv.contMDiffOn
  intro z hz
  simpa only [phaseStateChart, OpenPartialHomeomorph.subtypeRestr_source,
    Set.mem_preimage] using hz

/-- The inverse restricted phase coordinates are smooth on their target. -/
theorem phaseStateChart_symm_smooth (Ω : PhaseDomain Q) :
    ContMDiffOn 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.extendedPhaseModel ∞
      (φ.phaseStateChart Ω).symm (φ.phaseStateChart Ω).target := by
  intro w hw
  apply (ContMDiffWithinAt.subtypeVal_comp_iff Ω.openSet _ _ _).mp
  apply (φ.extendedCotangentChart_symm_smooth.mono
    (φ.extendedCotangentChart.subtypeRestr_target_subset inferInstance) w hw).congr
  · intro y hy
    exact φ.extendedCotangentChart.subtypeRestr_symm_apply inferInstance hy
  · exact φ.extendedCotangentChart.subtypeRestr_symm_apply inferInstance hw
end ConfigurationChart

namespace Lagrangian.Branch
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D} (B : L.Branch)

/-- Restricting the admitted domain preserves the original Lagrangian value. -/
theorem restricted_extend_at (z : B.domain.Point) :
    B.restrictedLagrangian.extend z.val = L.extend z.val := by
  rw [B.restrictedLagrangian.extend_at z]
  exact (L.extend_at (Set.inclusion B.subset z)).symm

/-- An open-domain restriction preserves the actual fiber derivative. -/
theorem restricted_momentum (z : B.domain.Point) :
    B.restrictedLagrangian.momentum z = L.momentum (Set.inclusion B.subset z) := by
  have he : B.restrictedLagrangian.fiberFunction (B.domain.time z) (B.domain.configuration z) =ᶠ[𝓝 (B.domain.velocity z)]
      L.fiberFunction (B.domain.time z) (B.domain.configuration z) := by
    filter_upwards [B.domain.eventually_state_mem z] with v hv
    exact B.restricted_extend_at ⟨Q.state (B.domain.time z) (B.domain.configuration z) v,hv⟩
  exact he.fderiv_eq

/-- Restricting the Lagrangian to the branch preserves its original energy. -/
theorem restricted_energy (z : B.domain.Point) :
    B.restrictedLagrangian.energy z = L.energy (Set.inclusion B.subset z) := by
  unfold Lagrangian.energy
  rw [B.restricted_momentum z]
  rfl

/-- The restricted Lagrangian has the prescribed branch diffeomorphism as its actual Legendre map. -/
theorem restricted_legendre (z : B.domain.Point) :
    B.restrictedLagrangian.legendre z = (B.diffeo z).val := by
  rw [B.formula]
  unfold Lagrangian.legendre
  exact Prod.ext rfl (Bundle.TotalSpace.ext rfl (heq_of_eq (B.restricted_momentum z)))

/-- The branch Hamiltonian pulls back to the energy of the restricted Lagrangian. -/
theorem hamiltonian_at_diffeo (z : B.domain.Point) :
    B.hamiltonian (B.diffeo z) = B.restrictedLagrangian.energy z := by
  change L.energy (Set.inclusion B.subset (B.diffeo.symm (B.diffeo z))) = _
  rw [B.diffeo.symm_apply_apply,B.restricted_energy]

/-- The actual branch inverse gives an invertible coordinate Legendre derivative, without an additional regularity assumption. -/
theorem legendreCoordinates_bijective (φ : ConfigurationChart Q)
    (z : B.domain.Point) (hz : B.domain.configuration z ∈ φ.chart.source) :
    Function.Bijective (fderiv ℝ (B.restrictedLagrangian.legendreCoordinates φ)
      (φ.stateChart B.domain z)) := by
  have hsource (w : B.domain.Point) (hw : w ∈ (φ.stateChart B.domain).source) :
      B.diffeo w ∈ (φ.phaseStateChart B.phaseDomain).source := by
    rw [φ.mem_phaseStateChart_source, B.formula]
    exact (φ.mem_stateChart_source B.domain w).mp hw
  have hformula (w : B.domain.Point) (hw : w ∈ (φ.stateChart B.domain).source) :
      B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain w) =
        φ.phaseStateChart B.phaseDomain (B.diffeo w) := by
    rw [B.restrictedLagrangian.legendre_in_coordinates φ w hw, B.restricted_legendre w]
    rfl
  have h := (localDiffeomorphAt_chart_iff (φ.stateChart B.domain)
    (φ.phaseStateChart B.phaseDomain) (φ.stateChart_smooth B.domain)
    (φ.stateChart_symm_smooth B.domain) (φ.phaseStateChart_smooth B.phaseDomain)
    (φ.phaseStateChart_symm_smooth B.phaseDomain) hsource hformula
    ((φ.mem_stateChart_source B.domain z).mpr hz)).mp (B.diffeo.isLocalDiffeomorph z)
  have hb := (h.mfderivToContinuousLinearEquiv (by simp)).bijective
  change Function.Bijective (mfderiv 𝓘(ℝ, Coordinates.State Q.ModelSpace)
    𝓘(ℝ, ℝ × Q.PhaseModelSpace) (B.restrictedLagrangian.legendreCoordinates φ)
    (φ.stateChart B.domain z)) at hb
  rwa [mfderiv_eq_fderiv] at hb

/-- A smooth Legendre branch implies regularity of its restricted Lagrangian. -/
theorem restricted_isRegular : B.restrictedLagrangian.IsRegular := by
  intro z
  let φ := ConfigurationChart.centeredAt (B.domain.configuration z)
  exact (B.restrictedLagrangian.legendreCoordinates_bijective_iff φ z
    (mem_chart_source _ _)).mp (B.legendreCoordinates_bijective φ z (mem_chart_source _ _))

/-- On the admitted branch, the coordinate Hamiltonian pulls back to p(v) − L. -/
theorem hamiltonian_inChart (φ : ConfigurationChart Q)
    (z : B.domain.Point) (hz : B.domain.configuration z ∈ φ.chart.source) :
    B.hamiltonian.inChart φ (B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain z)) =
      B.restrictedLagrangian.coordinateMomentum φ (φ.stateChart B.domain z)
        (φ.stateChart B.domain z).2.2 - B.restrictedLagrangian.inChart φ (φ.stateChart B.domain z) := by
  have hs := (φ.mem_stateChart_source B.domain z).mpr hz
  have hp : (B.diffeo z).val.2 ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1, B.formula]
    exact hz
  rw [B.restrictedLagrangian.legendre_in_coordinates φ z hs, B.restricted_legendre z]
  change B.hamiltonian.extend ((B.diffeo z).val.1,
    φ.cotangentChart.symm (φ.cotangentChart (B.diffeo z).val.2)) = _
  rw [φ.cotangentChart.left_inv hp, B.hamiltonian.extend_at, B.hamiltonian_at_diffeo]
  exact B.restrictedLagrangian.energy_inChart φ z hz

/-- The branch Hamiltonian is smooth at the coordinate Legendre image of each admitted state. -/
theorem hamiltonian_inChart_contDiffAt (φ : ConfigurationChart Q)
    (z : B.domain.Point) (hz : B.domain.configuration z ∈ φ.chart.source) :
    ContDiffAt ℝ ∞ (B.hamiltonian.inChart φ)
      (B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain z)) := by
  rw [B.restrictedLagrangian.legendre_in_coordinates φ z
    ((φ.mem_stateChart_source B.domain z).mpr hz), B.restricted_legendre z]
  apply B.hamiltonian.inChart_contDiffAt (B.diffeo z) φ
  rw [B.formula]
  exact hz

/-- The full branch Hamiltonian differential is δp(v) − dL(δt,δq,0), derived through the actual branch inverse. -/
theorem hamiltonian_inChart_fderiv (φ : ConfigurationChart Q)
    (z : B.domain.Point) (hz : B.domain.configuration z ∈ φ.chart.source)
    (w : ℝ × Q.PhaseModelSpace) :
    fderiv ℝ (B.hamiltonian.inChart φ)
        (B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain z)) w =
      w.2.2 (φ.stateChart B.domain z).2.2 -
        fderiv ℝ (B.restrictedLagrangian.inChart φ) (φ.stateChart B.domain z) (w.1,(w.2.1,0)) := by
  let R := B.restrictedLagrangian
  let y := φ.stateChart B.domain z
  have hy : y ∈ (φ.stateChart B.domain).target :=
    (φ.stateChart B.domain).map_source ((φ.mem_stateChart_source B.domain z).mpr hz)
  have heq : (fun x => B.hamiltonian.inChart φ (R.legendreCoordinates φ x)) =ᶠ[𝓝 y]
      (fun x => R.coordinateMomentum φ x x.2.2 - R.inChart φ x) := by
    filter_upwards [(φ.stateChart B.domain).open_target.mem_nhds hy] with x hx
    have h := B.hamiltonian_inChart φ ((φ.stateChart B.domain).symm x)
      ((φ.mem_stateChart_source B.domain _).mp ((φ.stateChart B.domain).map_target hx))
    simpa only [(φ.stateChart B.domain).right_inv hx] using h
  have hP := ((R.coordinateMomentum_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt
  have hV := (hasFDerivAt_snd (𝕜 := ℝ) (p := y.2)).comp y (hasFDerivAt_snd (𝕜 := ℝ) (p := y))
  have hL := ((R.inChart_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt
  have hE := (hP.clm_apply hV).sub hL
  have hchain := ((B.hamiltonian_inChart_contDiffAt φ z hz).differentiableAt (by simp)).hasFDerivAt.comp y
    ((R.legendreCoordinates_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt
  have hd := hchain.fderiv.symm.trans ((heq.fderiv_eq (𝕜 := ℝ)).trans hE.fderiv)
  obtain ⟨u,hu⟩ := (B.legendreCoordinates_bijective φ z hz).2 w
  have hdu := congrArg (fun A => A u) hd
  have hg := R.legendreCoordinates_fderiv φ hy u
  have hc₁ : u.1 = w.1 := (congrArg Prod.fst hg).symm.trans (congrArg Prod.fst hu)
  have hc₂ : u.2.1 = w.2.1 := (congrArg (fun a => a.2.1) hg).symm.trans (congrArg (fun a => a.2.1) hu)
  have hc₃ : fderiv ℝ (R.coordinateMomentum φ) y u = w.2.2 :=
    (congrArg (fun a => a.2.2) hg).symm.trans (congrArg (fun a => a.2.2) hu)
  change fderiv ℝ (B.hamiltonian.inChart φ) (R.legendreCoordinates φ y)
      (fderiv ℝ (R.legendreCoordinates φ) y u) =
    R.coordinateMomentum φ y u.2.2 + fderiv ℝ (R.coordinateMomentum φ) y u y.2.2 -
      fderiv ℝ (R.inChart φ) y u at hdu
  rw [hu, hc₃] at hdu
  rw [hdu]
  change fderiv ℝ (R.inChart φ) y (0,(0,u.2.2)) + w.2.2 y.2.2 -
    fderiv ℝ (R.inChart φ) y u = _
  have hs : u = (w.1,(w.2.1,0)) + (0,(0,u.2.2)) := by
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    exact Prod.ext hc₁ (Prod.ext hc₂ rfl)
  conv_lhs => arg 2; arg 2; rw [hs]
  rw [map_add]
  ring

end Lagrangian.Branch
end AOCM
