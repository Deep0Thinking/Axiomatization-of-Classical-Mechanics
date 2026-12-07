/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Basic
public import AOCM.Hamiltonian.LegendreCoordinates
public import AOCM.Kinematics.FullDomain
public import AOCM.Lagrangian.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Time-preserving Legendre branches and correspondence of histories
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- Canonical momentum, with its base point and time retained. -/
def legendre (z : D.Point) : Q.ExtendedPhaseSpace :=
  (D.time z, ⟨D.configuration z, L.momentum z⟩)

theorem legendre_smooth : ContMDiff Q.evolutionModel Q.extendedPhaseModel ∞ L.legendre := by
  exact D.time_smooth.prodMk L.momentum_smooth

theorem energy_smooth : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ L.energy := by
  have hv : ContMDiff Q.evolutionModel Q.model.tangent ∞
      (fun z : D.Point => (⟨D.configuration z, D.velocity z⟩ : Q.KinematicState)) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hp := L.momentum_smooth.clm_bundle_apply
    (F₂ := ℝ) (E₂ := fun _ : Q.Carrier => ℝ) hv
  have hscalar : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞
      (fun z => L.momentum z (D.velocity z)) := by
    intro z
    have h := (Bundle.contMDiffAt_totalSpace.mp (hp z)).2
    convert! h using 1
  exact hscalar.sub L.contMDiff

/-- The Legendre map preserves the configuration chart source. -/
theorem legendre_chart_source (φ : ConfigurationChart Q) (z : D.Point)
    (hz : z ∈ (φ.stateChart D).source) :
    L.legendre z ∈ φ.extendedCotangentChart.source := by
  change L.legendre z ∈ Set.univ ×ˢ φ.cotangentChart.source
  refine ⟨Set.mem_univ _, ?_⟩
  rw [φ.cotangentChart_spec.2.1]
  exact (φ.mem_stateChart_source D z).mp hz

/-- The actual Legendre map has the stated time–configuration–momentum coordinate expression. -/
theorem legendre_in_coordinates (φ : ConfigurationChart Q) (z : D.Point)
    (hz : z ∈ (φ.stateChart D).source) :
    L.legendreCoordinates φ (φ.stateChart D z) = φ.extendedCotangentChart (L.legendre z) := by
  change (_, (_, _)) = (_, φ.cotangentChart _)
  rw [φ.cotangentChart_spec.1]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext w
  exact L.coordinateMomentum_apply φ z ((φ.mem_stateChart_source D z).mp hz) w

/-- Local diffeomorphism is mathlib's actual local inverse notion. -/
theorem regular_iff_localLegendre :
    L.IsRegular ↔ IsLocalDiffeomorph Q.evolutionModel Q.extendedPhaseModel ∞ L.legendre := by
  have hiff (φ : ConfigurationChart Q) (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :=
    localDiffeomorphAt_chart_iff (φ.stateChart D) φ.extendedCotangentChart
      (φ.stateChart_smooth D) (φ.stateChart_symm_smooth D)
      φ.extendedCotangentChart_smooth φ.extendedCotangentChart_symm_smooth
      (L.legendre_chart_source φ) (L.legendre_in_coordinates φ)
      ((φ.mem_stateChart_source D z).mpr hz)
  constructor
  · intro hL z
    let φ := ConfigurationChart.centeredAt (D.configuration z)
    have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
    apply (hiff φ z hz).mpr
    apply localDiffeomorph_of_bijective_fderiv (φ.stateChart D).open_target
      (fun y hy => (L.legendreCoordinates_contDiffAt φ hy).contDiffWithinAt)
      (fun y hy => ?_) ((φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz))
    let z' := (φ.stateChart D).symm y
    have hz' : D.configuration z' ∈ φ.chart.source :=
      (φ.mem_stateChart_source D z').mp ((φ.stateChart D).map_target hy)
    have h := (L.legendreCoordinates_bijective_iff φ z' hz').mpr (hL z')
    rwa [(φ.stateChart D).right_inv hy] at h
  · intro hL z
    let φ := ConfigurationChart.centeredAt (D.configuration z)
    have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
    have hc := (hiff φ z hz).mp (hL z)
    have hb := (hc.mfderivToContinuousLinearEquiv (by simp)).bijective
    change Function.Bijective (mfderiv 𝓘(ℝ, Coordinates.State Q.ModelSpace)
      𝓘(ℝ, ℝ × Q.PhaseModelSpace) (L.legendreCoordinates φ) (φ.stateChart D z)) at hb
    rw [mfderiv_eq_fderiv] at hb
    exact (L.legendreCoordinates_bijective_iff φ z hz).mp hb

/-- A branch consists of open domains and an actual smooth inverse for the Legendre map. -/
structure Branch where
  domain : EvolutionDomain Q
  subset : domain.openSet ≤ D.openSet
  phaseDomain : PhaseDomain Q
  diffeo : Diffeomorph Q.evolutionModel Q.extendedPhaseModel domain.Point phaseDomain.Point ∞
  formula : ∀ z, (diffeo z).val = L.legendre (Set.inclusion subset z)

namespace Branch
variable {L} (B : L.Branch)

def restrictedLagrangian : Lagrangian B.domain :=
  ⟨fun z => L (Set.inclusion B.subset z), L.contMDiff.comp (contMDiff_inclusion B.subset)⟩

/-- The branch Hamiltonian is the energy transported through the actual inverse. -/
def hamiltonian : Hamiltonian B.phaseDomain :=
  ⟨fun z => L.energy (Set.inclusion B.subset (B.diffeo.symm z)),
    (L.energy_smooth.comp (contMDiff_inclusion B.subset)).comp B.diffeo.symm.contMDiff⟩

/-- The C¹ phase lift is not assumed; it follows from fiber-derivative regularity. -/
theorem phaseLift_regular {I : TimeInterval} (γ : AdmissibleHistory B.domain I) :
    ContMDiff 𝓘(ℝ, ℝ) Q.cotangentModel 1
      (fun t => (L.legendre (Set.inclusion B.subset (γ.stateHistory t))).2) := by
  exact contMDiff_snd.comp
    (((L.legendre_smooth.of_le (by simp)).comp (contMDiff_inclusion B.subset)).comp
      γ.stateHistory_contMDiff)

def phaseLift {I : TimeInterval} (γ : AdmissibleHistory B.domain I) : Hamiltonian.History Q I :=
  ⟨fun t => (L.legendre (Set.inclusion B.subset (γ.stateHistory t))).2, B.phaseLift_regular γ⟩

/-- Corresponding states retain the physical time and use the specified branch diffeomorphism. -/
theorem state_correspondence {I : TimeInterval} (γ : AdmissibleHistory B.domain I) (t : I.Point) :
    (B.diffeo (γ.stateHistory t)).val = (t.val, B.phaseLift γ t) := by
  rw [B.formula]
  rfl
end Branch

/-- The full-domain Legendre map is a global diffeomorphism. -/
def IsHyperregular {Q : ConfigurationManifold} (L : Lagrangian (Examples.fullDomain Q)) : Prop :=
  ∃ e : Diffeomorph Q.evolutionModel Q.extendedPhaseModel
      (Examples.fullDomain Q).Point Q.ExtendedPhaseSpace ∞,
    ∀ z, e z = L.legendre z
end Lagrangian

end AOCM
