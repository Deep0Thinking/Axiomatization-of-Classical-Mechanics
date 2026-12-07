/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.ForcedLegendre

/-!
# Reverse reconstruction for forced Legendre dynamics

Every admitted C¹ forced phase motion reconstructs a unique C² configuration
history on the same branch. The regularity gain uses the first Hamilton
equation, which external momentum forces leave unchanged.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false
-- Reverse charts and the dependent phase/state types require the same budget as the conservative proof.
set_option maxHeartbeats 1000000

namespace AOCM.Lagrangian.Branch
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
  (B : L.Branch) (F : GeneralizedForceLaw B.domain)

variable {I : TimeInterval}

/-- The branch inverse applied to an admitted forced phase history retains C¹ regularity. -/
def forcedReverseStateHistory (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) :
    ContMDiffMap 𝓘(ℝ, ℝ) Q.evolutionModel I.Point B.domain.Point 1 := by
  let lift : I.Point → B.phaseDomain.Point := fun t => ⟨(t.val, σ t), (hσ t).choose⟩
  have hlift : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1 lift := by
    have hbase : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1
        (Subtype.val ∘ lift) := contMDiff_subtype_val.prodMk σ.contMDiff
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff lift Set.univ t).mp (hbase t)
  exact ⟨B.diffeo.symm ∘ lift, (B.diffeo.symm.contMDiff.of_le (by simp)).comp hlift⟩

/-- The inverse state history has exactly the original time and phase history as its Legendre image. -/
theorem forcedReverseStateHistory_legendre (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) (t : I.Point) :
    B.restrictedLagrangian.legendre (B.forcedReverseStateHistory F σ hσ t) = (t.val, σ t) := by
  rw [B.restricted_legendre]
  change (B.diffeo (B.diffeo.symm ⟨(t.val, σ t), (hσ t).choose⟩)).val = _
  rw [B.diffeo.apply_symm_apply]

/-- The inverse branch retains the physical time of the given phase history. -/
theorem forcedReverseStateHistory_time (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) (t : I.Point) :
    B.domain.time (B.forcedReverseStateHistory F σ hσ t) = t.val :=
  congrArg Prod.fst (B.forcedReverseStateHistory_legendre F σ hσ t)

/-- The reconstructed state configuration is the base projection of the given phase history. -/
theorem forcedReverseStateHistory_configuration (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) (t : I.Point) :
    B.domain.configuration (B.forcedReverseStateHistory F σ hσ t) = Q.phaseProjection (σ t) :=
  congrArg (fun z => z.2.proj) (B.forcedReverseStateHistory_legendre F σ hσ t)

/-- The first Hamilton equation identifies the reconstructed derivative with the recorded velocity. -/
theorem forcedReverseStateHistory_coordinate_velocity (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) (φ : ConfigurationChart Q) (t : I.Point)
    (hφ : B.domain.configuration (B.forcedReverseStateHistory F σ hσ t) ∈ φ.chart.source) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace)
        (fun s => φ.chart (B.domain.configuration (B.forcedReverseStateHistory F σ hσ s))) t (1 : ℝ) =
      (φ.stateChart B.domain (B.forcedReverseStateHistory F σ hσ t)).2.2 := by
  let z := B.forcedReverseStateHistory F σ hσ
  have ht : (σ t).proj ∈ φ.chart.source := by
    rw [B.forcedReverseStateHistory_configuration] at hφ
    exact hφ
  have hc := (B.hamiltonian.forcedMotion_iff_coordinates (B.phaseForce F) σ (fun s => (hσ s).choose)).mp hσ φ t ht
  have hcoord : B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain (z t)) =
      (t.val, φ.cotangentChart (σ t)) := by
    rw [B.restrictedLagrangian.legendre_in_coordinates φ _
      ((φ.mem_stateChart_source B.domain (z t)).mpr hφ), B.forcedReverseStateHistory_legendre]
    rfl
  have hH (p : Q.CotangentModelSpace) :=
    B.hamiltonian_inChart_fderiv φ (z t) hφ (0, (0, p))
  have hpos : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
      (fun s => φ.cotangentChart (σ s)) t (1 : ℝ)).1 = (φ.stateChart B.domain (z t)).2.2 := by
    apply PiLp.ext
    intro i
    let p : Q.CotangentModelSpace := PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i
    have hp := hH p
    rw [hcoord] at hp
    have hh := (hc.1 p).trans hp
    change _ = _ - (fderiv ℝ (B.restrictedLagrangian.inChart φ) _) 0 at hh
    rw [map_zero, sub_zero] at hh
    exact hh
  have hσφ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace) 1
      (fun s => φ.cotangentChart (σ s)) t := by
    have hs : σ t ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact ht
    exact ((φ.cotangentChart_contMDiffAt hs).of_le (by simp)).comp t (σ.contMDiff t)
  let A := ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace
  have hd := mfderiv_comp_apply t ((A.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (hσφ.mdifferentiableAt (by simp)) (1 : ℝ)
  have heq : (fun s : I.Point => φ.chart (B.domain.configuration (z s))) =
      (fun s : I.Point => A (φ.cotangentChart (σ s))) := by
    funext s
    rw [B.forcedReverseStateHistory_configuration, φ.cotangentChart_spec.1]
    rfl
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace)
    (fun s => φ.chart (B.domain.configuration (z s))) t (1 : ℝ) = _
  rw [heq]
  have hA : mfderiv 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.ModelSpace)
      A (φ.cotangentChart (σ t)) = A := by
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  rw [hA] at hd
  exact hd.trans hpos

/-- Every C¹ forced Hamiltonian motion reconstructs exactly one C² admissible forced Euler–Lagrange history.
This states the reverse correspondence, including its required gain of regularity. -/
theorem forced_reconstruct_unique {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsForcedMotion (B.phaseForce F) σ) :
    ∃! γ : AdmissibleHistory B.domain I,
      B.restrictedLagrangian.SatisfiesForcedEulerLagrange F γ ∧ B.phaseLift γ = σ ∧
      ∀ t, γ.history t = Q.phaseProjection (σ t) := by
  obtain ⟨γ, hγ⟩ := exists_admissibleHistory_of_stateCurve (B.forcedReverseStateHistory F σ hσ)
    (B.forcedReverseStateHistory F σ hσ).contMDiff (B.forcedReverseStateHistory_time F σ hσ)
    (B.forcedReverseStateHistory_coordinate_velocity F σ hσ)
  have hphase : B.phaseLift γ = σ := by
    apply ContMDiffMap.ext
    intro t
    have hfull : (B.diffeo (γ.stateHistory t)).val = (t.val, σ t) := by
      rw [← B.restricted_legendre, hγ t]
      exact B.forcedReverseStateHistory_legendre F σ hσ t
    rw [B.state_correspondence] at hfull
    exact congrArg Prod.snd hfull
  have hstat : B.restrictedLagrangian.SatisfiesForcedEulerLagrange F γ := by
    apply (B.forcedEulerLagrange_iff_hamiltonian F γ).mpr
    rwa [hphase]
  have hbase (t : I.Point) : γ.history t = Q.phaseProjection (σ t) :=
    (congrArg B.domain.configuration (hγ t)).trans (B.forcedReverseStateHistory_configuration F σ hσ t)
  refine ⟨γ, ⟨hstat, hphase, hbase⟩, ?_⟩
  intro δ hδ
  exact AdmissibleHistory.ext (fun t => (hδ.2.2 t).trans (hbase t).symm)

/-- The full bijection on each interval, not only a one-way motion implication. -/
theorem forced_history_bijection (I : TimeInterval) :
    Function.Bijective (fun γ : {γ : AdmissibleHistory B.domain I //
      B.restrictedLagrangian.SatisfiesForcedEulerLagrange F γ} =>
      (⟨B.phaseLift γ.val, (B.forcedEulerLagrange_iff_hamiltonian F γ.val).mp γ.property⟩ :
        {σ : Hamiltonian.History Q I // B.hamiltonian.IsForcedMotion (B.phaseForce F) σ})) := by
  constructor
  · intro γ δ h
    apply Subtype.ext
    apply AdmissibleHistory.ext
    intro t
    exact congrArg (fun σ : {σ : Hamiltonian.History Q I // B.hamiltonian.IsForcedMotion (B.phaseForce F) σ} =>
      Q.phaseProjection (σ.val t)) h
  · intro σ
    obtain ⟨γ, hγ, _⟩ := B.forced_reconstruct_unique F σ.val σ.property
    exact ⟨⟨γ, hγ.1⟩, Subtype.ext hγ.2.1⟩

end AOCM.Lagrangian.Branch
