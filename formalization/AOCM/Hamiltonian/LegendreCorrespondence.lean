/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.StateCurve
public import AOCM.Hamiltonian.LegendreCalculus

/-!
# Lagrangian and Hamiltonian histories on a regular branch

The original C² admitted configuration history has a C¹ phase lift. Its
Hamilton equations are equivalent to the checked Euler–Lagrange equations,
and hence to stationarity of the original action. Conversely, the actual branch
inverse and first Hamilton equation reconstruct a unique C² admitted history.
Together these give the original bijection on every time interval.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian.Branch
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D} (B : L.Branch)

/-- The prescribed phase lift has coordinate momentum equal to the original fiber derivative. -/
theorem phaseLift_inChart {I : TimeInterval} (γ : AdmissibleHistory B.domain I)
    (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) :
    B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain (γ.stateHistory t)) =
      (t.val, φ.cotangentChart (B.phaseLift γ t)) := by
  rw [B.restrictedLagrangian.legendre_in_coordinates φ _
    ((φ.mem_stateChart_source B.domain (γ.stateHistory t)).mpr hφ),
    B.restricted_legendre, B.state_correspondence]
  rfl

/-- The phase lift has coordinate position rate v and coordinate momentum rate equal to the ordinary derivative of momentum along the state history. -/
theorem phaseLift_inChart_deriv {I : TimeInterval} (γ : AdmissibleHistory B.domain I)
    (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (B.phaseLift γ s)) t (1 : ℝ) =
      ((φ.stateChart B.domain (γ.stateHistory t)).2.2,
        deriv (fun s : ℝ => B.restrictedLagrangian.coordinateMomentum φ
          (φ.stateChart B.domain (I.extend γ.stateHistory s))) t) := by
  let Z : ℝ → Coordinates.State Q.ModelSpace :=
    fun s => φ.stateChart B.domain (I.extend γ.stateHistory s)
  let P : ℝ → Q.CotangentModelSpace :=
    fun s => B.restrictedLagrangian.coordinateMomentum φ (Z s)
  have hZ : ContDiffAt ℝ 1 Z t := Lagrangian.stateHistory_inChart_contDiffAt φ γ t.property
    (by simpa only [I.extend_apply] using hφ)
  have hz : Z t ∈ (φ.stateChart B.domain).target := by
    simpa only [Z,I.extend_apply] using (φ.stateChart B.domain).map_source
      ((φ.mem_stateChart_source B.domain (γ.stateHistory t)).mpr hφ)
  have hP : ContDiffAt ℝ 1 P t :=
    ((B.restrictedLagrangian.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t:ℝ) hZ
  have hpair := ((hZ.differentiableAt (by norm_num)).hasDerivAt.snd.fst).prodMk
    (hP.differentiableAt (by norm_num)).hasDerivAt
  have hm := (HasFDerivAt.hasMFDerivAt hpair).comp t (I.hasMFDerivAt_val t)
  have heq : (fun s : I.Point => φ.cotangentChart (B.phaseLift γ s)) =ᶠ[𝓝 t]
      (fun s : I.Point => ((Z s).2.1, P s)) := by
    filter_upwards [γ.history.contMDiff.continuous.continuousAt
      (φ.chart.open_source.mem_nhds hφ)] with s hs
    simpa only [Z,P,I.extend_apply,Lagrangian.legendreCoordinates] using (congrArg Prod.snd (B.phaseLift_inChart γ φ s hs)).symm
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s : I.Point => ((Z s).2.1, P s)) t (1 : ℝ) :=
      congrArg (fun A : ℝ →L[ℝ] Q.PhaseModelSpace => A 1) heq.mfderiv_eq
    _ = ((deriv Z t).2.1, deriv P t) := by
      have hh := congrArg (fun A : ℝ →L[ℝ] Q.PhaseModelSpace => A 1) hm.mfderiv
      convert! hh using 1
      change ((deriv Z t).2.1,deriv P t) = (1:ℝ) • ((deriv Z t).2.1,deriv P t)
      exact (one_smul _ _).symm
    _ = ((φ.stateChart B.domain (γ.stateHistory t)).2.2, deriv P t) :=
      Prod.ext (φ.extendedStateHistory_deriv_components γ t hφ).2 rfl

/-- The prescribed phase lift preserves and reflects the original stationary-history and Hamiltonian-motion predicates. -/
theorem stationary_iff_hamiltonian {I : TimeInterval} (γ : AdmissibleHistory B.domain I) :
    B.restrictedLagrangian.IsStationary γ ↔ B.hamiltonian.IsMotion (B.phaseLift γ) := by
  let R := B.restrictedLagrangian
  have hadm (t : I.Point) : (t.val, B.phaseLift γ t) ∈ B.phaseDomain.openSet := by
    rw [← B.state_correspondence γ t]
    exact (B.diffeo (γ.stateHistory t)).property
  rw [R.stationary_iff_eulerLagrange, B.hamiltonian.motion_iff_coordinates (B.phaseLift γ) hadm]
  have hH (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source)
      (w : ℝ × Q.PhaseModelSpace) :
      fderiv ℝ (B.hamiltonian.inChart φ) (t.val,φ.cotangentChart (B.phaseLift γ t)) w =
        w.2.2 (φ.stateChart B.domain (γ.stateHistory t)).2.2 -
          fderiv ℝ (R.inChart φ) (φ.stateChart B.domain (γ.stateHistory t)) (w.1,(w.2.1,0)) := by
    rw [← B.phaseLift_inChart γ φ t hφ]
    exact B.hamiltonian_inChart_fderiv φ (γ.stateHistory t) hφ w
  constructor
  · intro hEL φ t hφ
    dsimp only
    rw [B.phaseLift_inChart_deriv γ φ t hφ]
    constructor
    · intro p
      rw [hH φ t hφ]
      change _ = _ - (fderiv ℝ (R.inChart φ) _) 0
      rw [map_zero, sub_zero]
    · intro u
      rw [hH φ t hφ]
      simp only [zero_apply,zero_sub,neg_neg]
      exact R.coordinateMomentum_history_rate γ hEL φ t hφ u
  · intro hHam φ t hφ i
    have he := (hHam φ t hφ).2 (EuclideanSpace.single i 1)
    rw [B.phaseLift_inChart_deriv γ φ t hφ, hH φ t hφ] at he
    simp only [zero_apply,zero_sub,neg_neg] at he
    rw [R.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ]
    let Z : ℝ → Coordinates.State Q.ModelSpace :=
      fun s => φ.stateChart B.domain (I.extend γ.stateHistory s)
    let P : ℝ → Q.CotangentModelSpace := fun s => R.coordinateMomentum φ (Z s)
    have hZ : ContDiffAt ℝ 1 Z t := Lagrangian.stateHistory_inChart_contDiffAt φ γ t.property
      (by simpa only [I.extend_apply] using hφ)
    have hz : Z t ∈ (φ.stateChart B.domain).target := by
      simpa only [Z,I.extend_apply] using (φ.stateChart B.domain).map_source
        ((φ.mem_stateChart_source B.domain (γ.stateHistory t)).mpr hφ)
    have hP : ContDiffAt ℝ 1 P t :=
      ((R.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t:ℝ) hZ
    have hd := ((hP.differentiableAt (by norm_num)).hasDerivAt.clm_apply
      (hasDerivAt_const (t:ℝ) (EuclideanSpace.single i (1:ℝ)))).deriv
    simp only [map_zero,add_zero] at hd
    exact hd.trans he

variable {I : TimeInterval}

/-- The actual branch inverse applied to an admitted C¹ Hamiltonian history, with its inherited C¹ regularity. -/
def reverseStateHistory (σ : Hamiltonian.History Q I) (hσ : B.hamiltonian.IsMotion σ) :
    ContMDiffMap 𝓘(ℝ, ℝ) Q.evolutionModel I.Point B.domain.Point 1 := by
  let lift : I.Point → B.phaseDomain.Point := fun t => ⟨(t.val,σ t),(hσ t).choose⟩
  have hlift : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1 lift := by
    have hbase : ContMDiff 𝓘(ℝ, ℝ) Q.extendedPhaseModel 1
        (Subtype.val ∘ lift) := contMDiff_subtype_val.prodMk σ.contMDiff
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff lift Set.univ t).mp (hbase t)
  exact ⟨B.diffeo.symm ∘ lift,(B.diffeo.symm.contMDiff.of_le (by simp)).comp hlift⟩

/-- The inverse state history has exactly the original time and phase history as its Legendre image. -/
theorem reverseStateHistory_legendre (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsMotion σ) (t : I.Point) :
    B.restrictedLagrangian.legendre (B.reverseStateHistory σ hσ t) = (t.val,σ t) := by
  rw [B.restricted_legendre]
  change (B.diffeo (B.diffeo.symm ⟨(t.val,σ t),(hσ t).choose⟩)).val = _
  rw [B.diffeo.apply_symm_apply]

/-- The inverse branch retains the physical time of the given phase history. -/
theorem reverseStateHistory_time (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsMotion σ) (t : I.Point) :
    B.domain.time (B.reverseStateHistory σ hσ t) = t.val :=
  congrArg Prod.fst (B.reverseStateHistory_legendre σ hσ t)

/-- The reconstructed state configuration is the base projection of the given phase history. -/
theorem reverseStateHistory_configuration (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsMotion σ) (t : I.Point) :
    B.domain.configuration (B.reverseStateHistory σ hσ t) = Q.phaseProjection (σ t) :=
  congrArg (fun z => z.2.proj) (B.reverseStateHistory_legendre σ hσ t)

/-- The first Hamilton equation makes the reconstructed coordinate position derivative equal its recorded velocity. -/
theorem reverseStateHistory_coordinate_velocity (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsMotion σ) (φ : ConfigurationChart Q) (t : I.Point)
    (hφ : B.domain.configuration (B.reverseStateHistory σ hσ t) ∈ φ.chart.source) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace)
        (fun s => φ.chart (B.domain.configuration (B.reverseStateHistory σ hσ s))) t (1 : ℝ) =
      (φ.stateChart B.domain (B.reverseStateHistory σ hσ t)).2.2 := by
  let z := B.reverseStateHistory σ hσ
  have ht : (σ t).proj ∈ φ.chart.source := by
    rw [B.reverseStateHistory_configuration] at hφ
    exact hφ
  have hc := (B.hamiltonian.motion_iff_coordinates σ (fun s => (hσ s).choose)).mp hσ φ t ht
  have hcoord : B.restrictedLagrangian.legendreCoordinates φ (φ.stateChart B.domain (z t)) =
      (t.val,φ.cotangentChart (σ t)) := by
    rw [B.restrictedLagrangian.legendre_in_coordinates φ _
      ((φ.mem_stateChart_source B.domain (z t)).mpr hφ), B.reverseStateHistory_legendre]
    rfl
  have hH (p : Q.CotangentModelSpace) :=
    B.hamiltonian_inChart_fderiv φ (z t) hφ (0,(0,p))
  have hpos : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
      (fun s => φ.cotangentChart (σ s)) t (1:ℝ)).1 = (φ.stateChart B.domain (z t)).2.2 := by
    apply PiLp.ext
    intro i
    let p : Q.CotangentModelSpace := PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) i
    have hp := hH p
    rw [hcoord] at hp
    have hh := (hc.1 p).trans hp
    change _ = _ - (fderiv ℝ (B.restrictedLagrangian.inChart φ) _) 0 at hh
    rw [map_zero,sub_zero] at hh
    exact hh
  have hσφ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace) 1
      (fun s => φ.cotangentChart (σ s)) t := by
    have hs : σ t ∈ φ.cotangentChart.source := by rw [φ.cotangentChart_spec.2.1]; exact ht
    exact ((φ.cotangentChart_contMDiffAt hs).of_le (by simp)).comp t (σ.contMDiff t)
  let A := ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace
  have hd := mfderiv_comp_apply t ((A.contMDiff (n := ∞)).mdifferentiableAt (by simp))
    (hσφ.mdifferentiableAt (by simp)) (1:ℝ)
  have heq : (fun s : I.Point => φ.chart (B.domain.configuration (z s))) =
      (fun s : I.Point => A (φ.cotangentChart (σ s))) := by
    funext s
    rw [B.reverseStateHistory_configuration,φ.cotangentChart_spec.1]
    rfl
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace)
    (fun s => φ.chart (B.domain.configuration (z s))) t (1:ℝ) = _
  rw [heq]
  have hA : mfderiv 𝓘(ℝ, Q.PhaseModelSpace) 𝓘(ℝ, Q.ModelSpace)
      A (φ.cotangentChart (σ t)) = A := by
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  rw [hA] at hd
  exact hd.trans hpos

/-- Every C¹ Hamiltonian motion reconstructs exactly one C² admissible stationary history.
This states the reverse correspondence, including its required gain of regularity. -/
theorem reconstruct_unique {I : TimeInterval} (σ : Hamiltonian.History Q I)
    (hσ : B.hamiltonian.IsMotion σ) :
    ∃! γ : AdmissibleHistory B.domain I,
      B.restrictedLagrangian.IsStationary γ ∧ B.phaseLift γ = σ ∧
      ∀ t, γ.history t = Q.phaseProjection (σ t) := by
  obtain ⟨γ,hγ⟩ := exists_admissibleHistory_of_stateCurve (B.reverseStateHistory σ hσ)
    (B.reverseStateHistory σ hσ).contMDiff (B.reverseStateHistory_time σ hσ)
    (B.reverseStateHistory_coordinate_velocity σ hσ)
  have hphase : B.phaseLift γ = σ := by
    apply ContMDiffMap.ext
    intro t
    have hfull : (B.diffeo (γ.stateHistory t)).val = (t.val,σ t) := by
      rw [← B.restricted_legendre, hγ t]
      exact B.reverseStateHistory_legendre σ hσ t
    rw [B.state_correspondence] at hfull
    exact congrArg Prod.snd hfull
  have hstat : B.restrictedLagrangian.IsStationary γ := by
    apply (B.stationary_iff_hamiltonian γ).mpr
    rwa [hphase]
  have hbase (t : I.Point) : γ.history t = Q.phaseProjection (σ t) :=
    (congrArg B.domain.configuration (hγ t)).trans (B.reverseStateHistory_configuration σ hσ t)
  refine ⟨γ,⟨hstat,hphase,hbase⟩,?_⟩
  intro δ hδ
  exact AdmissibleHistory.ext (fun t => (hδ.2.2 t).trans (hbase t).symm)

/-- The full bijection on each interval, not only a one-way motion implication. -/
theorem history_bijection (I : TimeInterval) :
    Function.Bijective (fun γ : {γ : AdmissibleHistory B.domain I // B.restrictedLagrangian.IsStationary γ} =>
      (⟨B.phaseLift γ.val, (B.stationary_iff_hamiltonian γ.val).mp γ.property⟩ :
        {σ : Hamiltonian.History Q I // B.hamiltonian.IsMotion σ})) := by
  constructor
  · intro γ δ h
    apply Subtype.ext
    apply AdmissibleHistory.ext
    intro t
    exact congrArg (fun σ : {σ : Hamiltonian.History Q I // B.hamiltonian.IsMotion σ} =>
      Q.phaseProjection (σ.val t)) h
  · intro σ
    obtain ⟨γ,hγ,_⟩ := B.reconstruct_unique σ.val σ.property
    exact ⟨⟨γ,hγ.1⟩,Subtype.ext hγ.2.1⟩

end AOCM.Lagrangian.Branch
