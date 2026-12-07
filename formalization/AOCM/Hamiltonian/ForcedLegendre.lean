/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Forced
public import AOCM.Hamiltonian.LegendreCorrespondence
public import AOCM.Lagrangian.Forced

/-!
# Forced Legendre correspondence on a regular branch

The external covector is evaluated at the actual inverse Legendre state.
The force changes the momentum equation, while the first Hamilton equation
still recovers the recorded configuration velocity. No conservative or
symplectic-flow claim is made for this externally forced system.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
-- Branch inverses preserve time and configuration, including the covector base.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Lagrangian.Branch
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D}
  (B : L.Branch) (F : GeneralizedForceLaw B.domain)

/-- The inverse Legendre branch retains the phase state's configuration. -/
theorem inverse_configuration (w : B.phaseDomain.Point) :
    B.domain.configuration (B.diffeo.symm w) = w.val.2.proj := by
  have h := B.formula (B.diffeo.symm w)
  rw [B.diffeo.apply_symm_apply] at h
  exact (congrArg (fun x => x.2.proj) h).symm

/-- The force in Hamiltonian variables is the original covector at the inverse
Legendre state. The inverse-configuration theorem justifies its base fiber. -/
def phaseForce : PhaseForce B.phaseDomain := fun w => by
  rw [← B.inverse_configuration w]
  exact F.toFun (B.diffeo.symm w)

/-- Legendre transport retains the C¹ cotangent-section regularity of the original force. -/
theorem phaseForce_regular :
    ContMDiff Q.extendedPhaseModel Q.cotangentModel 1
      (fun w => (⟨w.val.2.proj, B.phaseForce F w⟩ : Q.CotangentBundle)) := by
  have h := F.regular.comp (B.diffeo.symm.contMDiff.of_le (by simp))
  convert! h using 1
  funext w
  apply Bundle.TotalSpace.ext (B.inverse_configuration w).symm
  rfl

/-- Along the prescribed phase lift, the transported force is the original force. -/
theorem phaseForce_phaseLift {I : TimeInterval} (γ : AdmissibleHistory B.domain I)
    (t : I.Point) (ht : (t.val, B.phaseLift γ t) ∈ B.phaseDomain.openSet) :
    B.phaseForce F ⟨(t.val, B.phaseLift γ t), ht⟩ = F.toFun (γ.stateHistory t) := by
  have hw : (⟨(t.val, B.phaseLift γ t), ht⟩ : B.phaseDomain.Point) =
      B.diffeo (γ.stateHistory t) := Subtype.ext (B.state_correspondence γ t).symm
  unfold phaseForce
  change F.toFun (B.diffeo.symm ⟨(t.val, B.phaseLift γ t), ht⟩) = _
  rw [hw, B.diffeo.symm_apply_apply]

/-- The phase lift preserves and reflects forced Euler–Lagrange motion. -/
theorem forcedEulerLagrange_iff_hamiltonian {I : TimeInterval} (γ : AdmissibleHistory B.domain I) :
    B.restrictedLagrangian.SatisfiesForcedEulerLagrange F γ ↔
      B.hamiltonian.IsForcedMotion (B.phaseForce F) (B.phaseLift γ) := by
  let R := B.restrictedLagrangian
  have hadm (t : I.Point) : (t.val, B.phaseLift γ t) ∈ B.phaseDomain.openSet := by
    rw [← B.state_correspondence γ t]
    exact (B.diffeo (γ.stateHistory t)).property
  rw [B.hamiltonian.forcedMotion_iff_coordinates (B.phaseForce F) (B.phaseLift γ) hadm]
  have hH (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source)
      (w : ℝ × Q.PhaseModelSpace) :
      fderiv ℝ (B.hamiltonian.inChart φ) (t.val, φ.cotangentChart (B.phaseLift γ t)) w =
        w.2.2 (φ.stateChart B.domain (γ.stateHistory t)).2.2 -
          fderiv ℝ (R.inChart φ) (φ.stateChart B.domain (γ.stateHistory t)) (w.1, (w.2.1, 0)) := by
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
      simp only [zero_apply, zero_sub, neg_neg]
      rw [B.phaseForce_phaseLift F γ t (hadm t)]
      exact R.coordinateMomentum_forced_history_rate F γ hEL φ t hφ u
  · intro hHam φ t hφ i
    have he := (hHam φ t hφ).2 (EuclideanSpace.single i 1)
    rw [B.phaseLift_inChart_deriv γ φ t hφ, hH φ t hφ] at he
    simp only [zero_apply, zero_sub, neg_neg] at he
    rw [R.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ]
    let Z : ℝ → Coordinates.State Q.ModelSpace :=
      fun s => φ.stateChart B.domain (I.extend γ.stateHistory s)
    let P : ℝ → Q.CotangentModelSpace := fun s => R.coordinateMomentum φ (Z s)
    have hZ : ContDiffAt ℝ 1 Z t := Lagrangian.stateHistory_inChart_contDiffAt φ γ t.property
      (by simpa only [I.extend_apply] using hφ)
    have hz : Z t ∈ (φ.stateChart B.domain).target := by
      simpa only [Z, I.extend_apply] using (φ.stateChart B.domain).map_source
        ((φ.mem_stateChart_source B.domain (γ.stateHistory t)).mpr hφ)
    have hP : ContDiffAt ℝ 1 P t :=
      ((R.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t : ℝ) hZ
    have hd := ((hP.differentiableAt (by norm_num)).hasDerivAt.clm_apply
      (hasDerivAt_const (t : ℝ) (EuclideanSpace.single i (1 : ℝ)))).deriv
    simp only [map_zero, add_zero] at hd
    rw [B.phaseForce_phaseLift F γ t (hadm t)] at he
    have hf := F.inChart_basis φ (γ.stateHistory t) hφ i
    change F.toFun (γ.stateHistory t)
      (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart (γ.history t))
        (EuclideanSpace.single i 1)) = _ at hf
    erw [hf] at he
    exact hd.trans he

end AOCM.Lagrangian.Branch
