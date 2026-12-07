/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CaldirolaKanai.Lagrangian
public import AOCM.Hamiltonian.Legendre
public import AOCM.Models.CartesianPhase

/-!
# The Caldirola–Kanai Hamiltonian and global Legendre inverse

The explicit smooth Hamiltonian equals Lagrangian energy along the actual
Legendre map. Its intrinsic motion predicate is equivalent to the two scalar
Hamilton equations. The momentum formula yields a smooth global inverse of
the full time-dependent Legendre map, proving hyperregularity.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples.CaldirolaKanai

abbrev Q := Cartesian.configuration 1
abbrev P := ℝ × (E × (E →L[ℝ] ℝ))

def e : E := EuclideanSpace.single (0 : Fin 1) 1

theorem vector_expansion (u : E) : u = u 0 • e := by
  ext i
  fin_cases i
  simp [e]

theorem covector_apply (p : E →L[ℝ] ℝ) (u : E) : p u = p e * u 0 := by
  calc
    p u = p (u 0 • e) := congrArg p (vector_expansion u)
    _ = p e * u 0 := by rw [map_smul]; exact mul_comm _ _

def phaseX : P →L[ℝ] ℝ := (evaluation (0 : Fin 1)).comp
  ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (E × (E →L[ℝ] ℝ))))
def phaseP : P →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp
  ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (E × (E →L[ℝ] ℝ))))
def phaseTime : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × (E →L[ℝ] ℝ))

def hamiltonianFormula (m k β : ℝ) (y : P) : ℝ :=
  Real.exp (-β*y.1) * (y.2.2 e)^2 / (2*m) + k/2*Real.exp (β*y.1)*(y.2.1 0)^2

theorem hamiltonianFormula_smooth (m k β : ℝ) : ContDiff ℝ ∞ (hamiltonianFormula m k β) :=
  (((contDiff_const.mul phaseTime.contDiff).exp).mul (phaseP.contDiff.pow 2)).div_const (2*m) |>.add
    ((contDiff_const.mul (contDiff_const.mul phaseTime.contDiff).exp).mul (phaseX.contDiff.pow 2))

def hamiltonian (m k β : ℝ) : Hamiltonian (PhaseDomain.full Q) :=
  Cartesian.hamiltonian (hamiltonianFormula m k β) (hamiltonianFormula_smooth m k β)

theorem hamiltonian_apply (m k β : ℝ) (z : (PhaseDomain.full Q).Point) :
    hamiltonian m k β z = Real.exp (-β*z.val.1) * (phaseMomentum z.val.2)^2 / (2*m) +
      k/2 * Real.exp (β*z.val.1) * (phasePosition z.val.2)^2 := by
  change hamiltonianFormula m k β (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2) = _
  rw [Cartesian.cotangentChart_apply]
  rfl

theorem hamiltonianFormula_phase_fderiv (m k β : ℝ) (hm : m ≠ 0) (y : P)
    (u : E) (p : E →L[ℝ] ℝ) :
    fderiv ℝ (hamiltonianFormula m k β) y (0,(u,p)) =
      Real.exp (-β*y.1) * y.2.2 e / m * p e + k * Real.exp (β*y.1) * y.2.1 0 * u 0 := by
  have ht := ((phaseTime.hasFDerivAt (x := y)).const_mul β).exp
  have ht' := ((phaseTime.hasFDerivAt (x := y)).const_mul (-β)).exp
  have hp := (phaseP.hasFDerivAt (x := y)).pow 2
  have hx := (phaseX.hasFDerivAt (x := y)).pow 2
  have h := (((ht'.mul hp).mul_const (2*m)⁻¹).add ((ht.const_mul (k/2)).mul hx)).fderiv
  have he := congrArg (fun A => A (0,(u,p))) h
  change fderiv ℝ (hamiltonianFormula m k β) y (0,(u,p)) = _ at he
  rw [he]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change (2*m)⁻¹*(Real.exp (-β*y.1)*(2*(y.2.2 e)*(p e)) + (y.2.2 e)^2*(Real.exp (-β*y.1)*(-β*0))) +
    (k/2*Real.exp (β*y.1)*(2*y.2.1 0*u 0) + (y.2.1 0)^2*(k/2*(Real.exp (β*y.1)*(β*0)))) = _
  field_simp [hm]
  ring

theorem hamiltonian_legendre_energy (m k β : ℝ) (z : (Cartesian.domain 1).Point) :
    hamiltonian m k β ⟨(lagrangian m k β).legendre z, Set.mem_univ _⟩ =
      (lagrangian m k β).energy z := by
  rw [hamiltonian_apply, energy]
  change Real.exp (-β*z.val.1)*((lagrangian m k β).momentum z e)^2/(2*m) +
    k/2*Real.exp (β*z.val.1)*(position 1 z 0)^2 = _
  rw [momentum]
  change Real.exp (-β*z.val.1)*((m*Real.exp (β*z.val.1)*velocity 1 z 0)*e 0)^2/(2*m)+ _ = _
  have he0 : e 0 = 1 := by simp [e]
  rw [he0]
  rw [neg_mul, Real.exp_neg]
  unfold oscillatorEnergy
  field_simp

end AOCM.VariationalExamples.CaldirolaKanai

namespace AOCM.VariationalExamples.CaldirolaKanai

theorem hamiltonian_motion (m k β : ℝ) (hm : 0 < m) {I : TimeInterval}
    (σ : Hamiltonian.History Q I) :
    (hamiltonian m k β).IsMotion σ ↔ ∀ t,
      I.scalarDeriv (phasePosition ∘ σ) t = Real.exp (-β*t.val)*phaseMomentum (σ t)/m ∧
      I.scalarDeriv (phaseMomentum ∘ σ) t = -k*Real.exp (β*t.val)*phasePosition (σ t) := by
  rw [(hamiltonian m k β).motion_iff_coordinates_chart σ (fun _ => Set.mem_univ _)
    (Cartesian.chart 1) (fun _ => Set.mem_univ _)]
  apply forall_congr'
  intro t
  let Z : I.Point → Q.PhaseModelSpace := fun s => (Cartesian.chart 1).cotangentChart (σ s)
  have hZ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace) 1 Z :=
    (Cartesian.cotangentChart_smooth.of_le (by simp)).comp σ.contMDiff
  let dx : E × (E →L[ℝ] ℝ) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace) Z t (1 : ℝ)
  let A : Q.PhaseModelSpace →L[ℝ] ℝ := (evaluation (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
  let B : Q.PhaseModelSpace →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
  have ha : A ∘ Z = phasePosition ∘ σ := by
    funext s
    change A ((Cartesian.chart 1).cotangentChart (σ s)) = _
    rw [Cartesian.cotangentChart_apply]
    rfl
  have hb : B ∘ Z = phaseMomentum ∘ σ := by
    funext s
    change B ((Cartesian.chart 1).cotangentChart (σ s)) = _
    rw [Cartesian.cotangentChart_apply]
    rfl
  have hdq := IntervalCoordinates.linearMap_mfderiv Z hZ A t
  have hdp := IntervalCoordinates.linearMap_mfderiv Z hZ B t
  rw [ha] at hdq
  rw [hb] at hdp
  change (show E from dx.1) 0 = I.scalarDeriv (phasePosition ∘ σ) t at hdq
  change dx.2 e = I.scalarDeriv (phaseMomentum ∘ σ) t at hdp
  simp only [hamiltonian, Cartesian.hamiltonian_inChart]
  change ((∀ p : E →L[ℝ] ℝ, p dx.1 = fderiv ℝ (hamiltonianFormula m k β)
      (t.val, (Cartesian.chart 1).cotangentChart (σ t)) (0,(0,p))) ∧
    (∀ u : E, dx.2 u = -fderiv ℝ (hamiltonianFormula m k β)
      (t.val, (Cartesian.chart 1).cotangentChart (σ t)) (0,(u,0)))) ↔ _
  simp_rw [hamiltonianFormula_phase_fderiv m k β (ne_of_gt hm)]
  rw [Cartesian.cotangentChart_apply]
  simp only [PiLp.zero_apply, zero_apply, mul_zero, add_zero, zero_add, ← neg_mul]
  change ((∀ p : E →L[ℝ] ℝ, p dx.1 = Real.exp (-β*t.val)*phaseMomentum (σ t)/m*p e) ∧
    (∀ u : E, dx.2 u = -k*Real.exp (β*t.val)*phasePosition (σ t)*u 0)) ↔ _
  constructor
  · rintro ⟨hq,hp⟩
    have h1 := hq (evaluation (0 : Fin 1))
    have h2 := hp e
    change (show E from dx.1) 0 = _ at h1
    have he0 : e 0 = 1 := by simp [e]
    have hev : evaluation (0 : Fin 1) e = 1 := he0
    rw [hdq, hev, mul_one] at h1
    rw [hdp, he0, mul_one] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hq,hp⟩
    constructor
    · intro p
      rw [covector_apply p dx.1, hdq, hq]
      ring
    · intro u
      rw [covector_apply dx.2 u, hdp, hp]

/-- The inverse Legendre formula expressed in global Cartesian coordinates. -/
def inverseCoordinates (m β : ℝ) (y : P) : S :=
  (y.1,(y.2.1,(Real.exp (-β*y.1)/m*(y.2.2 e)) • e))

theorem inverseCoordinates_smooth (m β : ℝ) : ContDiff ℝ ∞ (inverseCoordinates m β) := by
  have hv : ContDiff ℝ ∞ (fun y : P => (Real.exp (-β*y.1)/m*(y.2.2 e)) • e) :=
    ((((contDiff_const.mul phaseTime.contDiff).exp).div_const m).mul phaseP.contDiff).smul contDiff_const
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hv)

def inverseState (m β : ℝ) (w : Q.ExtendedPhaseSpace) : (Cartesian.domain 1).Point :=
  ((Cartesian.chart 1).stateChart (Cartesian.domain 1)).symm
    (inverseCoordinates m β (w.1,(Cartesian.chart 1).cotangentChart w.2))

theorem inverseState_formula (m β : ℝ) (w : Q.ExtendedPhaseSpace) :
    inverseState m β w =
      ⟨Q.state w.1 w.2.proj ((Real.exp (-β*w.1)/m*phaseMomentum w.2) • e), Set.mem_univ _⟩ := by
  unfold inverseState
  rw [Cartesian.cotangentChart_apply]
  let z : (Cartesian.domain 1).Point :=
    ⟨Q.state w.1 w.2.proj ((Real.exp (-β*w.1)/m*phaseMomentum w.2) • e), Set.mem_univ _⟩
  have hz : (Cartesian.chart 1).stateChart (Cartesian.domain 1) z =
      inverseCoordinates m β (w.1,(w.2.proj,w.2.snd)) := by
    rw [Cartesian.stateChart_apply]
    rfl
  rw [← hz, ((Cartesian.chart 1).stateChart (Cartesian.domain 1)).left_inv
    (((Cartesian.chart 1).mem_stateChart_source (Cartesian.domain 1) z).mpr (Set.mem_univ _))]

theorem inverseState_smooth (m β : ℝ) :
    ContMDiff Q.extendedPhaseModel Q.evolutionModel ∞ (inverseState m β) := by
  have hy : ContMDiff Q.extendedPhaseModel 𝓘(ℝ, P) ∞
      (fun w : Q.ExtendedPhaseSpace => (show P from (w.1,(Cartesian.chart 1).cotangentChart w.2))) :=
    contMDiff_fst.prodMk_space (Cartesian.cotangentChart_smooth.comp contMDiff_snd)
  have hi : ContMDiff 𝓘(ℝ, S) Q.evolutionModel ∞
      (fun y : S => ((Cartesian.chart 1).stateChart (Cartesian.domain 1)).symm y) := by
    intro y
    have ht : y ∈ ((Cartesian.chart 1).stateChart (Cartesian.domain 1)).target := by
      obtain ⟨z,rfl⟩ := Cartesian.stateChart_surjective y
      exact ((Cartesian.chart 1).stateChart (Cartesian.domain 1)).map_source
        (((Cartesian.chart 1).mem_stateChart_source (Cartesian.domain 1) z).mpr (Set.mem_univ _))
    exact ((Cartesian.chart 1).stateChart_symm_smooth (Cartesian.domain 1) y ht).contMDiffAt
      (((Cartesian.chart 1).stateChart (Cartesian.domain 1)).open_target.mem_nhds ht)
  exact hi.comp ((inverseCoordinates_smooth m β).contMDiff.comp hy)

theorem inverseState_legendre (m k β : ℝ) (hm : 0 < m) (z : (Cartesian.domain 1).Point) :
    inverseState m β ((lagrangian m k β).legendre z) = z := by
  rw [inverseState_formula]
  have hp : phaseMomentum ((lagrangian m k β).legendre z).2 =
      m*Real.exp (β*z.val.1)*velocity 1 z 0 := by
    change (lagrangian m k β).momentum z e = _
    rw [momentum]
    change (m*Real.exp (β*z.val.1)*velocity 1 z 0)*e 0 = _
    simp [e]
  have hv : (Real.exp (-β*z.val.1)/m*phaseMomentum ((lagrangian m k β).legendre z).2) • e = velocity 1 z := by
    rw [hp]
    have hc : Real.exp (-β*z.val.1)/m*(m*Real.exp (β*z.val.1)*velocity 1 z 0) = velocity 1 z 0 := by
      rw [neg_mul, Real.exp_neg]
      field_simp [ne_of_gt hm]
    rw [hc]
    exact (vector_expansion (velocity 1 z)).symm
  apply Subtype.ext
  change Q.state z.val.1 z.val.2.proj
    ((Real.exp (-β*z.val.1)/m*phaseMomentum ((lagrangian m k β).legendre z).2) • e) = z.val
  rw [hv]
  rfl

theorem legendre_inverseState (m k β : ℝ) (hm : 0 < m) (w : Q.ExtendedPhaseSpace) :
    (lagrangian m k β).legendre (inverseState m β w) = w := by
  rw [inverseState_formula]
  let z : (Cartesian.domain 1).Point :=
    ⟨Q.state w.1 w.2.proj ((Real.exp (-β*w.1)/m*phaseMomentum w.2) • e), Set.mem_univ _⟩
  have hp : (lagrangian m k β).momentum z = w.2.snd := by
    rw [momentum]
    apply ContinuousLinearMap.ext
    intro u
    change (m*Real.exp (β*w.1)*(((Real.exp (-β*w.1)/m*phaseMomentum w.2) • e : E) 0))*u 0 = w.2.snd u
    let p : E →L[ℝ] ℝ := w.2.snd
    change (m*Real.exp (β*w.1)*(((Real.exp (-β*w.1)/m*phaseMomentum w.2) • e : E) 0))*u 0 = p u
    rw [covector_apply p u]
    have he0 : e 0 = 1 := by simp [e]
    simp only [PiLp.smul_apply, smul_eq_mul, he0, mul_one]
    change m*Real.exp (β*w.1)*(Real.exp (-β*w.1)/m*(w.2.snd e))*u 0 = w.2.snd e*u 0
    rw [neg_mul, Real.exp_neg]
    field_simp [ne_of_gt hm]
  change (w.1,(⟨w.2.proj,(lagrangian m k β).momentum z⟩ : Q.PhaseSpace)) = w
  rw [hp]

/-- The full time-dependent Legendre map has its explicit smooth global inverse. -/
def legendreDiffeomorph (m k β : ℝ) (hm : 0 < m) :
    Diffeomorph Q.evolutionModel Q.extendedPhaseModel
      (Cartesian.domain 1).Point Q.ExtendedPhaseSpace ∞ where
  toFun := (lagrangian m k β).legendre
  invFun := inverseState m β
  left_inv := inverseState_legendre m k β hm
  right_inv := legendre_inverseState m k β hm
  contMDiff_toFun := (lagrangian m k β).legendre_smooth
  contMDiff_invFun := inverseState_smooth m β

theorem hyperregular (m k β : ℝ) (hm : 0 < m) : (lagrangian m k β).IsHyperregular :=
  ⟨legendreDiffeomorph m k β hm, fun _ => rfl⟩

end AOCM.VariationalExamples.CaldirolaKanai

