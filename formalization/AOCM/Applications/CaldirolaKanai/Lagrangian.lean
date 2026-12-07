/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.CartesianVariational

/-!
# The Caldirola–Kanai Lagrangian

The actual exponential-weighted oscillator has the prescribed fiber momentum,
invertible Hessian, Euler–Lagrange equation and energy. Its stationary histories
satisfy the damped oscillator equation and the ordinary mechanical-energy decay
identity. The Lagrangian energy includes the exponential time factor.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.VariationalExamples.CaldirolaKanai

abbrev E := Cartesian.Space 1
abbrev S := Coordinates.State E

def x : S →L[ℝ] ℝ := positionEvaluation (0 : Fin 1)
def v : S →L[ℝ] ℝ := (evaluation (0 : Fin 1)).comp
  ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E)))
def time : S →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × E)

def formula (m k β : ℝ) (y : S) : ℝ :=
  Real.exp (β * y.1) * (m / 2 * (y.2.2 0)^2 - k / 2 * (y.2.1 0)^2)

theorem formula_smooth (m k β : ℝ) : ContDiff ℝ ∞ (formula m k β) := by
  exact ((contDiff_const.mul time.contDiff).exp).mul
    ((contDiff_const.mul (v.contDiff.pow 2)).sub (contDiff_const.mul (x.contDiff.pow 2)))

def lagrangian (m k β : ℝ) : Lagrangian (Cartesian.domain 1) :=
  Cartesian.lagrangian (formula m k β) (formula_smooth m k β)

theorem lagrangian_apply (m k β : ℝ) (z : (Cartesian.domain 1).Point) :
    lagrangian m k β z = Real.exp (β * z.val.1) *
      (m / 2 * (velocity 1 z 0)^2 - k / 2 * (position 1 z 0)^2) := by
  change formula m k β ((Cartesian.chart 1).stateChart (Cartesian.domain 1) z) = _
  rw [Cartesian.stateChart_apply]
  rfl

theorem fiber_hasFDerivAt (m k β t : ℝ) (q u : E) :
    HasFDerivAt (fun w : E => formula m k β (t,(q,w)))
      ((m * Real.exp (β*t) * u 0) • evaluation (0 : Fin 1)) u := by
  have h := ((((evaluation (0 : Fin 1)).hasFDerivAt (x := u)).pow 2).const_mul (m/2)).sub_const
    (k/2*(q 0)^2)
  have hh := h.const_mul (Real.exp (β*t))
  convert! hh using 1
  ext w
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change (m * Real.exp (β*t) * u 0) * w 0 =
    Real.exp (β*t) * (m/2 * (2 * u 0 * w 0))
  ring

theorem momentum (m k β : ℝ) (z : (Cartesian.domain 1).Point) :
    (lagrangian m k β).momentum z =
      (m * Real.exp (β*z.val.1) * velocity 1 z 0) • evaluation (0 : Fin 1) := by
  rw [lagrangian, Cartesian.lagrangian_momentum]
  exact (fiber_hasFDerivAt m k β _ _ _).fderiv

theorem hessian (m k β : ℝ) (z : (Cartesian.domain 1).Point) (u w : E) :
    (lagrangian m k β).velocityHessian z u w =
      m * Real.exp (β*z.val.1) * u 0 * w 0 := by
  rw [lagrangian, Cartesian.lagrangian_velocityHessian]
  have hd : fderiv ℝ (fun w : E => formula m k β (z.val.1,(z.val.2.proj,w))) =
      fun w => (m * Real.exp (β*z.val.1) * w 0) • evaluation (0 : Fin 1) := by
    funext w
    exact (fiber_hasFDerivAt m k β _ _ w).fderiv
  rw [hd]
  have h := ((((evaluation (0 : Fin 1)).hasFDerivAt (x := velocity 1 z)).const_mul
    (m * Real.exp (β*z.val.1))).smul_const (evaluation (0 : Fin 1))).fderiv
  exact congrArg (fun A => A u w) h

theorem regular (m k β : ℝ) (hm : 0 < m) : (lagrangian m k β).IsRegular := by
  intro z
  have hinj : Function.Injective ((lagrangian m k β).velocityHessian z) := by
    apply ((lagrangian m k β).velocityHessian z).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have h := congrArg (fun p => p (show E from EuclideanSpace.single (0 : Fin 1) 1)) hu
    erw [hessian] at h
    have hm0 := ne_of_gt hm
    norm_num [hm0] at h
    change (show E from u) = 0
    ext i
    fin_cases i
    exact h
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

theorem energy (m k β : ℝ) (z : (Cartesian.domain 1).Point) :
    (lagrangian m k β).energy z = Real.exp (β*z.val.1) * oscillatorEnergy m k z := by
  unfold Lagrangian.energy
  rw [momentum, lagrangian_apply]
  change (m * Real.exp (β*z.val.1) * velocity 1 z 0) * velocity 1 z 0 - _ = _
  unfold oscillatorEnergy
  ring

theorem formula_fderiv (m k β : ℝ) (y w : S) :
    fderiv ℝ (formula m k β) y w =
      Real.exp (β*y.1) * (β*w.1*(m/2*(y.2.2 0)^2-k/2*(y.2.1 0)^2) +
        m*y.2.2 0*w.2.2 0-k*y.2.1 0*w.2.1 0) := by
  have ht := (((time.hasFDerivAt (x := y)).const_mul β).exp)
  have hv := ((v.hasFDerivAt (x := y)).pow 2).const_mul (m/2)
  have hx := ((x.hasFDerivAt (x := y)).pow 2).const_mul (k/2)
  have h := (ht.mul (hv.sub hx)).fderiv
  have he := congrArg (fun A => A w) h
  change fderiv ℝ (formula m k β) y w = _ at he
  rw [he]
  simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change Real.exp (β*y.1) * (m/2*(2*y.2.2 0*w.2.2 0) -
    k/2*(2*y.2.1 0*w.2.1 0)) +
    (m/2*(y.2.2 0)^2-k/2*(y.2.1 0)^2)*(Real.exp (β*y.1)*(β*w.1)) = _
  ring

theorem partialV (m k β : ℝ) :
    (lagrangian m k β).partialV (Cartesian.chart 1) (0 : Fin 1) =
      fun y : S => m * Real.exp (β*y.1) * y.2.2 0 := by
  funext y
  simp only [Lagrangian.partialV, lagrangian, Cartesian.lagrangian_inChart]
  change fderiv ℝ (formula m k β) y (0,(0,EuclideanSpace.single 0 1)) = _
  rw [formula_fderiv]
  simp
  ring

theorem partialX (m k β : ℝ) (y : S) :
    (lagrangian m k β).partialX (Cartesian.chart 1) (0 : Fin 1) y = -k * Real.exp (β*y.1) * y.2.1 0 := by
  simp only [Lagrangian.partialX, lagrangian, Cartesian.lagrangian_inChart]
  change fderiv ℝ (formula m k β) y (0,(EuclideanSpace.single 0 1,0)) = _
  rw [formula_fderiv]
  simp
  ring

theorem momentumFormula_smooth (m β : ℝ) :
    ContDiff ℝ ∞ (fun y : S => m * Real.exp (β*y.1) * y.2.2 0) :=
  (contDiff_const.mul (contDiff_const.mul time.contDiff).exp).mul v.contDiff

theorem momentumFormula_fderiv (m β : ℝ) (y w : S) :
    fderiv ℝ (fun y : S => m * Real.exp (β*y.1) * y.2.2 0) y w =
      m * Real.exp (β*y.1) * (w.2.2 0 + β*w.1*y.2.2 0) := by
  have h := (((((time.hasFDerivAt (x := y)).const_mul β).exp).const_mul m).mul
    v.hasFDerivAt).fderiv
  have he := congrArg (fun A => A w) h
  change fderiv ℝ (fun y : S => m * Real.exp (β*y.1) * y.2.2 0) y w = _ at he
  rw [he]
  change m*Real.exp (β*y.1)*w.2.2 0 + y.2.2 0*(m*(Real.exp (β*y.1)*(β*w.1))) = _
  ring

theorem stationary (m k β : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory (Cartesian.domain 1) I) :
    (lagrangian m k β).IsStationary γ ↔ ∀ t,
      m * (show E from IntervalCoordinates.acceleration γ.history t) 0 +
      m * β * (show E from γ.history.velocity t) 0 + k * (show E from γ.history t) 0 = 0 := by
  rw [(lagrangian m k β).stationary_iff_eulerLagrange_chart γ (Cartesian.chart 1)
    (fun _ => Set.mem_univ _)]
  have hi : (∀ (t : I.Point) (i : Fin 1),
      I.scalarDeriv (fun s => (lagrangian m k β).partialV (Cartesian.chart 1) i
        ((Cartesian.chart 1).stateChart (Cartesian.domain 1) (γ.stateHistory s))) t =
      (lagrangian m k β).partialX (Cartesian.chart 1) i
        ((Cartesian.chart 1).stateChart (Cartesian.domain 1) (γ.stateHistory t))) ↔
    ∀ t : I.Point,
      I.scalarDeriv (fun s => (lagrangian m k β).partialV (Cartesian.chart 1) (0 : Fin 1)
        ((Cartesian.chart 1).stateChart (Cartesian.domain 1) (γ.stateHistory s))) t =
      (lagrangian m k β).partialX (Cartesian.chart 1) (0 : Fin 1)
        ((Cartesian.chart 1).stateChart (Cartesian.domain 1) (γ.stateHistory t)) := by
    constructor
    · intro h t; exact h t 0
    · intro h t i; fin_cases i; exact h t
  erw [hi]
  rw [partialV]
  simp_rw [Cartesian.stateHistory_scalarRate γ _ ((momentumFormula_smooth m β).of_le (by simp)),
    momentumFormula_fderiv, partialX, Cartesian.stateChart_apply]
  apply forall_congr'
  intro t
  change m*Real.exp (β*t.val)*((show E from IntervalCoordinates.acceleration γ.history t) 0 +
    β*1*(show E from γ.history.velocity t) 0) =
    -k*Real.exp (β*t.val)*(show E from γ.history t) 0 ↔ _
  have he := Real.exp_pos (β*t.val)
  constructor <;> intro h <;> nlinarith

end AOCM.VariationalExamples.CaldirolaKanai

namespace AOCM.VariationalExamples.CaldirolaKanai

def mechanicalFormula (m k : ℝ) (y : S) : ℝ := m/2*(y.2.2 0)^2+k/2*(y.2.1 0)^2

theorem mechanicalFormula_smooth (m k : ℝ) : ContDiff ℝ ∞ (mechanicalFormula m k) :=
  (contDiff_const.mul (v.contDiff.pow 2)).add (contDiff_const.mul (x.contDiff.pow 2))

theorem mechanicalFormula_fderiv (m k : ℝ) (y w : S) :
    fderiv ℝ (mechanicalFormula m k) y w = m*y.2.2 0*w.2.2 0+k*y.2.1 0*w.2.1 0 := by
  have h := ((((v.hasFDerivAt (x := y)).pow 2).const_mul (m/2)).add
    (((x.hasFDerivAt (x := y)).pow 2).const_mul (k/2))).fderiv
  have he := congrArg (fun A => A w) h
  change fderiv ℝ (mechanicalFormula m k) y w = _ at he
  rw [he]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change m/2*(2*y.2.2 0*w.2.2 0)+k/2*(2*y.2.1 0*w.2.1 0) = _
  ring

theorem mechanicalEnergy_decay (m k β : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory (Cartesian.domain 1) I) (hγ : (lagrangian m k β).IsStationary γ)
    (t : I.Point) : I.scalarDeriv (oscillatorEnergy m k ∘ γ.stateHistory) t =
      -m*β*((show E from γ.history.velocity t) 0)^2 := by
  have he : oscillatorEnergy m k ∘ γ.stateHistory =
      fun s => mechanicalFormula m k ((Cartesian.chart 1).stateChart (Cartesian.domain 1) (γ.stateHistory s)) := by
    funext s
    rw [Cartesian.stateChart_apply]
    rfl
  rw [he, Cartesian.stateHistory_scalarRate γ _ ((mechanicalFormula_smooth m k).of_le (by simp)),
    mechanicalFormula_fderiv]
  have h := (stationary m k β γ).mp hγ t
  change m*(show E from γ.history.velocity t) 0*(show E from IntervalCoordinates.acceleration γ.history t) 0 +
    k*(show E from γ.history t) 0*(show E from γ.history.velocity t) 0 = _
  linear_combination (show E from γ.history.velocity t) 0 * h

end AOCM.VariationalExamples.CaldirolaKanai

