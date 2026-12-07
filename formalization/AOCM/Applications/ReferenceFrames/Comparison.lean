/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.FullDomain
public import AOCM.Models.CartesianConnection

/-!
# Examples separating histories, laws, frames and connections
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.ReferenceExamples

def freeLaw : SecondOrderField (Cartesian.domain 1) :=
  Cartesian.law 1 (fun _ => 0) contDiff_const

def positionLaw : SecondOrderField (Cartesian.domain 1) :=
  Cartesian.law 1 (fun z => z.2.1) contDiff_snd.fst

/-- One history does not determine the law: the zero history satisfies two distinct global laws. -/
theorem one_history : freeLaw ≠ positionLaw ∧
    ∀ I : TimeInterval,
      (Examples.stationaryHistory (Cartesian.configuration 1) I (0 : Cartesian.Space 1)).IsMotion freeLaw ∧
      (Examples.stationaryHistory (Cartesian.configuration 1) I (0 : Cartesian.Space 1)).IsMotion positionLaw := by
  constructor
  · intro h
    let e : Cartesian.Space 1 := EuclideanSpace.single 0 1
    let z : (Cartesian.domain 1).Point :=
      ⟨(Cartesian.configuration 1).state 0 e 0, Set.mem_univ _⟩
    have h₀ := (Cartesian.chart 1).lawFromAcceleration_coordinates
      (Cartesian.chart_covers 1) (fun _ => 0) contDiff_const z
    have h₁ := (Cartesian.chart 1).lawFromAcceleration_coordinates
      (Cartesian.chart_covers 1) (fun w => w.2.1) contDiff_snd.fst z
    change (Cartesian.chart 1).acceleration freeLaw ((Cartesian.chart 1).coordinateState z (Cartesian.chart_covers 1 z)) = 0 at h₀
    change (Cartesian.chart 1).acceleration positionLaw ((Cartesian.chart 1).coordinateState z (Cartesian.chart_covers 1 z)) = _ at h₁
    rw [← h, h₀, Cartesian.stateChart_apply] at h₁
    have hc := congrArg (fun v : Cartesian.Space 1 => v 0) h₁
    norm_num [z, e, EvolutionDomain.configuration, ConfigurationManifold.state,
      PiLp.single_apply] at hc
  · intro I
    let γ := (Examples.stationaryHistory (Cartesian.configuration 1) I (0 : Cartesian.Space 1)).history
    have ha (t : I.Point) : IntervalCoordinates.acceleration γ t = 0 := by
      rw [← Cartesian.flatConnection_acceleration]
      exact (Cartesian.flatConnection 1).acceleration_eq_zero_of_constant γ (0 : Cartesian.Space 1) (fun _ => rfl) t
    constructor
    · exact (Cartesian.isMotion_iff 1 γ (fun _ => 0) contDiff_const).mpr ha
    · apply (Cartesian.isMotion_iff 1 γ (fun z => z.2.1) contDiff_snd.fst).mpr
      intro t
      exact ha t

/-- Fictitious force in a uniformly accelerating frame, with the physical time parameter unchanged. -/
theorem accelerating_frame (m : ℝ) (hm : 0 < m) (a : Cartesian.Space 3) (ha : a ≠ 0)
    {I : TimeInterval} (γ : ConfigurationHistory (Cartesian.configuration 3) I)
    (hγ : (Cartesian.flatConnection 3).IsFreeHistory γ) :
    ∃ η : ConfigurationHistory (Cartesian.configuration 3) I,
      (∀ t, η t = (show Cartesian.Space 3 from γ t) - (t.val^2 / 2) • a) ∧
      (∀ t, IntervalCoordinates.acceleration η t = -a) ∧
      (∀ t (w : Cartesian.Space 3),
        m * inner ℝ (IntervalCoordinates.acceleration η t) w = -m * inner ℝ a w) ∧
      ¬ (Cartesian.flatConnection 3).IsFreeHistory η := by
  let ξ : IntervalCoordinates.History I (Cartesian.Space 3) := γ
  let δ := IntervalCoordinates.quadraticHistory I ((1 / 2 : ℝ) • a)
  let η : IntervalCoordinates.History I (Cartesian.Space 3) :=
    ⟨fun t => ξ t - δ t, ξ.contMDiff.sub δ.contMDiff⟩
  have he (t : I.Point) : η t = (show Cartesian.Space 3 from γ t) - (t.val^2 / 2) • a := by
    change (show Cartesian.Space 3 from γ t) - t.val ^ 2 • ((1 / 2 : ℝ) • a) = _
    rw [smul_smul]
    congr 2
    ring
  have hacc (t : I.Point) : IntervalCoordinates.acceleration η t = -a := by
    rw [IntervalCoordinates.acceleration_sub ξ δ t, IntervalCoordinates.quadraticHistory_acceleration]
    have hz : IntervalCoordinates.acceleration γ t = 0 := by
      rw [← Cartesian.flatConnection_acceleration]
      exact hγ t
    rw [hz, smul_smul]
    norm_num
  have hforce (t : I.Point) (w : Cartesian.Space 3) :
      m * inner ℝ (IntervalCoordinates.acceleration η t) w = -m * inner ℝ a w := by
    rw [hacc, inner_neg_left]
    ring
  refine ⟨η, he, hacc, hforce, ?_⟩
  intro hfree
  let t : I.Point := Classical.choice inferInstance
  have hz := hfree t
  rw [Cartesian.flatConnection_acceleration] at hz
  have hb := hforce t a
  rw [hz, inner_zero_left, mul_zero] at hb
  have hp : 0 < m * inner ℝ a a := mul_pos hm (real_inner_self_pos.mpr ha)
  nlinarith

/-- Rest histories do not identify the connection: distinct connections admit the same constant histories. -/
theorem rest_histories : ∃ conn : ReferenceConnection (Cartesian.configuration 1),
    (∀ (Y : VectorField (Cartesian.configuration 1)) (q v : Cartesian.Space 1),
      conn.cov Y q v = fderiv ℝ (fun x : Cartesian.Space 1 => (show Cartesian.Space 1 from Y x)) q v +
        (v 0 * (show Cartesian.Space 1 from Y q) 0) • EuclideanSpace.single 0 1) ∧
    (∀ (I : TimeInterval) (γ : ConfigurationHistory (Cartesian.configuration 1) I),
      conn.IsFreeHistory γ ↔ ∀ t,
        (show Cartesian.Space 1 from IntervalCoordinates.acceleration γ t) 0 + ((show Cartesian.Space 1 from IntervalCoordinates.velocity γ t) 0)^2 = 0) ∧
    (∀ (I : TimeInterval) (q : Cartesian.Space 1),
      conn.IsFreeHistory (Examples.stationaryHistory (Cartesian.configuration 1) I q).history ∧
      (Cartesian.flatConnection 1).IsFreeHistory
        (Examples.stationaryHistory (Cartesian.configuration 1) I q).history) ∧
    ¬ (Cartesian.flatConnection 1).AgreeOn conn Set.univ := by
  let e : Cartesian.Space 1 := EuclideanSpace.single 0 1
  let p : Cartesian.Space 1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  let B : Cartesian.Space 1 →L[ℝ] Cartesian.Space 1 →L[ℝ] Cartesian.Space 1 :=
    p.smulRight (p.smulRight e)
  have heval (u v : Cartesian.Space 1) : B u v = (v 0 * u 0) • e := by
    change u 0 • (v 0 • e) = _
    rw [smul_smul, mul_comm]
  have hsymm (u v : Cartesian.Space 1) : B u v = B v u := by
    rw [heval, heval, mul_comm]
  obtain ⟨conn, hcov, hacc⟩ := Cartesian.exists_constant_coefficient_connection 1 B hsymm
  have hformula (Y : VectorField (Cartesian.configuration 1)) (q v : Cartesian.Space 1) :
      conn.cov Y q v = fderiv ℝ (fun x : Cartesian.Space 1 => (show Cartesian.Space 1 from Y x)) q v +
        (v 0 * (show Cartesian.Space 1 from Y q) 0) • e := by
    rw [hcov]
    exact congrArg (fun w : Cartesian.Space 1 => fderiv ℝ
      (fun x : Cartesian.Space 1 => (show Cartesian.Space 1 from Y x)) q v + w) (heval (Y q) v)
  refine ⟨conn, hformula, ?_, ?_, ?_⟩
  · intro I γ
    simp only [ReferenceConnection.IsFreeHistory, hacc, heval]
    apply forall_congr'
    intro t
    constructor
    · intro h
      have h₀ := congrArg (fun v : Cartesian.Space 1 => v 0) h
      simpa [e, PiLp.single_apply, pow_two] using h₀
    · intro h
      change (show Cartesian.Space 1 from IntervalCoordinates.acceleration γ t) +
        ((show Cartesian.Space 1 from IntervalCoordinates.velocity γ t) 0 *
          (show Cartesian.Space 1 from IntervalCoordinates.velocity γ t) 0) • e = (0 : Cartesian.Space 1)
      ext j
      fin_cases j
      simpa [e, PiLp.single_apply, pow_two] using h
  · intro I q
    constructor
    · intro t
      exact conn.acceleration_eq_zero_of_constant _ q (fun _ => rfl) t
    · intro t
      exact (Cartesian.flatConnection 1).acceleration_eq_zero_of_constant _ q (fun _ => rfl) t
  · intro hagree
    have hY : ContMDiff (Cartesian.configuration 1).model
        (Cartesian.configuration 1).model.tangent 1
        (fun q => (⟨q, e⟩ : (Cartesian.configuration 1).KinematicState)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hd := (Cartesian.flatConnection 1).difference_apply conn
      (fun _ => e) (fun _ => e) (0 : Cartesian.Space 1)
      ((hY (0 : Cartesian.Space 1)).mdifferentiableAt (by norm_num))
    rw [hagree (0 : Cartesian.Space 1) (Set.mem_univ _)] at hd
    simp only [ReferenceConnection.apply, hformula, Cartesian.flatConnection_cov] at hd
    have hh := congrArg (fun v : Cartesian.Space 1 => v 0) hd
    norm_num [e, PiLp.single_apply] at hh
end AOCM.ReferenceExamples
