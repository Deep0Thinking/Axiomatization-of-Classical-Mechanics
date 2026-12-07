/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.MomentumShift
public import AOCM.Models.CartesianPhase

/-!
# Momentum shifts and the damping obstruction
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace DampingObstruction
abbrev Q := Cartesian.configuration 1
abbrev e : Cartesian.Space 1 := EuclideanSpace.single 0 1

def coordinateField (m k β : ℝ) (ζ : Q.PhaseSpace) : Q.PhaseModelSpace :=
  ((ζ.snd e / m) • e, (-k * (show Cartesian.Space 1 from ζ.proj) 0 - β * ζ.snd e) • innerSL ℝ e)

/-- A Hamiltonian for the proposed field would have these two specified phase partial derivatives. -/
theorem required_partials (m k β : ℝ) {Ω : PhaseDomain Q} (H : Hamiltonian Ω)
    (hH : ∀ z : Ω.Point,
      mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) (Cartesian.chart 1).cotangentChart z.val.2
        (H.field z) = coordinateField m k β z.val.2) (z : Ω.Point) :
    fderiv ℝ (H.inChart (Cartesian.chart 1)) (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
      (0, (e, 0)) = k * (show Cartesian.Space 1 from z.val.2.proj) 0 + β * z.val.2.snd e ∧
    fderiv ℝ (H.inChart (Cartesian.chart 1)) (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
      (0, (0, innerSL ℝ e)) = z.val.2.snd e / m := by
  have hc := (H.field_iff_coordinates z (Cartesian.chart 1) (Set.mem_univ _) (H.field z)).mp rfl
  rw [hH z] at hc
  have hq := hc.2 e
  have hp := hc.1 (innerSL ℝ e)
  change ((-k * (show Cartesian.Space 1 from z.val.2.proj) 0 - β * z.val.2.snd e) • innerSL ℝ e) e = _ at hq
  change innerSL ℝ e ((z.val.2.snd e / m) • e) = _ at hp
  simp only [smul_apply, map_smul, smul_eq_mul, innerSL_apply_apply,
    e, EuclideanSpace.inner_single_left, map_one, PiLp.single_apply, ite_true, mul_one] at hq hp
  constructor
  · linarith [hq]
  · exact hp.symm

/-- Linear damping in the fixed canonical phase variables admits no Hamiltonian
on any nonempty open time–phase domain. -/
theorem no_hamiltonian (m k β : ℝ) (hm : 0 < m) (hk : 0 < k) (hβ : 0 < β)
    (Ω : PhaseDomain Q) : ¬ ∃ H : Hamiltonian Ω, ∀ z : Ω.Point,
      mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) (Cartesian.chart 1).cotangentChart z.val.2
        (H.field z) = coordinateField m k β z.val.2 := by
  rintro ⟨H, hH⟩
  obtain ⟨z₀, hz₀⟩ := Ω.nonempty
  let z : Ω.Point := ⟨z₀, hz₀⟩
  let y₀ : ℝ × Q.PhaseModelSpace := (z.val.1, (Cartesian.chart 1).cotangentChart z.val.2)
  let G := H.inChart (Cartesian.chart 1)
  let Ψ : ℝ × Q.PhaseModelSpace → Q.ExtendedPhaseSpace :=
    fun y => (y.1, (Cartesian.chart 1).cotangentChart.symm y.2)
  let u : ℝ × Q.PhaseModelSpace := (0, (e, 0))
  let v : ℝ × Q.PhaseModelSpace := (0, (0, innerSL ℝ e))
  let phase := ContinuousLinearMap.snd ℝ ℝ Q.PhaseModelSpace
  let pos := ContinuousLinearMap.fst ℝ Q.ModelSpace Q.CotangentModelSpace
  let mom := ContinuousLinearMap.snd ℝ Q.ModelSpace Q.CotangentModelSpace
  let A : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ := (innerSL ℝ e).comp (pos.comp phase)
  let B : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp (mom.comp phase)
  have hA (y : ℝ × Q.PhaseModelSpace) : A y = (show Cartesian.Space 1 from y.2.1) 0 := by
    change innerSL ℝ e y.2.1 = _
    simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hB (y : ℝ × Q.PhaseModelSpace) : B y = y.2.2 e := rfl
  have hy₀ : y₀.2 ∈ (Cartesian.chart 1).cotangentChart.target := by
    rw [Cartesian.cotangentChart_target]
    exact Set.mem_univ _
  have hΨ : ContinuousAt Ψ y₀ := continuousAt_fst.prodMk
    (((Cartesian.chart 1).cotangentChart.continuousAt_symm hy₀).comp continuousAt_snd)
  have hbase : Ψ y₀ = z.val := by
    change (z.val.1, (Cartesian.chart 1).cotangentChart.symm ((Cartesian.chart 1).cotangentChart z.val.2)) = z.val
    rw [Cartesian.cotangentChart_apply, Cartesian.cotangentChart_symm_apply]
  have hΩ : Ψ y₀ ∈ Ω.openSet := by rw [hbase]; exact z.property
  have hn := hΨ.preimage_mem_nhds (Ω.openSet.isOpen.mem_nhds hΩ)
  have hloc : (fun y => fderiv ℝ G y u) =ᶠ[𝓝 y₀] ⇑(k • A + β • B) ∧
      (fun y => fderiv ℝ G y v) =ᶠ[𝓝 y₀] ⇑((m⁻¹ : ℝ) • B) := by
    have hpair : ∀ᶠ y in 𝓝 y₀,
        fderiv ℝ G y u = (k • A + β • B) y ∧
        fderiv ℝ G y v = ((m⁻¹ : ℝ) • B) y := by
      filter_upwards [hn] with y hy
      let x : Ω.Point := ⟨Ψ y, hy⟩
      have hp := required_partials m k β H hH x
      have hcoords : (x.val.1, (Cartesian.chart 1).cotangentChart x.val.2) = y := by
        change (y.1, (Cartesian.chart 1).cotangentChart ((Cartesian.chart 1).cotangentChart.symm y.2)) = y
        rw [Cartesian.cotangentChart_symm_apply, Cartesian.cotangentChart_apply]
        rfl
      have hq : (show Cartesian.Space 1 from x.val.2.proj) 0 = (show Cartesian.Space 1 from y.2.1) 0 := by
        change (show Cartesian.Space 1 from ((Cartesian.chart 1).cotangentChart.symm y.2).proj) 0 = _
        rw [Cartesian.cotangentChart_symm_apply]
      have hmom : x.val.2.snd e = y.2.2 e := by
        change ((Cartesian.chart 1).cotangentChart.symm y.2).snd e = _
        rw [Cartesian.cotangentChart_symm_apply]
        rfl
      rw [hcoords, hq, hmom] at hp
      constructor
      · simpa only [add_apply, smul_apply, smul_eq_mul, hA, hB] using hp.1
      · simpa only [smul_apply, smul_eq_mul, hB, div_eq_mul_inv, mul_comm] using hp.2
    exact ⟨hpair.mono fun _ h => h.1, hpair.mono fun _ h => h.2⟩
  have hG : ContDiffAt ℝ 2 G y₀ :=
    (H.inChart_contDiffAt z (Cartesian.chart 1) (Set.mem_univ _)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have heval (a b : ℝ × Q.PhaseModelSpace) :
      fderiv ℝ (fun y => fderiv ℝ G y a) y₀ b = fderiv ℝ (fderiv ℝ G) y₀ b a := by
    have hc := ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp y₀ hd).fderiv
    exact congrArg (fun D => D b) hc
  have hq := congrArg (fun D : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ => D v) (hloc.1.fderiv_eq (𝕜 := ℝ))
  have hp := congrArg (fun D : (ℝ × Q.PhaseModelSpace) →L[ℝ] ℝ => D u) (hloc.2.fderiv_eq (𝕜 := ℝ))
  rw [heval, (k • A + β • B).fderiv] at hq
  rw [heval, ((m⁻¹ : ℝ) • B).fderiv] at hp
  have hsym := (hG.isSymmSndFDerivAt (by simp)).eq v u
  have hbeta : β = 0 := by
    rw [hq, hp] at hsym
    have hAv : A v = 0 := by rw [hA]; rfl
    have hBv : B v = 1 := by
      change innerSL ℝ e e = 1
      simp [e, innerSL_apply_apply]
    have hBu : B u = 0 := rfl
    change k * A v + β * B v = m⁻¹ * B u at hsym
    rw [hAv, hBv, hBu] at hsym
    simpa only [mul_zero, mul_one, zero_add] using hsym
  have hpos := mul_pos (mul_pos hm hk) hβ
  rw [hbeta, mul_zero] at hpos
  exact (lt_irrefl 0) hpos

end DampingObstruction

end AOCM
