/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Field

/-!
# Time-dependent Hamiltonians and their motions

`PhaseDomain`, `Hamiltonian` and `Hamiltonian.IsMotion` record the admitted
time-dependent phase states and tangent equation. The coordinate criteria
identify this equation with Hamilton's equations on every covering chart.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- The nonempty open time-dependent phase domain in -/
structure PhaseDomain (Q : ConfigurationManifold) where
  openSet : TopologicalSpace.Opens Q.ExtendedPhaseSpace
  nonempty : (openSet : Set Q.ExtendedPhaseSpace).Nonempty

namespace PhaseDomain
variable {Q : ConfigurationManifold}
abbrev Point (Ω : PhaseDomain Q) := Ω.openSet
instance (Ω : PhaseDomain Q) : Nonempty Ω.Point := Ω.nonempty.to_subtype

def full (Q : ConfigurationManifold) : PhaseDomain Q :=
  ⟨⊤, by
    obtain ⟨q⟩ := Q.nonempty
    exact ⟨(0, ⟨q, 0⟩), Set.mem_univ _⟩⟩
end PhaseDomain

abbrev Hamiltonian {Q : ConfigurationManifold} (Ω : PhaseDomain Q) :=
  ContMDiffMap Q.extendedPhaseModel 𝓘(ℝ, ℝ) Ω.Point ℝ ∞

namespace Hamiltonian
variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)

def extend (z : Q.ExtendedPhaseSpace) : ℝ := by
  classical
  exact if hz : z ∈ Ω.openSet then H ⟨z, hz⟩ else 0

def phaseDifferential (z : Ω.Point) : Canonical.Covector Q z.val.2 :=
  mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) (fun ζ => H.extend (z.val.1, ζ)) z.val.2

def field (z : Ω.Point) : Canonical.Tangent Q z.val.2 :=
  Canonical.sharp Q z.val.2 (H.phaseDifferential z)

abbrev History (Q : ConfigurationManifold) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) Q.cotangentModel I.Point Q.PhaseSpace 1

/-- A C¹ phase history satisfying the solved Hamiltonian field equation. The native symplectic law is related by `isMotion_iff_symplecticEquation`. -/
def IsMotion {I : TimeInterval} (σ : History Q I) : Prop :=
  ∀ t : I.Point, ∃ ht : (t.val, σ t) ∈ Ω.openSet,
    mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ) = H.field ⟨(t.val, σ t), ht⟩

/-- The coordinate Hamiltonian, totalized away from its chart/domain only for differentiation. -/
def inChart (φ : ConfigurationChart Q) (z : ℝ × Q.PhaseModelSpace) : ℝ :=
  H.extend (z.1, φ.cotangentChart.symm z.2)

@[simp] theorem extend_at (z : Ω.Point) : H.extend z.val = H z := by
  simp [extend, z.property]

/-- The total representative is smooth locally at every admitted phase state. -/
theorem extend_contMDiffAt (z : Ω.Point) :
    ContMDiffAt Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞ H.extend z.val := by
  have h : ContMDiffAt Q.extendedPhaseModel 𝓘(ℝ, ℝ) ∞
      (fun w : Ω.Point => H.extend w.val) z := by
    simpa only [H.extend_at] using H.contMDiff z
  exact contMDiffAt_subtype_iff.mp h

/-- A Hamiltonian chart expression is smooth near every admitted point in the chart. -/
theorem inChart_contDiffAt (z : Ω.Point) (φ : ConfigurationChart Q)
    (hz : z.val.2.proj ∈ φ.chart.source) :
    ContDiffAt ℝ ∞ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) := by
  have hs : z.val.2 ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hz
  have hchart := (φ.cotangentChart_symm_contMDiffAt (φ.cotangentChart.map_source hs)).comp
    (z.val.1, φ.cotangentChart z.val.2)
      (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Q.PhaseModelSpace)))
  have hpair := (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Q.PhaseModelSpace))).prodMk hchart
  have hH := (H.extend_contMDiffAt z).comp_of_eq hpair (by
    exact Prod.ext rfl (φ.cotangentChart.left_inv hs))
  have h : ContMDiffAt 𝓘(ℝ, ℝ × Q.PhaseModelSpace) 𝓘(ℝ, ℝ) ∞
      (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) := by
    convert! hH using 1
    · exact modelWithCornersSelf_prod
    · exact (chartedSpaceSelf_prod (H := ℝ) (H' := Q.PhaseModelSpace)).symm
  exact h.contDiffAt

/-- Differentiating in chart phase variables gives the actual phase differential on inverse-chart vectors. -/
theorem phaseDifferential_chart (z : Ω.Point) (φ : ConfigurationChart Q)
    (hz : z.val.2.proj ∈ φ.chart.source) (w : Q.PhaseModelSpace) :
    fderiv ℝ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) (0, w) =
      H.phaseDifferential z (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
        φ.cotangentChart.symm (φ.cotangentChart z.val.2) w) := by
  have hs : z.val.2 ∈ φ.cotangentChart.source := by
    rw [φ.cotangentChart_spec.2.1]
    exact hz
  let y := φ.cotangentChart z.val.2
  have hfix : HasFDerivAt (fun x : Q.PhaseModelSpace => (z.val.1, x))
      ((0 : Q.PhaseModelSpace →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Q.PhaseModelSpace)) y :=
    (hasFDerivAt_const z.val.1 y).prodMk (hasFDerivAt_id y)
  have hchain := ((H.inChart_contDiffAt z φ hz).differentiableAt (by simp)).hasFDerivAt.comp y hfix
  have hslice : MDifferentiableAt Q.cotangentModel 𝓘(ℝ, ℝ)
      (fun ζ => H.extend (z.val.1, ζ)) (φ.cotangentChart.symm y) := by
    rw [φ.cotangentChart.left_inv hs]
    exact ((H.extend_contMDiffAt z).comp z.val.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp_apply y hslice
    (φ.cotangentChart_mdifferentiable.mdifferentiableAt_symm (φ.cotangentChart.map_source hs)) w
  simp only [mfderiv_eq_fderiv] at hd
  have hy : φ.cotangentChart.symm y = z.val.2 := φ.cotangentChart.left_inv hs
  rw [hy] at hd
  calc
    fderiv ℝ (H.inChart φ) (z.val.1, y) (0, w) =
        fderiv ℝ (fun x => H.inChart φ (z.val.1, x)) y w := by
      have h := congrArg (fun A => A w) hchain.fderiv
      exact h.symm
    _ = H.phaseDifferential z (mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel
        φ.cotangentChart.symm y w) := hd

/-- At a phase state, the geometric vector equation is equivalent to the two Hamilton equations. -/
theorem field_iff_coordinates (z : Ω.Point) (φ : ConfigurationChart Q)
    (hz : z.val.2.proj ∈ φ.chart.source) (X : Canonical.Tangent Q z.val.2) :
    X = H.field z ↔
      (∀ p : Q.CotangentModelSpace,
        p (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart z.val.2 X).1 =
          fderiv ℝ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) (0, (0, p))) ∧
      (∀ u : Q.ModelSpace,
        (mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart z.val.2 X).2 u =
          -fderiv ℝ (H.inChart φ) (z.val.1, φ.cotangentChart z.val.2) (0, (u, 0))) := by
  simp only [H.phaseDifferential_chart z φ hz]
  convert! Canonical.eq_sharp_iff_coordinates Q φ z.val.2 hz (H.phaseDifferential z) X using 1

/-- The phase differential is the full differential on tangent vectors with zero time component. -/
theorem phaseDifferential_apply (z : Ω.Point) (w : Canonical.Tangent Q z.val.2) :
    H.phaseDifferential z w =
      mfderiv Q.extendedPhaseModel 𝓘(ℝ, ℝ) H.extend z.val (0, w) := by
  have hp : HasMFDerivAt Q.cotangentModel Q.extendedPhaseModel
      (fun ζ : Q.PhaseSpace => (z.val.1, ζ)) z.val.2
      ((0 : Canonical.Tangent Q z.val.2 →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (Canonical.Tangent Q z.val.2))) :=
    (hasMFDerivAt_const z.val.1 z.val.2).prodMk (hasMFDerivAt_id z.val.2)
  have hc := mfderiv_comp_apply z.val.2
    ((H.extend_contMDiffAt z).mdifferentiableAt (by simp)) hp.mdifferentiableAt w
  rw [hp.mfderiv] at hc
  exact hc

/-- Hamilton’s equations in covector coordinates, equivalent to their component equations. -/
theorem motion_iff_coordinates {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet) : H.IsMotion σ ↔
    ∀ (φ : ConfigurationChart Q) (t : I.Point), (σ t).proj ∈ φ.chart.source →
      let y := φ.cotangentChart (σ t)
      let dy := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ)
      (∀ p : Q.CotangentModelSpace, p dy.1 = fderiv ℝ (H.inChart φ) (t.val, y) (0, (0, p))) ∧
      (∀ u : Q.ModelSpace, dy.2 u = -fderiv ℝ (H.inChart φ) (t.val, y) (0, (u, 0))) := by
  have hd (φ : ConfigurationChart Q) (t : I.Point)
      (ht : (σ t).proj ∈ φ.chart.source) :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ) =
        mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart (σ t)
          (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) := by
    have hs : σ t ∈ φ.cotangentChart.source := by
      rw [φ.cotangentChart_spec.2.1]
      exact ht
    exact mfderiv_comp_apply t (φ.cotangentChart_mdifferentiable.mdifferentiableAt hs)
      (σ.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
  constructor
  · intro h φ t ht
    obtain ⟨hz, hv⟩ := h t
    have hc := (H.field_iff_coordinates ⟨(t.val, σ t), hz⟩ φ ht
      (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ))).mp hv
    simpa only [hd φ t ht] using hc
  · intro h t
    refine ⟨hσ t, ?_⟩
    let φ := ConfigurationChart.centeredAt (σ t).proj
    have ht : (σ t).proj ∈ φ.chart.source := mem_chart_source _ _
    apply (H.field_iff_coordinates ⟨(t.val, σ t), hσ t⟩ φ ht _).mpr
    simpa only [hd φ t ht] using h φ t ht
/-- A configuration chart covering a phase history suffices to test both Hamilton equations. -/
theorem motion_iff_coordinates_chart {I : TimeInterval} (σ : History Q I)
    (hσ : ∀ t : I.Point, (t.val, σ t) ∈ Ω.openSet)
    (φ : ConfigurationChart Q) (hφ : ∀ t : I.Point, (σ t).proj ∈ φ.chart.source) :
    H.IsMotion σ ↔ ∀ t : I.Point,
      let y := φ.cotangentChart (σ t)
      let dy := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ)
      (∀ p : Q.CotangentModelSpace, p dy.1 = fderiv ℝ (H.inChart φ) (t.val, y) (0, (0, p))) ∧
      (∀ u : Q.ModelSpace, dy.2 u = -fderiv ℝ (H.inChart φ) (t.val, y) (0, (u, 0))) := by
  constructor
  · intro h t
    exact (H.motion_iff_coordinates σ hσ).mp h φ t (hφ t)
  · intro h t
    refine ⟨hσ t, ?_⟩
    apply (H.field_iff_coordinates ⟨(t.val, σ t), hσ t⟩ φ (hφ t) _).mpr
    have hs : σ t ∈ φ.cotangentChart.source := by
      rw [φ.cotangentChart_spec.2.1]
      exact hφ t
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.PhaseModelSpace)
        (fun s => φ.cotangentChart (σ s)) t (1 : ℝ) =
        mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart (σ t)
          (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) :=
      mfderiv_comp_apply t (φ.cotangentChart_mdifferentiable.mdifferentiableAt hs)
        (σ.contMDiff.mdifferentiable (by simp) t) (1 : ℝ)
    simpa only [hd] using h t

end Hamiltonian

end AOCM
