/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Models.CartesianReference

/-!
# Constant-coefficient Cartesian connections

A constant symmetric bilinear coefficient defines an actual smooth torsion-free
connection. The acceleration along every C² history is its ordinary second
derivative plus the coefficient evaluated twice on the velocity.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Cartesian

/-- A constant symmetric bilinear coefficient supplies an actual smooth torsion-free connection. -/
theorem exists_constant_coefficient_connection (n : ℕ)
    (B : Space n →L[ℝ] Space n →L[ℝ] Space n)
    (hB : ∀ u v, B u v = B v u) :
    ∃ conn : ReferenceConnection (configuration n),
      (∀ (Y : VectorField (configuration n)) (q : Space n),
        conn.cov Y q = fderiv ℝ (fun x : Space n => (show Space n from Y x)) q + B (Y q)) ∧
      ∀ (I : TimeInterval) (γ : ConfigurationHistory (configuration n) I) (t : I.Point),
        conn.acceleration γ t = (show Space n from IntervalCoordinates.acceleration γ t) +
          B (IntervalCoordinates.velocity γ t) (IntervalCoordinates.velocity γ t) := by
  let cov := (coordinateCovariantDerivative n).addOneForm (fun _ => B)
  have hregular : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
    constructor
    constructor
    intro Y hY
    have h : ContDiff ℝ (∞ + 1) Y :=
      contMDiff_vectorSpace_iff_contDiff.mp (contMDiffOn_univ.mp hY)
    apply ContMDiff.contMDiffOn
    intro q
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simp only [inCoordinates_tangent_bundle_core_model_space]
    convert! ((h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞ + 1)).add
      (B.contDiff.comp (h.of_le (by simp)))).contMDiff.contMDiffAt using 1
  have htorsion : cov.torsion = 0 := by
    apply cov.torsion_eq_zero_iff.mpr
    intro X Y q hX hY
    change (fderiv ℝ Y q (X q) + B (Y q) (X q)) -
      (fderiv ℝ X q (Y q) + B (X q) (Y q)) = _
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    change (fderiv ℝ Y q (X q) + B (Y q) (X q)) -
      (fderiv ℝ X q (Y q) + B (X q) (Y q)) = fderiv ℝ Y q (X q) - fderiv ℝ X q (Y q)
    rw [hB (Y q) (X q)]
    abel
  let conn : ReferenceConnection (configuration n) := ⟨cov, hregular, htorsion⟩
  refine ⟨conn, fun _ _ => rfl, ?_⟩
  intro I γ t
  have hγ : ∀ t : I.Point, γ t ∈ (chart n).chart.source := fun _ => Set.mem_univ _
  have he : γ.inCoordinates (chart n).chart (chart n).smooth_two hγ = γ := by
    ext s
    rfl
  rw [(chart n).history_acceleration_expansion γ hγ conn t, he]
  simp only [coordinateVector_eq]
  change (∑ j : Fin n, (IntervalCoordinates.velocity γ t j •
      (fderiv ℝ (fun _ : Space n => EuclideanSpace.basisFun (Fin n) ℝ j) (γ t)
        (γ.velocity t) + B (EuclideanSpace.basisFun (Fin n) ℝ j) (γ.velocity t)) +
      IntervalCoordinates.acceleration γ t j • EuclideanSpace.basisFun (Fin n) ℝ j)) = _
  have hz (j : Fin n) :
      fderiv ℝ (fun _ : Space n => EuclideanSpace.basisFun (Fin n) ℝ j) (γ t) = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (E := Space n) _
  simp only [hz, zero_apply, zero_add, Finset.sum_add_distrib]
  have hs (v : Space n) : ∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j = v := by
    exact (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hb (v : Space n) : ∑ j : Fin n, v j • B (EuclideanSpace.basisFun (Fin n) ℝ j) v = B v v := by
    simpa only [map_sum, map_smul, sum_apply, smul_apply] using
      congrArg (fun w => B w v) (hs v)
  change (∑ j : Fin n, IntervalCoordinates.velocity γ t j •
      B (EuclideanSpace.basisFun (Fin n) ℝ j) (IntervalCoordinates.velocity γ t)) + _ = _
  rw [hb, hs]
  exact add_comm _ _

end AOCM.Cartesian
