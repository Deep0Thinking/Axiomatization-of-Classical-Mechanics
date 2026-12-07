/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Dynamics.LocalMotion
public import AOCM.Lagrangian.CoordinateCovariance

/-!
# The unique smooth dynamics of a regular Lagrangian

Compatible local Euler–Lagrange fields give one global smooth second-order
law. Its motions are exactly the original stationary histories. Local motion
existence and equality of motion families prove uniqueness of the field.
The original choice-defined dynamics and its coordinate equation are retained.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- A candidate intrinsic field selected using a centered configuration chart at each state. -/
def regularField (z : D.Point) : TangentSpace Q.evolutionModel z :=
  L.regularFieldInChart (ConfigurationChart.centeredAt (D.configuration z)) z

/-- The candidate field equals every valid local representative, so its chart selection has no effect. -/
theorem regularField_eq_local (hL : L.IsRegular) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    L.regularField z = L.regularFieldInChart φ z :=
  L.regularFieldInChart_eq hL (ConfigurationChart.centeredAt (D.configuration z)) φ z
    (mem_chart_source _ _) hz

/-- Agreement with smooth local fields proves global smoothness of the actual bundled section. -/
theorem regularField_contMDiff (hL : L.IsRegular) :
    ContMDiff Q.evolutionModel Q.evolutionModel.tangent ∞
      (fun z => (⟨z,L.regularField z⟩ : TangentBundle Q.evolutionModel D.Point)) := by
  intro z
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
  apply (L.regularFieldInChart_contMDiffAt hL φ z hz).congr_of_eventuallyEq
  filter_upwards [(φ.stateChart D).open_source.mem_nhds
    ((φ.mem_stateChart_source D z).mpr hz)] with y hy
  exact congrArg (fun X => (⟨y,X⟩ : TangentBundle Q.evolutionModel D.Point))
    (L.regularField_eq_local hL φ y ((φ.mem_stateChart_source D y).mp hy))

/-- The smooth regular-Lagrangian field, bundled with the original second-order conditions. -/
def regularLaw (hL : L.IsRegular) : SecondOrderField D where
  toEvolutionField := {
    toFun := L.regularField
    time_component := fun z =>
      (L.regularFieldInChart_secondOrder (ConfigurationChart.centeredAt (D.configuration z)) z
        (mem_chart_source _ _)).1 }
  regular := (L.regularField_contMDiff hL).of_le (by simp)
  configuration_component := fun z =>
    (L.regularFieldInChart_secondOrder (ConfigurationChart.centeredAt (D.configuration z)) z
      (mem_chart_source _ _)).2

/-- The constructed law has exactly the original stationary configuration histories. -/
theorem regularLaw_motion_iff_stationary (hL : L.IsRegular)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    γ.IsMotion (L.regularLaw hL) ↔ L.IsStationary γ := by
  rw [L.stationary_iff_regularFieldInChart hL γ]
  constructor
  · intro h φ t hφ
    exact (h t).trans (L.regularField_eq_local hL φ (γ.stateHistory t) hφ)
  · intro h t
    exact h (ConfigurationChart.centeredAt (D.configuration (γ.stateHistory t))) t
      (mem_chart_source _ _)

/-- A unique smooth second-order law has exactly the original stationary histories.
This motion characterization complements the pointwise coordinate construction. -/
theorem existsUnique_dynamics (hL : L.IsRegular) :
    ∃! Γ : SecondOrderField D,
      ContMDiff (M := D.Point) (M' := TangentBundle Q.evolutionModel D.Point)
        Q.evolutionModel Q.evolutionModel.tangent ∞
        (fun z : D.Point => (⟨z, Γ.toFun z⟩ : TangentBundle Q.evolutionModel D.Point)) ∧
      ∀ (I : TimeInterval) (γ : AdmissibleHistory D I),
        γ.IsMotion Γ ↔ L.IsStationary γ := by
  refine ⟨L.regularLaw hL,⟨L.regularField_contMDiff hL,fun _ γ => L.regularLaw_motion_iff_stationary hL γ⟩,?_⟩
  intro Γ hΓ
  apply (SecondOrderField.eq_iff_same_motions Γ (L.regularLaw hL)).mpr
  intro I γ
  exact (hΓ.2 I γ).trans (L.regularLaw_motion_iff_stationary hL γ).symm

def dynamics (hL : L.IsRegular) : SecondOrderField D := (L.existsUnique_dynamics hL).choose

theorem dynamics_stationary (hL : L.IsRegular) {I : TimeInterval} (γ : AdmissibleHistory D I) :
    γ.IsMotion (L.dynamics hL) ↔ L.IsStationary γ :=
  (L.existsUnique_dynamics hL).choose_spec.1.2 I γ

/-- The original choice-defined dynamics equals the constructed global regular-Lagrangian law. -/
theorem dynamics_eq_regularLaw (hL : L.IsRegular) : L.dynamics hL = L.regularLaw hL :=
  ((L.existsUnique_dynamics hL).choose_spec.2 (L.regularLaw hL)
    ⟨L.regularField_contMDiff hL,fun _ γ => L.regularLaw_motion_iff_stationary hL γ⟩).symm

/-- The original dynamics satisfies the differentiated momentum equation in every valid chart. -/
theorem dynamics_coordinate (hL : L.IsRegular) (φ : ConfigurationChart Q) (z : D.Point)
    (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    fderiv ℝ (L.partialV φ i) (φ.stateChart D z)
      (φ.stateDerivative z ((L.dynamics hL).toFun z)) =
        L.partialX φ i (φ.stateChart D z) := by
  rw [L.dynamics_eq_regularLaw hL]
  change fderiv ℝ (L.partialV φ i) (φ.stateChart D z)
    (φ.stateDerivative z (L.regularField z)) = _
  rw [L.regularField_eq_local hL φ z hz]
  exact L.regularFieldInChart_eulerLagrange hL φ z hz i


/-- The pointwise Euler–Lagrange equations determine the regular Lagrangian field uniquely. -/
theorem eq_dynamics_of_coordinate (hL : L.IsRegular) (Γ : SecondOrderField D)
    (hΓ : ∀ (φ : ConfigurationChart Q) (z : D.Point),
      D.configuration z ∈ φ.chart.source → ∀ i : Fin Q.dim,
        fderiv ℝ (L.partialV φ i) (φ.stateChart D z)
          (φ.stateDerivative z (Γ.toFun z)) = L.partialX φ i (φ.stateChart D z)) :
    Γ = L.dynamics hL := by
  apply SecondOrderField.ext
  funext z
  let φ := ConfigurationChart.centeredAt (D.configuration z)
  have hz : D.configuration z ∈ φ.chart.source := mem_chart_source _ _
  have h := (L.secondOrder_eulerLagrange_iff_eq_regularFieldInChart hL φ z hz
    (Γ.toFun z) (Γ.time_component z) (Γ.configuration_component z)).mp (hΓ φ z hz)
  rw [L.dynamics_eq_regularLaw hL]
  exact h.trans (L.regularField_eq_local hL φ z hz).symm

/-- A regular Lagrangian has a unique smooth second-order field satisfying its
pointwise Euler–Lagrange equations in every admitted configuration chart. -/
theorem existsUnique_coordinate_dynamics (hL : L.IsRegular) :
    ∃! Γ : SecondOrderField D,
      ContMDiff (M := D.Point) (M' := TangentBundle Q.evolutionModel D.Point)
        Q.evolutionModel Q.evolutionModel.tangent ∞
        (fun z : D.Point => (⟨z, Γ.toFun z⟩ : TangentBundle Q.evolutionModel D.Point)) ∧
      ∀ (φ : ConfigurationChart Q) (z : D.Point),
        D.configuration z ∈ φ.chart.source → ∀ i : Fin Q.dim,
          fderiv ℝ (L.partialV φ i) (φ.stateChart D z)
            (φ.stateDerivative z (Γ.toFun z)) = L.partialX φ i (φ.stateChart D z) := by
  refine ⟨L.dynamics hL, ⟨?_, L.dynamics_coordinate hL⟩, ?_⟩
  · rw [L.dynamics_eq_regularLaw hL]
    exact L.regularField_contMDiff hL
  · intro Γ hΓ
    exact L.eq_dynamics_of_coordinate hL Γ hΓ.2

end AOCM.Lagrangian
