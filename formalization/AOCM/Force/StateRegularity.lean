/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.LocalAcceleration

/-!
# Regularity of tangent-vector families on admitted states

The base of each vector is the configuration recorded by the state. Fiberwise
operations are checked in the actual tangent bundle.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.EvolutionDomain

variable {Q : ConfigurationManifold} (D : EvolutionDomain Q)

theorem velocity_smooth : ContMDiff Q.evolutionModel Q.model.tangent ∞
    (fun z : D.Point => (⟨D.configuration z, D.velocity z⟩ : Q.KinematicState)) :=
  contMDiff_snd.comp contMDiff_subtype_val

theorem vector_contMDiffAt_add
    (W Z : (z : D.Point) → Q.Velocity (D.configuration z)) (z : D.Point)
    (hW : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W y⟩ : Q.KinematicState)) z)
    (hZ : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, Z y⟩ : Q.KinematicState)) z) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W y + Z y⟩ : Q.KinematicState)) z := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(D.configuration_smooth.of_le (by simp)) z, ?_⟩
  have hw := (Bundle.contMDiffAt_totalSpace.mp hW).2
  have hv := (Bundle.contMDiffAt_totalSpace.mp hZ).2
  apply (hw.add hv).congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hz)] with y hy
  exact (e.linear ℝ hy).map_add (W y) (Z y)

theorem vector_contMDiffAt_smul (f : D.Point → ℝ)
    (W : (z : D.Point) → Q.Velocity (D.configuration z)) (z : D.Point)
    (hf : ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1 f z)
    (hW : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W y⟩ : Q.KinematicState)) z) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, f y • W y⟩ : Q.KinematicState)) z := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(D.configuration_smooth.of_le (by simp)) z, ?_⟩
  have hw := (Bundle.contMDiffAt_totalSpace.mp hW).2
  apply (hf.smul hw).congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hz)] with y hy
  exact (e.linear ℝ hy).map_smul (f y) (W y)

theorem vector_contMDiffAt_sum {ι : Type*} (s : Finset ι)
    (W : ι → (z : D.Point) → Q.Velocity (D.configuration z)) (z : D.Point)
    (hW : ∀ i ∈ s, ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W i y⟩ : Q.KinematicState)) z) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, ∑ i ∈ s, W i y⟩ : Q.KinematicState)) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Function.comp_def, Bundle.zeroSection] using
      ((Bundle.contMDiff_zeroSection ℝ (IB := Q.model) (F := Q.ModelSpace)
        (n := 1) (TangentSpace Q.model)).comp
          (D.configuration_smooth.of_le (by simp)) z)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using D.vector_contMDiffAt_add (W i)
      (fun y => ∑ j ∈ s, W j y) z (hW i (Finset.mem_insert_self ..))
      (ih (fun j hj => hW j (Finset.mem_insert_of_mem hj)))

end AOCM.EvolutionDomain

namespace AOCM.ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q) {D : EvolutionDomain Q}

/-- The local acceleration family is C¹ in the actual admitted-state variables. -/
theorem localLawAcceleration_contMDiffAt (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, φ.localLawAcceleration conn Γ y⟩ : Q.KinematicState)) z := by
  have hbase := (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)) z
  have hE (j : Fin Q.dim) := (((φ.coordinateVector_smooth j (D.configuration z) hz).contMDiffAt
    (φ.chart.open_source.mem_nhds hz)).of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp z hbase
  have hV (j : Fin Q.dim) := (((((conn.cov_contMDiffOn (φ.coordinateVector j)
    φ.chart.source φ.chart.open_source (φ.coordinateVector_smooth j)) (D.configuration z) hz).contMDiffAt (φ.chart.open_source.mem_nhds hz)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp z hbase).clm_bundle_apply
          (D.velocity_smooth.of_le (by simp) z)
  have ha := ((φ.stateDerivative_contMDiffOn Γ.toFun Γ.regular) z
    ((φ.mem_stateChart_source D z).mpr hz)).contMDiffAt
      ((φ.stateChart D).open_source.mem_nhds ((φ.mem_stateChart_source D z).mpr hz))
  have hr (j : Fin Q.dim) : ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1
      (fun y => (φ.stateDerivative y (Γ.toFun y)).2.2 j) z :=
    ((PiLp.proj 2 (fun _ : Fin Q.dim => ℝ) j).contMDiff (n := 1) _).comp z
      ((contDiff_snd.snd).contDiffAt.contMDiffAt.comp z ha)
  apply D.vector_contMDiffAt_sum Finset.univ
  intro j _
  exact D.vector_contMDiffAt_add _ _ z
    (D.vector_contMDiffAt_smul _ _ z ((φ.velocityComponent_contMDiffAt j z hz).of_le (by simp)) (hV j))
    (D.vector_contMDiffAt_smul _ _ z (hr j) (hE j))

end AOCM.ConfigurationChart
