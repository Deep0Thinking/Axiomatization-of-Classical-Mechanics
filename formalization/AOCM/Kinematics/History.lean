/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.Configuration

/-!
# Configuration histories, velocities and admissibility
Configuration histories, their derivatives, and admitted time–state lifts.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM

set_option backward.isDefEq.respectTransparency false in
/-- The unit time section on an open interval is smooth. The proof uses the
inherited real chart; no independent choice of clock velocity is introduced. -/
theorem TimeInterval.unitSection_contMDiff (I : TimeInterval) (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent n
      (fun t : I.Point => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) I.Point)) := by
  intro t
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  convert! (contMDiffAt_const (c := (1 : ℝ))) using 1
  funext y
  rw [TangentBundle.trivializationAt_eq_localTriv, FiberBundleCore.localTriv_apply]
  change (tangentBundleCore 𝓘(ℝ, ℝ) I.Point).coordChange
    (achart ℝ y) (achart ℝ t) y (1 : ℝ) = 1
  have hchart : achart ℝ y = achart ℝ t := by
    apply Subtype.ext
    rfl
  rw [hchart]
  exact (tangentBundleCore 𝓘(ℝ, ℝ) I.Point).coordChange_self _ _
    (by change y ∈ (chartAt ℝ t).source; simp [TopologicalSpace.Opens.chartAt_eq]) _

/-- `def:configuration-history`: a C² map from a nonempty open time interval to Q. -/
abbrev ConfigurationHistory (Q : ConfigurationManifold) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) Q.model I.Point Q.Carrier 2

namespace ConfigurationHistory

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- `def:history-velocity`. The unit vector is in the tangent of the open time interval. -/
def velocity (γ : ConfigurationHistory Q I) (t : I.Point) : Q.Velocity (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) Q.model γ t (1 : ℝ)

/-- `def:state-history`. -/
def stateHistory (γ : ConfigurationHistory Q I) (t : I.Point) : Q.EvolutionSpace :=
  Q.state t.val (γ t) (γ.velocity t)

/-- The time–position–velocity history, with the clock explicit in the name.
The existing `stateHistory` spelling denotes the same map. -/
abbrev timeStateHistory (γ : ConfigurationHistory Q I) : I.Point → Q.EvolutionSpace :=
  γ.stateHistory

/-- The C² hypothesis gives a C¹ state history by differentiating once. -/
theorem stateHistory_contMDiff (γ : ConfigurationHistory Q I) :
    ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 γ.stateHistory := by
  have ht := γ.contMDiff.contMDiff_tangentMap (m := 1) (by norm_num)
  exact contMDiff_subtype_val.prodMk (ht.comp (I.unitSection_contMDiff 1))

@[simp] theorem stateHistory_time (γ : ConfigurationHistory Q I) (t : I.Point) :
    (γ.stateHistory t).1 = t.val := rfl

@[simp] theorem stateHistory_configuration (γ : ConfigurationHistory Q I) (t : I.Point) :
    (γ.stateHistory t).2.proj = γ t := rfl

@[simp] theorem stateHistory_velocity (γ : ConfigurationHistory Q I) (t : I.Point) :
    (γ.stateHistory t).2.snd = γ.velocity t := rfl

/-- `def:history`, before bundling the admissibility proof with the history. -/
def IsAdmissible (γ : ConfigurationHistory Q I) (D : EvolutionDomain Q) : Prop :=
  ∀ t : I.Point, γ.stateHistory t ∈ D.openSet

theorem velocity_eq_zero_of_constant (γ : ConfigurationHistory Q I) (q : Q.Carrier)
    (hγ : ∀ t, γ t = q) (t : I.Point) : γ.velocity t = 0 := by
  have he : γ = ContMDiffMap.const q := ContMDiffMap.ext hγ
  subst γ
  simp only [velocity, ContMDiffMap.const, ContMDiffMap.coeFn_mk, mfderiv_const]
  rfl

end ConfigurationHistory

/-- `def:history`: a history and the proof that all its states are admitted. -/
structure AdmissibleHistory {Q : ConfigurationManifold} (D : EvolutionDomain Q)
    (I : TimeInterval) where
  history : ConfigurationHistory Q I
  admissible : history.IsAdmissible D

namespace AdmissibleHistory

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}

/-- The state history regarded as a map into D, not just into the ambient space. -/
def stateHistory (γ : AdmissibleHistory D I) (t : I.Point) : D.Point :=
  ⟨γ.history.stateHistory t, γ.admissible t⟩

/-- The admitted time–position–velocity history, including its physical clock.
The existing `stateHistory` spelling denotes the same map. -/
abbrev timeStateHistory (γ : AdmissibleHistory D I) : I.Point → D.Point :=
  γ.stateHistory

/-- Restricting the codomain to the open domain preserves C¹ regularity. -/
theorem stateHistory_contMDiff (γ : AdmissibleHistory D I) :
    ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 γ.stateHistory := by
  intro t
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    γ.stateHistory Set.univ t).mp (γ.history.stateHistory_contMDiff t)

@[simp] theorem stateHistory_time (γ : AdmissibleHistory D I) (t : I.Point) :
    D.time (γ.stateHistory t) = t.val := rfl

@[simp] theorem stateHistory_configuration (γ : AdmissibleHistory D I) (t : I.Point) :
    D.configuration (γ.stateHistory t) = γ.history t := rfl

@[simp] theorem stateHistory_velocity (γ : AdmissibleHistory D I) (t : I.Point) :
    D.velocity (γ.stateHistory t) = γ.history.velocity t := rfl

end AdmissibleHistory

set_option backward.isDefEq.respectTransparency false in
/-- A C² curve on an open real domain has a C¹ position–velocity lift there. -/
theorem ConfigurationManifold.curveState_contMDiffOn (Q : ConfigurationManifold)
    {f : ℝ → Q.Carrier} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) Q.model 2 f s) :
    ContMDiffOn 𝓘(ℝ, ℝ) Q.evolutionModel 1
      (fun t => Q.state t (f t) (mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ))) s := by
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent 1
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ)).tangent 1
        (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ, ℝ)) (n := 1)) using 1
      exact modelWithCornersSelf_prod
    exact hm.comp (contMDiff_id.prodMk_space contMDiff_const)
  have htm : ContMDiffOn (𝓘(ℝ, ℝ)).tangent Q.model.tangent 1
      (tangentMap 𝓘(ℝ, ℝ) Q.model f) (Bundle.TotalSpace.proj ⁻¹' s) := by
    apply (hf.contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hs.uniqueMDiffOn).congr
    intro p hp
    simp only [tangentMap, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hp)]
  exact contMDiffOn_id.prodMk (htm.comp hu.contMDiffOn (fun _ hx => hx))

end AOCM

namespace AOCM

/-- Admitted histories are equal when their configuration maps agree pointwise. -/
@[ext] theorem AdmissibleHistory.ext {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    {I : TimeInterval} {γ δ : AdmissibleHistory D I}
    (h : ∀ t, γ.history t = δ.history t) : γ = δ := by
  have hh : γ.history = δ.history := ContMDiffMap.ext h
  cases γ with | mk γ hγ =>
    cases δ with | mk δ hδ =>
      dsimp at hh
      subst δ
      rfl


end AOCM
