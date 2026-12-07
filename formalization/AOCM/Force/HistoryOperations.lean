/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Basic

/-!
# Operations on continuous force histories

Fiberwise subtraction preserves continuity in the actual cotangent bundle.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.ForceHistory
variable {Q : ConfigurationManifold} {I : TimeInterval} {γ : ConfigurationHistory Q I}

/-- Fiberwise subtraction preserves continuity of actual force histories. -/
def sub (F G : ForceHistory γ) : ForceHistory γ where
  toFun := fun t => F.toFun t - G.toFun t
  continuous := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let e := trivializationAt Q.CotangentModelSpace Q.Covector (γ t)
    have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    apply (e.tendsto_nhds_iff (e.mem_source.mpr ht)).mpr
    refine ⟨γ.contMDiff.continuous.continuousAt, ?_⟩
    have hf := ((e.tendsto_nhds_iff (e.mem_source.mpr ht)).mp F.continuous.continuousAt).2
    have hg := ((e.tendsto_nhds_iff (e.mem_source.mpr ht)).mp G.continuous.continuousAt).2
    have hc : ContinuousAt (fun s => (e (⟨γ s, F.toFun s⟩ : Q.CotangentBundle)).2 -
        (e (⟨γ s, G.toFun s⟩ : Q.CotangentBundle)).2) t := hf.sub hg
    apply hc.congr_of_eventuallyEq
    filter_upwards [γ.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht)] with s hs
    exact (e.linear ℝ hs).map_sub (F.toFun s) (G.toFun s)

end AOCM.ForceHistory
