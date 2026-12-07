/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Metric
public import AOCM.Reference.Changes

/-!
# Metric compatibility under constant scaling

A connection compatible with a mass metric remains compatible when the metric
is multiplied by a positive constant. The proof differentiates the actual
metric pairing, without changing or identifying the connection structures.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- Positive constant scaling preserves compatibility with the same connection. -/
theorem ReferenceConnection.IsMetricCompatible.scaled {Q : ConfigurationManifold}
    {conn : ReferenceConnection Q} {g : MassMetric Q}
    (hg : conn.IsMetricCompatible g) (c : ℝ) (hc : 0 < c) :
    conn.IsMetricCompatible (g.scaled c hc) := by
  intro Y Z q hY hZ v
  have hpair := ((g.regular.mdifferentiable (by simp) q).clm_bundle_apply hY).clm_bundle_apply hZ
  have hp : MDifferentiableAt Q.model 𝓘(ℝ, ℝ) (fun r => g.form r (Y r) (Z r)) q := by
    exact ((mdifferentiableAt_totalSpace Q.model _).mp hpair).2
  have hd := congrArg (fun A => A v) (hp.hasMFDerivAt.const_smul c).mfderiv
  change mfderiv Q.model 𝓘(ℝ, ℝ) (fun r => c * g.form r (Y r) (Z r)) q v =
    c * (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (fun r => g.form r (Y r) (Z r)) q v) at hd
  change (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (fun r => c * g.form r (Y r) (Z r)) q v) =
    c * g.form q (conn.cov Y q v) (Z q) + c * g.form q (Y q) (conn.cov Z q v)
  rw [hd, hg Y Z q hY hZ v]
  exact mul_add _ _ _

end AOCM
