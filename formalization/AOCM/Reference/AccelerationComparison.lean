/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Acceleration

/-!
# Acceleration under agreement of reference connections

The comparison uses the actual difference tensor and the history's local-frame
expansion. It requires agreement only at the configuration under consideration,
and does not identify the connections on nondifferentiable sections.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- A vanishing connection difference at the current configuration gives the same history acceleration. -/
theorem ReferenceConnection.acceleration_eq_of_difference_eq_zero {Q : ConfigurationManifold}
    (conn conn' : ReferenceConnection Q) {I : TimeInterval}
    (γ : ConfigurationHistory Q I) (t : I.Point)
    (h : conn.difference conn' (γ t) = 0) :
    conn.acceleration γ t = conn'.acceleration γ t := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  rw [conn.acceleration_eq_frame e b γ t ht, conn'.acceleration_eq_frame e b γ t ht]
  apply Finset.sum_congr rfl
  intro j _
  have hY := (contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b j ht).mdifferentiableAt (by norm_num)
  have hd := conn.difference_apply conn'
    (FiberBundle.extend Q.ModelSpace (γ.velocity t)) (e.localFrame b j) (γ t) hY
  simp only [h, zero_apply, ReferenceConnection.apply, FiberBundle.extend_apply_self] at hd
  rw [sub_eq_zero.mp hd.symm]

end AOCM
