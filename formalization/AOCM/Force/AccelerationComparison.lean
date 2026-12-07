/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.ConnectorCoordinates

/-!
# Change of connection for a second-order law

`ReferenceConnection.lawAcceleration_difference` compares the actual
accelerations through the connection-difference tensor. It needs neither a
force reconstruction nor a force-identification hypothesis.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn conn' : ReferenceConnection Q)
  {D : EvolutionDomain Q}

/-- Compare the actual accelerations using the difference tensor conn′ − conn. -/
theorem lawAcceleration_difference (Γ : SecondOrderField D) (z : D.Point) :
    conn'.lawAcceleration Γ z = conn.lawAcceleration Γ z +
      conn.difference conn' (D.configuration z) (D.velocity z) (D.velocity z) := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hdiff (i : Fin Q.dim) :
      conn'.cov (e.localFrame b i) (D.configuration z) (D.velocity z) =
        conn.cov (e.localFrame b i) (D.configuration z) (D.velocity z) +
          conn.difference conn' (D.configuration z)
            (e.localFrame b i (D.configuration z)) (D.velocity z) := by
    have h := conn.difference_apply conn'
      (FiberBundle.extend Q.ModelSpace (D.velocity z)) (e.localFrame b i) (D.configuration z)
      ((contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b i hz).mdifferentiableAt
        (by norm_num))
    simp only [ReferenceConnection.apply, FiberBundle.extend_apply_self] at h
    linear_combination (norm := module) -h
  have hsum : conn.difference conn' (D.configuration z) (D.velocity z) (D.velocity z) =
      ∑ i, StateVector.coefficient D.velocity e b i z •
        conn.difference conn' (D.configuration z)
          (e.localFrame b i (D.configuration z)) (D.velocity z) := by
    calc
      _ = conn.difference conn' (D.configuration z)
          (∑ i, StateVector.coefficient D.velocity e b i z •
            e.localFrame b i (D.configuration z)) (D.velocity z) :=
        congrArg (fun v => conn.difference conn' (D.configuration z) v (D.velocity z))
          (StateVector.frame_sum D.velocity e b z hz)
      _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [conn'.lawAcceleration_eq_connector, conn.lawAcceleration_eq_connector, hsum]
  change conn'.localStateDerivative e b D.velocity z (Γ.toFun z) =
    conn.localStateDerivative e b D.velocity z (Γ.toFun z) + _
  simp only [localStateDerivative, Γ.configuration_component, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hdiff i]
  module

end ReferenceConnection

end AOCM
