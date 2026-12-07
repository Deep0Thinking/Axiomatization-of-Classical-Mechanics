/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Acceleration
public import AOCM.Kinematics.FullDomain

/-!
# A changing field along a stationary configuration history

The family W(t) = t v has covariant derivative v, even though the history's
velocity is zero. This checks a case not covered by ambient-field restriction.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Examples

variable (Q : ConfigurationManifold) (I : TimeInterval) (q : Q.Carrier)

/-- An explicit C¹ field along the constant history, with a time-varying value. -/
def scaledStationaryField (v : Q.Velocity q) : C1HistoryField (stationaryHistory Q I q).history where
  toFun := fun t => t.val • v
  regular := by
    intro t
    let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    apply (e.contMDiffAt_iff (e.mem_source.mpr hq)).mpr
    refine ⟨contMDiffAt_const, ?_⟩
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) 1
        (fun s : I.Point => s.val • (e (⟨q, v⟩ : Q.KinematicState)).2) t :=
      contMDiff_subtype_val.contMDiffAt.smul contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun s => (e.linear ℝ hq).map_smul s.val v)

/-- The derivative detects changing tangent vectors even at a fixed configuration. -/
theorem scaledStationaryField_along (conn : ReferenceConnection Q) (v : Q.Velocity q)
    (t : I.Point) : conn.along (scaledStationaryField Q I q v) t = v := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc (i : Fin Q.dim) :
      HistoryField.coefficient (scaledStationaryField Q I q v).toFun e b i =
        (Subtype.val : I.Point → ℝ) * (fun _ => e.localFrameCoeff Q.model b i q v) := by
    funext s
    change e.localFrameCoeff Q.model b i q (s.val • v) = _
    exact map_smul _ _ _
  have hd (i : Fin Q.dim) : TimeInterval.scalarDeriv
      (HistoryField.coefficient (scaledStationaryField Q I q v).toFun e b i) t =
        e.localFrameCoeff Q.model b i q v := by
    rw [hc i, TimeInterval.scalarDeriv_mul (I.hasMFDerivAt_val t).mdifferentiableAt
      mdifferentiableAt_const]
    unfold TimeInterval.scalarDeriv
    rw [(I.hasMFDerivAt_val t).mfderiv, mfderiv_const]
    change t.val * 0 + 1 * e.localFrameCoeff Q.model b i q v = _
    ring
  rw [conn.along_eq_local e b _ t hq]
  unfold ReferenceConnection.localAlong
  simp only [stationaryHistory_velocity, map_zero, smul_zero, zero_add, hd]
  change (∑ i : Fin Q.dim, e.localFrameCoeff Q.model b i q v • e.localFrame b i q) = v
  simpa only [FiberBundle.extend_apply_self] using
    (e.eq_sum_localFrameCoeff_smul (I := Q.model) (b := b)
      (s := FiberBundle.extend Q.ModelSpace v) hq).symm

end AOCM.Examples
