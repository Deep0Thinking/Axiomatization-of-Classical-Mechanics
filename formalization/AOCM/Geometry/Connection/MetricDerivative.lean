/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.KoszulRegularity

/-!
# The covariant derivative of the supplied mass metric

A compatible Koszul connection constructs a continuous trilinear tensor on
actual tangent fibers. The universal product rule identifies it with the
covariant derivative for the supplied reference connection. The extension
formula removes the auxiliary compatible connection from its characterization.
No coordinate inner product is substituted for the supplied metric.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.ReferenceConnection
variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) (g : MassMetric Q)

/-- The covariant metric derivative as a continuous trilinear map, with derivative direction first. Its product-rule characterization is proved below. -/
def metricDerivative (q : Q.Carrier) :
    Q.Velocity q →L[ℝ] Q.Velocity q →L[ℝ] Q.Covector q := by
  let A := conn.difference g.koszulConnection q
  let T (v u w : Q.Velocity q) := g.form q (A u v) w + g.form q u (A w v)
  let L (v u : Q.Velocity q) : Q.Covector q :=
    ({ toFun := T v u
       map_add' := by
         intro w w'
         dsimp [T]
         simp only [map_add, add_apply]
         ring
       map_smul' := by
         intro c w
         dsimp [T]
         simp only [map_smul, smul_apply, smul_eq_mul]
         ring } : Q.Velocity q →ₗ[ℝ] ℝ).toContinuousLinearMap
  let B (v : Q.Velocity q) : Q.Velocity q →L[ℝ] Q.Covector q :=
    ({ toFun := L v
       map_add' := by
         intro u u'
         ext w
         change T v (u + u') w = T v u w + T v u' w
         dsimp [T]
         simp only [map_add, add_apply]
         ring
       map_smul' := by
         intro c u
         ext w
         change T v (c • u) w = c * T v u w
         dsimp [T]
         simp only [map_smul, smul_apply, smul_eq_mul]
         ring } : Q.Velocity q →ₗ[ℝ] Q.Covector q).toContinuousLinearMap
  let C : Q.Velocity q →ₗ[ℝ] (Q.Velocity q →L[ℝ] Q.Covector q) :=
    { toFun := B
      map_add' := by
        intro v v'
        ext u w
        change T (v + v') u w = T v u w + T v' u w
        dsimp [T]
        simp only [map_add, add_apply]
        ring
      map_smul' := by
        intro c v
        ext u w
        change T (c • v) u w = c * T v u w
        dsimp [T]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring }
  refine ⟨C, ?_⟩
  change Continuous (C : Q.Velocity q → (Q.Velocity q →L[ℝ] Q.Covector q))
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) (E := Q.Velocity q)
    (F' := Q.Velocity q →L[ℝ] Q.Covector q) C

/-- The metric derivative is the sum of the two metric pairings with the difference from a compatible connection. -/
theorem metricDerivative_apply (q : Q.Carrier) (v u w : Q.Velocity q) :
    conn.metricDerivative g q v u w =
      g.form q (conn.difference g.koszulConnection q u v) w +
        g.form q u (conn.difference g.koszulConnection q w v) := rfl

/-- For arbitrary differentiable vector fields, the tensor is exactly the covariant product-rule correction to the derivative of their metric pairing. -/
theorem metricDerivative_product_rule (Y Z : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun x => (⟨x, Y x⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun x => (⟨x, Z x⟩ : Q.KinematicState)) q)
    (v : Q.Velocity q) :
    (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (fun x => g.form x (Y x) (Z x)) q v) =
      g.form q (conn.cov Y q v) (Z q) + g.form q (Y q) (conn.cov Z q v) +
        conn.metricDerivative g q v (Y q) (Z q) := by
  have hc := g.koszulConnection_compatible Y Z q hY hZ v
  have hd := conn.difference_apply g.koszulConnection (FiberBundle.extend Q.ModelSpace v) Y q hY
  have he := conn.difference_apply g.koszulConnection (FiberBundle.extend Q.ModelSpace v) Z q hZ
  simp only [ReferenceConnection.apply, FiberBundle.extend_apply_self] at hd he
  rw [metricDerivative_apply, hd, he]
  simp only [map_sub, sub_apply]
  linarith

/-- The tensor evaluated on tangent vectors equals the ordinary derivative of their extended metric pairing minus both connection terms. -/
theorem metricDerivative_eq_extend (q : Q.Carrier) (v u w : Q.Velocity q) :
    conn.metricDerivative g q v u w =
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ)
        (fun x => g.form x (FiberBundle.extend Q.ModelSpace u x) (FiberBundle.extend Q.ModelSpace w x)) q v) -
      g.form q (conn.cov (FiberBundle.extend Q.ModelSpace u) q v) w -
      g.form q u (conn.cov (FiberBundle.extend Q.ModelSpace w) q v) := by
  have h := conn.metricDerivative_product_rule g (FiberBundle.extend Q.ModelSpace u)
    (FiberBundle.extend Q.ModelSpace w) q
    (FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u)
    (FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace w) v
  simp only [FiberBundle.extend_apply_self] at h
  linarith

/-- Vanishing of the actual metric derivative is equivalent to the original metric-compatibility predicate. -/
theorem metricDerivative_eq_zero_iff :
    (∀ q, conn.metricDerivative g q = 0) ↔ conn.IsMetricCompatible g := by
  constructor
  · intro h Y Z q hY hZ v
    have he := conn.metricDerivative_product_rule g Y Z q hY hZ v
    simpa only [h q, zero_apply, add_zero] using he
  · intro hc q
    ext v u w
    rw [metricDerivative_eq_extend]
    have he := hc (FiberBundle.extend Q.ModelSpace u) (FiberBundle.extend Q.ModelSpace w) q
      (FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u)
      (FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace w) v
    simp only [FiberBundle.extend_apply_self] at he
    simp only [zero_apply]
    linarith

end AOCM.ReferenceConnection
