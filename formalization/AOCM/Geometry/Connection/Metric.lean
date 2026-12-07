/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Basic
public import AOCM.Geometry.MassMetric

/-!
# Metric-compatible reference connections

Compatibility is defined using the actual derivative of the metric pairing.
Subtracting two compatibility equations makes their difference skew-adjoint;
torsion-freeness makes it symmetric. Nondegeneracy then forces it to vanish.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM

namespace ReferenceConnection

/-- Metric compatibility: the covariant derivative of the metric vanishes. -/
def IsMetricCompatible {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
    (g : MassMetric Q) : Prop :=
  ∀ (Y Z : VectorField Q) (q : Q.Carrier),
    MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q →
    MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q →
    ∀ v : Q.Velocity q,
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (fun r => g.form r (Y r) (Z r)) q v) =
        g.form q (conn.cov Y q v) (Z q) + g.form q (Y q) (conn.cov Z q v)

end ReferenceConnection

end AOCM

namespace AOCM.ReferenceConnection
variable {Q : ConfigurationManifold} (conn conn' : ReferenceConnection Q)
  (g : MassMetric Q)

/-- The difference of two metric connections is skew-adjoint in its field slots. -/
theorem metric_difference_skew
    (hc : conn.IsMetricCompatible g) (hc' : conn'.IsMetricCompatible g)
    (q : Q.Carrier) (u v w : Q.Velocity q) :
    g.form q (conn.difference conn' q u v) w +
      g.form q u (conn.difference conn' q w v) = 0 := by
  let Y := FiberBundle.extend Q.ModelSpace u
  let Z := FiberBundle.extend Q.ModelSpace w
  let X := FiberBundle.extend Q.ModelSpace v
  have hY := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u
  have hZ := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace w
  have h := hc Y Z q hY hZ v
  have h' := hc' Y Z q hY hZ v
  have hd := conn.difference_apply conn' X Y q hY
  have he := conn.difference_apply conn' X Z q hZ
  simp only [X, Y, Z, FiberBundle.extend_apply_self, apply] at hd he h h'
  rw [hd, he]
  simp only [map_sub, sub_apply]
  linarith

/-- Torsion-free metric connections have the same difference tensor. -/
theorem difference_eq_zero_of_metric_compatible
    (hc : conn.IsMetricCompatible g) (hc' : conn'.IsMetricCompatible g)
    (q : Q.Carrier) : conn.difference conn' q = 0 := by
  have hpair (u v w : Q.Velocity q) : g.form q (conn.difference conn' q u v) w = 0 := by
    have h1 := conn.metric_difference_skew conn' g hc hc' q u v w
    have h2 := conn.metric_difference_skew conn' g hc hc' q v w u
    have h3 := conn.metric_difference_skew conn' g hc hc' q w u v
    rw [g.symmetric q u, conn.difference_symmetric conn' q w v] at h1
    rw [g.symmetric q v, conn.difference_symmetric conn' q u w] at h2
    rw [g.symmetric q w, conn.difference_symmetric conn' q v u] at h3
    linarith
  ext u v
  change conn.difference conn' q u v = 0
  exact (g.self_eq_zero_iff q _).mp (hpair u v _)

end AOCM.ReferenceConnection
