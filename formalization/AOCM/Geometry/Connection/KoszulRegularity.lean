/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.BundleRegularity
public import AOCM.Geometry.Connection.Koszul
public import AOCM.Geometry.MetricDuality
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smoothness of the Koszul connection

Finite-dimensional evaluation criteria recover smooth Hom and cotangent
sections from their local pairings. The Koszul expression is smooth on smooth
local fields; smooth metric duality then proves that the constructed connection
is a smooth torsion-free reference connection compatible with the original metric.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM
namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The intrinsic Koszul expression is smooth on smooth local fields. -/
theorem koszul_contMDiffAt {X Y Z : VectorField Q} {q : Q.Carrier}
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ (fun r => g.koszul X Y Z r) q := by
  let : IsManifold Q.model (minSmoothness ℝ 2) Q.Carrier := by
    simpa using (inferInstance : IsManifold Q.model 2 Q.Carrier)
  let : IsManifold Q.model (∞ + 1) Q.Carrier := by simpa using Q.smooth
  have h1 := scalarFieldRate_contMDiffAt (g.pairing_contMDiffAt hY hZ) hX
  have h2 := scalarFieldRate_contMDiffAt (g.pairing_contMDiffAt hX hZ) hY
  have h3 := scalarFieldRate_contMDiffAt (g.pairing_contMDiffAt hX hY) hZ
  have h4 := g.pairing_contMDiffAt hX (hY.mlieBracket_vectorField (m := (⊤ : ℕ∞)) hZ (by simp))
  have h5 := g.pairing_contMDiffAt hY (hZ.mlieBracket_vectorField (m := (⊤ : ℕ∞)) hX (by simp))
  have h6 := g.pairing_contMDiffAt hZ (hX.mlieBracket_vectorField (m := (⊤ : ℕ∞)) hY (by simp))
  let M : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  exact (M.contMDiff _).comp q (((((h1.add h2).sub h3).sub h4).add h5).add h6)

end MassMetric
end AOCM

namespace AOCM

namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The constructed Koszul derivative of smooth local fields is smooth. -/
theorem koszulDerivative_apply_contMDiffAt {X Y : VectorField Q} {q : Q.Carrier}
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model Q.model.tangent ∞
      (fun r => (⟨r, g.koszulDerivative Y r (X r)⟩ : Q.KinematicState)) q := by
  let β (r : Q.Carrier) := g.flat r (g.koszulDerivative Y r (X r))
  have hβ : ContMDiffAt Q.model Q.cotangentModel ∞
      (fun r => (⟨r, β r⟩ : Q.CotangentBundle)) q := by
    apply cotangent_contMDiffAt_of_pairings
    intro Z hZ
    apply (g.koszul_contMDiffAt hX hY hZ).congr_of_eventuallyEq
    filter_upwards [smoothField_eventually_mdifferentiableAt hX,
      smoothField_eventually_mdifferentiableAt hY,
      smoothField_eventually_mdifferentiableAt hZ] with r hrX hrY hrZ
    exact g.koszulDerivativeValue_pairing X Y Z r hrX hrY hrZ
  have h := (g.sharp_smooth q).clm_bundle_apply hβ
  simpa only [β, g.sharp_flat] using h

/-- The actual covariant derivative defined by Koszul is smooth. -/
theorem koszulDerivative_regular :
    CovariantDerivative.ContMDiffCovariantDerivative g.koszulDerivative ∞ := by
  constructor
  constructor
  intro Y hY q _
  apply ContMDiffAt.contMDiffWithinAt
  apply tangentEndomorphism_contMDiffAt_of_apply
  intro X hX
  exact g.koszulDerivative_apply_contMDiffAt hX (by
    simpa using (contMDiffOn_univ.mp hY) q)

/-- The Koszul construction gives a smooth torsion-free reference connection. -/
def koszulConnection : ReferenceConnection Q :=
  ⟨g.koszulDerivative, g.koszulDerivative_regular, g.koszulDerivative_torsion⟩

/-- The constructed connection is compatible with the supplied mass metric. -/
theorem koszulConnection_compatible : g.koszulConnection.IsMetricCompatible g := by
  intro Y Z q hY hZ u
  exact g.koszulDerivative_metric Y Z q hY hZ u

end MassMetric
end AOCM
