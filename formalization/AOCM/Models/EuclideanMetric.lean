/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.NaturalBasic
public import AOCM.Models.CartesianReference
public import AOCM.Reference.AccelerationComparison

/-!
# Constant scalar mass metrics on Euclidean configuration spaces

The metric and its smoothness are constructed directly. Levi–Civita uniqueness
identifies its derivatives on differentiable fields and its history accelerations
with the existing flat connection, without identifying values on arbitrary fields.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Cartesian

/-- A positive constant multiple of the Euclidean inner product is a smooth mass metric compatible with the flat connection. -/
theorem exists_scalarMassMetric (d : ℕ) (m : ℝ) (hm : 0 < m) :
    ∃ h : MassMetric (configuration d),
      (∀ (q u v : Space d), h.form q u v = m * inner ℝ u v) ∧
      (flatConnection d).IsMetricCompatible h := by
  let B : Space d →L[ℝ] Space d →L[ℝ] ℝ := m • innerSL ℝ
  let h : MassMetric (configuration d) := {
    form := fun _ => B
    symmetric := by
      intro q u v
      change m * inner ℝ (show Space d from u) v = m * inner ℝ (show Space d from v) u
      rw [real_inner_comm]
    positive := by
      intro q v hv
      change 0 < m * inner ℝ (show Space d from v) v
      exact mul_pos hm (real_inner_self_pos.mpr hv)
    regular := by
      intro q
      rw [Bundle.contMDiffAt_section]
      convert! contMDiffAt_const (c := B) using 1
      ext u v
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
      rfl }
  refine ⟨h, fun _ _ _ => rfl, ?_⟩
  intro Y Z q hY hZ v
  have hd {X : VectorField (configuration d)}
      (hX : MDifferentiableAt (configuration d).model (configuration d).model.tangent
        (fun r => (⟨r, X r⟩ : (configuration d).KinematicState)) q) :
      DifferentiableAt ℝ (fun r : Space d => (show Space d from X r)) q :=
    ((contMDiff_snd_tangentBundle_modelSpace (Space d) 𝓘(ℝ, Space d) (n := 1)).mdifferentiable
      (by norm_num) _ |>.comp q hX).differentiableAt
  change mfderiv 𝓘(ℝ, Space d) 𝓘(ℝ, ℝ) (fun r : Space d => B (Y r) (Z r)) (show Space d from q) v = _
  rw [mfderiv_eq_fderiv, B.fderiv_of_bilinear (hd hY) (hd hZ)]
  change B (Y q) (fderiv ℝ (fun r : Space d => Z r) q v) + B (fderiv ℝ (fun r : Space d => Y r) q v) (Z q) = _
  rw [flatConnection_cov, flatConnection_cov]
  exact add_comm _ _

/-- The constant Euclidean mass metric with the specified positive scalar mass. -/
def scalarMassMetric (d : ℕ) (m : ℝ) (hm : 0 < m) : MassMetric (configuration d) :=
  (exists_scalarMassMetric d m hm).choose

/-- The chosen metric has exactly the stated constant bilinear form. -/
theorem scalarMassMetric_apply (d : ℕ) (m : ℝ) (hm : 0 < m) (q u v : Space d) :
    (scalarMassMetric d m hm).form q u v = m * inner ℝ u v :=
  (exists_scalarMassMetric d m hm).choose_spec.1 q u v

/-- The flat connection is compatible with the constant scalar mass metric. -/
theorem scalarMassMetric_compatible (d : ℕ) (m : ℝ) (hm : 0 < m) :
    (flatConnection d).IsMetricCompatible (scalarMassMetric d m hm) :=
  (exists_scalarMassMetric d m hm).choose_spec.2

/-- Raising an ambient inner-product covector divides its representing vector by the mass. -/
theorem scalarMassMetric_sharp_inner (d : ℕ) (m : ℝ) (hm : 0 < m) (q x : Space d) :
    (scalarMassMetric d m hm).sharp q (innerSL ℝ x) = m⁻¹ • x := by
  apply (scalarMassMetric d m hm).flat_injective q
  rw [MassMetric.flat_sharp]
  apply ContinuousLinearMap.ext
  intro v
  change inner ℝ x (show Space d from v) = (scalarMassMetric d m hm).form q (m⁻¹ • x) v
  rw [scalarMassMetric_apply, real_inner_smul_left]
  field_simp

/-- The Levi–Civita acceleration of the constant mass metric is the ordinary second derivative. -/
theorem scalarMassMetric_acceleration (d : ℕ) (m : ℝ) (hm : 0 < m)
    {I : TimeInterval} (γ : ConfigurationHistory (configuration d) I) (t : I.Point) :
    (scalarMassMetric d m hm).leviCivita.acceleration γ t =
      IntervalCoordinates.acceleration γ t := by
  have he := (scalarMassMetric d m hm).leviCivita_unique (flatConnection d)
    (scalarMassMetric_compatible d m hm)
  rw [ReferenceConnection.acceleration_eq_of_difference_eq_zero _ _ γ t
    (he (γ t) (Set.mem_univ _)), flatConnection_acceleration]

/-- On differentiable vector fields, the Levi–Civita derivative is the ordinary Euclidean derivative. -/
theorem scalarMassMetric_cov (d : ℕ) (m : ℝ) (hm : 0 < m)
    (Y : VectorField (configuration d)) (q u : Space d)
    (hY : MDifferentiableAt (configuration d).model (configuration d).model.tangent
      (fun x => (⟨x, Y x⟩ : (configuration d).KinematicState)) q) :
    (scalarMassMetric d m hm).leviCivita.cov Y q u =
      fderiv ℝ (fun x : Space d => (show Space d from Y x)) q u := by
  have hd := (scalarMassMetric d m hm).leviCivita.difference_apply (flatConnection d)
    (fun _ => u) Y q hY
  have he := (scalarMassMetric d m hm).leviCivita_unique (flatConnection d)
    (scalarMassMetric_compatible d m hm) q (Set.mem_univ _)
  rw [he] at hd
  have hcov : (scalarMassMetric d m hm).leviCivita.cov Y q u = (flatConnection d).cov Y q u :=
    (sub_eq_zero.mp hd.symm).symm
  rw [hcov, flatConnection_cov]
  rfl

end AOCM.Cartesian
