/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.NaturalBasic

/-!
# Metric gradients and Hessians

The original metric Hessian uses the actual Levi–Civita derivative of the
raised scalar differential. Its gradient and derivative are smooth fields.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

abbrev SmoothScalar (Q : ConfigurationManifold) := ContMDiffMap Q.model 𝓘(ℝ, ℝ) Q.Carrier ℝ ∞

namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The metric Hessian, using the actual covariant derivative of the gradient. -/
def hessian (f : SmoothScalar Q) (q : Q.Carrier) (u v : Q.Velocity q) : ℝ :=
  g.form q (g.leviCivita.cov (fun x => g.sharp x (mfderiv Q.model 𝓘(ℝ, ℝ) f x)) q u) v

/-- The metric gradient of a smooth scalar is a smooth tangent field. -/
theorem scalarGradient_smooth (f : SmoothScalar Q) :
    ContMDiff Q.model Q.model.tangent ∞
      (fun q => (⟨q, g.sharp q (mfderiv Q.model 𝓘(ℝ, ℝ) f q)⟩ : Q.KinematicState)) := by
  intro q
  exact (g.sharp_smooth q).clm_bundle_apply (scalarDifferential_contMDiffAt (f.contMDiff q))

/-- The actual covariant derivative of the scalar gradient is a smooth endomorphism field. -/
theorem scalarGradient_cov_smooth (f : SmoothScalar Q) :
    ContMDiff Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.ModelSpace)) ∞
      (fun q => (⟨q, g.leviCivita.cov (fun r => g.sharp r (mfderiv Q.model 𝓘(ℝ, ℝ) f r)) q⟩ :
        Bundle.TotalSpace (Q.ModelSpace →L[ℝ] Q.ModelSpace) (fun q => Q.Velocity q →L[ℝ] Q.Velocity q))) := by
  exact contMDiffOn_univ.mp (g.leviCivita.regular.contMDiff.contMDiff
    (σ := fun r => g.sharp r (mfderiv Q.model 𝓘(ℝ, ℝ) f r))
      (by simpa using (g.scalarGradient_smooth f).contMDiffOn))

/-- Twice differentiating a scalar constant along a C² history gives the actual Hessian–acceleration identity. -/
theorem hessian_acceleration_of_constant {D : EvolutionDomain Q} {I : TimeInterval}
    (f : SmoothScalar Q) (γ : AdmissibleHistory D I) (c : ℝ)
    (hc : ∀ s, f (γ.history s) = c) (t : I.Point) :
    g.hessian f (γ.history t) (γ.history.velocity t) (γ.history.velocity t) +
      (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) f (γ.history t) (g.leviCivita.acceleration γ.history t)) = 0 := by
  let X : VectorField Q := fun q => g.sharp q (mfderiv Q.model 𝓘(ℝ, ℝ) f q)
  have hX := g.scalarGradient_smooth f
  let H : D.Point → ℝ := fun z => g.form (D.configuration z) (X (D.configuration z)) (D.velocity z)
  have hH : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ H :=
    scalar_contMDiff_of_section D.configuration _
      (((g.regular.comp D.configuration_smooth).clm_bundle_apply (hX.comp D.configuration_smooth)).clm_bundle_apply
        D.velocity_smooth)
  have hzero : H ∘ γ.stateHistory = fun _ => 0 := by
    funext s
    have hd := mfderiv_comp_apply s (f.contMDiff.mdifferentiable (by simp) (γ.history s))
      (γ.history.contMDiff.mdifferentiable (by norm_num) s) (1 : ℝ)
    have he : f ∘ γ.history = fun _ => c := funext hc
    rw [he, mfderiv_const] at hd
    change g.flat (γ.history s) (g.sharp (γ.history s) (mfderiv Q.model 𝓘(ℝ, ℝ) f (γ.history s)))
      (γ.history.velocity s) = 0
    rw [g.flat_sharp]
    exact hd.symm
  have hrate : D.scalarRate H (γ.stateHistory t) (γ.stateTangent t) = 0 := by
    have hd := mfderiv_comp_apply t (hH.mdifferentiable (by simp) (γ.stateHistory t))
      (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
    change TimeInterval.scalarDeriv (H ∘ γ.stateHistory) t =
      D.scalarRate H (γ.stateHistory t) (γ.stateTangent t) at hd
    rw [hzero] at hd
    simpa only [TimeInterval.scalarDeriv, mfderiv_const, zero_apply] using hd.symm
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ.history t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : D.configuration (γ.stateHistory t) ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hW := (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).comp
    (D.configuration_smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp))
  have hp := g.compatible_pairing_rate g.leviCivita g.leviCivita_compatible e b
    (fun z => X (D.configuration z)) D.velocity (γ.stateHistory t) (γ.stateTangent t) ht
    (hW (γ.stateHistory t)) (D.velocity_smooth.of_le (by simp) (γ.stateHistory t))
  rw [g.leviCivita.localStateDerivative_restriction e b X _ _ ht
    (hX.mdifferentiable (by simp) (γ.history t)), γ.stateTangent_configuration t] at hp
  change D.scalarRate H (γ.stateHistory t) (γ.stateTangent t) =
    g.hessian f (γ.history t) (γ.history.velocity t) (γ.history.velocity t) +
      g.flat (γ.history t) (g.sharp (γ.history t) (mfderiv Q.model 𝓘(ℝ, ℝ) f (γ.history t)))
        (g.leviCivita.connector (γ.stateHistory t) (γ.stateTangent t)) at hp
  rw [g.flat_sharp, g.leviCivita.connector_stateTangent γ t] at hp
  exact hp.symm.trans hrate

end MassMetric
end AOCM
