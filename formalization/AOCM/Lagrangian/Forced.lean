/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Basic
public import AOCM.Lagrangian.Conservation

/-!
# Forced Euler–Lagrange equations

An external force is an independently supplied C¹ covector law. Its evaluation
on coordinate tangent vectors enters the momentum equation with a plus sign.
No regular velocity Hessian, conservative potential, or motion is assumed in
this definition. The zero-force specialization is the existing equation.

## Usage and hypotheses

For smooth `L : Lagrangian D` and C¹ `F : GeneralizedForceLaw D`,
`L.SatisfiesForcedEulerLagrange F γ` states
`d/dt (∂L/∂vⁱ) = ∂L/∂qⁱ + Fᵢ`.
`L.SatisfiesLagrangeDAlembert F γ` states
`δ∫ L dt + ∫ F(δq) dt = 0` for admitted fixed-endpoint variations.
`lagrangeDAlembert_iff_forcedEulerLagrange` proves their equivalence
without a velocity-Hessian assumption. Zero force recovers stationarity.

For natural systems, `F` is the residual force: the total is `−d_q U + F`.
`MassMetric.naturalOn_forced_iff_Newton` uses the Levi–Civita connection.
Holonomic `ideal_iff_forcedEulerLagrange` and `ideal_iff_lagrangeDAlembert`
retain the admitted domain and ideal-reaction hypothesis.

On a Legendre branch `B`, `B.phaseForce F` transports the force.
The phase equation is `ι_X ω = dH − β_F`, giving
`q̇ = ∂p H`, `ṗ = −∂q H + F_H`.
`Branch.forcedEulerLagrange_iff_hamiltonian` gives both directions;
`forced_reconstruct_unique` and `forced_history_bijection` reconstruct
admitted C² configuration histories from C¹ phase motions.
`PhaseForce` alone assumes no regularity; `phaseForce_regular` proves C¹
regularity for transported forces. Motion criteria alone do not supply the
hypotheses of an evolution constructor. Forcing need not preserve energy,
the symplectic form or phase volume.

`MassMetric.naturalOn_motion_iff_forcedHamiltonian` uses all velocity and
momentum fibers above an open base domain. Smaller velocity domains require
an admitted Legendre branch.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- The coordinate and intrinsic covector fibers retain their actual base points.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.GeneralizedForceLaw
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- The force covector expressed in a configuration chart. -/
def inChart (F : GeneralizedForceLaw D) (φ : ConfigurationChart Q) (z : D.Point) :
    Q.ModelSpace →L[ℝ] ℝ :=
  (F.toFun z).comp
    (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart (D.configuration z)))

/-- Coordinate basis evaluation is virtual work on the corresponding tangent vector. -/
theorem inChart_basis (F : GeneralizedForceLaw D) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) (i : Fin Q.dim) :
    F.inChart φ z (EuclideanSpace.single i 1) =
      F.toFun z (φ.coordinateVector i (D.configuration z)) := by
  have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hv : mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm
      (φ.chart (D.configuration z)) (EuclideanSpace.basisFun (Fin Q.dim) ℝ i) =
      φ.coordinateVector i (D.configuration z) := by
    apply hd.mfderiv_injective hz
    rw [φ.derivative_coordinateVector i _ hz]
    have h := congrArg (fun A => A (EuclideanSpace.basisFun (Fin Q.dim) ℝ i))
      (hd.comp_symm_deriv (φ.chart.map_source hz))
    rw [φ.chart.left_inv hz] at h
    exact h
  convert! congrArg (F.toFun z) hv using 1
  simp only [inChart, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_apply]
  rfl

end AOCM.GeneralizedForceLaw

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (L : Lagrangian D) (F : GeneralizedForceLaw D)

/-- Forced Euler–Lagrange equations use the actual momentum derivative along
the admitted history and the supplied external force at that same state. -/
def SatisfiesForcedEulerLagrange {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ (φ : ConfigurationChart Q) (t : I.Point), γ.history t ∈ φ.chart.source →
    ∀ i : Fin Q.dim,
      I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
        L.partialX φ i (φ.stateChart D (γ.stateHistory t)) +
          F.toFun (γ.stateHistory t) (φ.coordinateVector i (γ.history t))

/-- Turning off the external force recovers the original Euler–Lagrange predicate. -/
@[simp] theorem forcedEulerLagrange_zero {I : TimeInterval} (γ : AdmissibleHistory D I) :
    L.SatisfiesForcedEulerLagrange (GeneralizedForceLaw.zero D) γ ↔
      L.SatisfiesEulerLagrange γ := by
  simp only [SatisfiesForcedEulerLagrange, SatisfiesEulerLagrange,
    GeneralizedForceLaw.zero_apply, zero_apply, add_zero]

/-- The forced component equations determine the rate of the whole momentum covector. -/
theorem coordinateMomentum_forced_history_rate {I : TimeInterval}
    (γ : AdmissibleHistory D I) (hγ : L.SatisfiesForcedEulerLagrange F γ)
    (φ : ConfigurationChart Q) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source)
    (u : Q.ModelSpace) :
    deriv (fun s : ℝ => L.coordinateMomentum φ
      (φ.stateChart D (I.extend γ.stateHistory s))) t u =
        fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t)) (0, (u, 0)) +
          F.inChart φ (γ.stateHistory t) u := by
  let Z : ℝ → Coordinates.State Q.ModelSpace :=
    fun s => φ.stateChart D (I.extend γ.stateHistory s)
  let P : ℝ → Q.ModelSpace →L[ℝ] ℝ := fun s => L.coordinateMomentum φ (Z s)
  have hZ : ContDiffAt ℝ 1 Z t := stateHistory_inChart_contDiffAt φ γ t.property
    (by simpa only [I.extend_apply] using hφ)
  have hz : Z t ∈ (φ.stateChart D).target := by
    simpa only [Z, I.extend_apply] using (φ.stateChart D).map_source
      ((φ.mem_stateChart_source D (γ.stateHistory t)).mpr hφ)
  have hP : ContDiffAt ℝ 1 P t :=
    ((L.coordinateMomentum_contDiffAt φ hz).of_le (by simp)).comp (t : ℝ) hZ
  let A : Q.ModelSpace →L[ℝ] ℝ := deriv P t
  let B : Q.ModelSpace →L[ℝ] ℝ :=
    (fderiv ℝ (L.inChart φ) (φ.stateChart D (γ.stateHistory t))).comp
      ((ContinuousLinearMap.inr ℝ ℝ (Q.ModelSpace × Q.ModelSpace)).comp
        (ContinuousLinearMap.inl ℝ Q.ModelSpace Q.ModelSpace)) +
      F.inChart φ (γ.stateHistory t)
  have he : A = B := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis.ext
    intro i
    have h := hγ φ t hφ i
    rw [L.partialV_scalarDeriv_eq_deriv_history φ γ i t hφ] at h
    have hk := ((hP.differentiableAt (by norm_num)).hasDerivAt.clm_apply
      (hasDerivAt_const (t : ℝ) (EuclideanSpace.single i (1 : ℝ)))).deriv
    change deriv (fun s => P s (EuclideanSpace.single i 1)) t = _ at hk
    change deriv (fun s => P s (EuclideanSpace.single i 1)) t = _ at h
    simp only [map_zero, add_zero] at hk
    simpa [A, B, partialX, F.inChart_basis φ (γ.stateHistory t) hφ i]
      using hk.symm.trans h
  exact congrArg (fun C => C u) he

end AOCM.Lagrangian
