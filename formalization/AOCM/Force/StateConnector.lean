/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Acceleration
public import AOCM.Kinematics.ScalarDerivative

/-!
# The connection applied to a rate of change of state

Differentiate the recorded velocity covariantly in an arbitrary tangent
direction of D. The finite expansion rule derives its coordinate expression.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM



namespace StateVector

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (W : (z : D.Point) → Q.Velocity (D.configuration z))
  {ι : Type} (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

def coefficient (i : ι) (z : D.Point) : ℝ :=
  e.localFrameCoeff Q.model b i (D.configuration z) (W z)

theorem coefficient_smul (f : D.Point → ℝ) (i : ι) :
    coefficient (f • W) e b i = f * coefficient W e b i := by
  funext z
  simp [coefficient, map_smul, smul_eq_mul]

theorem coefficient_sum {κ : Type} (s : Finset κ)
    (V : κ → (z : D.Point) → Q.Velocity (D.configuration z)) (i : ι) :
    coefficient (∑ j ∈ s, V j) e b i = ∑ j ∈ s, coefficient (V j) e b i := by
  funext z
  simp [coefficient, Finset.sum_apply, map_sum]

theorem frame_sum [Fintype ι] (z : D.Point) (hz : D.configuration z ∈ e.baseSet) :
    W z = ∑ i, coefficient W e b i z • e.localFrame b i (D.configuration z) := by
  simpa only [coefficient, FiberBundle.extend_apply_self] using
    (e.eq_sum_localFrameCoeff_smul (I := Q.model) (b := b)
      (s := FiberBundle.extend Q.ModelSpace (W z)) hz)

end StateVector

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {D : EvolutionDomain Q}
  {ι : Type} [Fintype ι] (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

def localStateDerivative (W : (z : D.Point) → Q.Velocity (D.configuration z))
    (z : D.Point) (w : TangentSpace Q.evolutionModel z) : Q.Velocity (D.configuration z) :=
  ∑ i, (StateVector.coefficient W e b i z • conn.cov (e.localFrame b i) (D.configuration z)
      (mfderiv Q.evolutionModel Q.model D.configuration z w) +
    D.scalarRate (StateVector.coefficient W e b i) z w • e.localFrame b i (D.configuration z))

theorem localStateDerivative_congr
    (W V : (z : D.Point) → Q.Velocity (D.configuration z))
    (z : D.Point) (w : TangentSpace Q.evolutionModel z) (h : ∀ᶠ y in 𝓝 z, W y = V y) :
    conn.localStateDerivative e b W z w = conn.localStateDerivative e b V z w := by
  apply Finset.sum_congr rfl
  intro i _
  have hc : StateVector.coefficient W e b i =ᶠ[𝓝 z] StateVector.coefficient V e b i := by
    filter_upwards [h] with y hy
    exact congrArg (e.localFrameCoeff Q.model b i (D.configuration y)) hy
  rw [hc.eq_of_nhds, D.scalarRate_congr w hc]

theorem localStateDerivative_sum {κ : Type} (s : Finset κ)
    (W : κ → (z : D.Point) → Q.Velocity (D.configuration z))
    (z : D.Point) (w : TangentSpace Q.evolutionModel z)
    (hW : ∀ j ∈ s, ∀ i, MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ)
      (StateVector.coefficient (W j) e b i) z) :
    conn.localStateDerivative e b (∑ j ∈ s, W j) z w =
      ∑ j ∈ s, conn.localStateDerivative e b (W j) z w := by
  simp only [localStateDerivative, StateVector.coefficient_sum, Finset.sum_apply]
  simp_rw [D.scalarRate_sum s _ z w (fun j hj => hW j hj _)]
  simp only [Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_comm

theorem localStateDerivative_smul (f : D.Point → ℝ)
    (W : (z : D.Point) → Q.Velocity (D.configuration z))
    (z : D.Point) (w : TangentSpace Q.evolutionModel z) (hz : D.configuration z ∈ e.baseSet)
    (hf : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) f z)
    (hW : ∀ i, MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (StateVector.coefficient W e b i) z) :
    conn.localStateDerivative e b (f • W) z w =
      f z • conn.localStateDerivative e b W z w + D.scalarRate f z w • W z := by
  rw [StateVector.frame_sum W e b z hz]
  simp only [localStateDerivative, StateVector.coefficient_smul, Pi.mul_apply]
  simp_rw [D.scalarRate_mul w hf (hW _)]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_smul, smul_add, mul_smul, add_assoc]

theorem localStateDerivative_restriction (Y : VectorField Q) (z : D.Point)
    (w : TangentSpace Q.evolutionModel z) (hz : D.configuration z ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)) (D.configuration z)) :
    conn.localStateDerivative e b (fun y => Y (D.configuration y)) z w =
      conn.cov Y (D.configuration z) (mfderiv Q.evolutionModel Q.model D.configuration z w) := by
  rw [conn.cov_frame e b Y (D.configuration z) hz hY]
  apply Finset.sum_congr rfl
  intro i _
  have hd := mfderiv_comp_apply z
    (frameCoefficient_mdifferentiableAt e b Y (D.configuration z) hz hY i)
    (D.configuration_smooth.mdifferentiable (by simp) z) w
  exact congrArg (fun c : ℝ => StateVector.coefficient (fun y => Y (D.configuration y)) e b i z •
    conn.cov (e.localFrame b i) (D.configuration z)
      (mfderiv Q.evolutionModel Q.model D.configuration z w) + c • e.localFrame b i (D.configuration z)) hd

/-- A local finite expansion can be differentiated in any state direction. -/
theorem localStateDerivative_expansion {κ : Type} [Fintype κ]
    (W : (z : D.Point) → Q.Velocity (D.configuration z)) (Y : κ → VectorField Q)
    (f : κ → D.Point → ℝ) (z : D.Point) (w : TangentSpace Q.evolutionModel z)
    (hz : D.configuration z ∈ e.baseSet)
    (hY : ∀ j, MDifferentiableAt Q.model Q.model.tangent
      (fun q => (⟨q, Y j q⟩ : Q.KinematicState)) (D.configuration z))
    (hf : ∀ j, MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (f j) z)
    (he : ∀ᶠ y in 𝓝 z, W y = ∑ j, f j y • Y j (D.configuration y)) :
    conn.localStateDerivative e b W z w = ∑ j,
      (f j z • conn.cov (Y j) (D.configuration z)
        (mfderiv Q.evolutionModel Q.model D.configuration z w) +
        D.scalarRate (f j) z w • Y j (D.configuration z)) := by
  let V (j : κ) : (z : D.Point) → Q.Velocity (D.configuration z) := fun y => Y j (D.configuration y)
  let Z (j : κ) := f j • V j
  have hV (j : κ) (i : ι) : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ)
      (StateVector.coefficient (V j) e b i) z :=
    (frameCoefficient_mdifferentiableAt e b (Y j) (D.configuration z) hz (hY j) i).comp z
      (D.configuration_smooth.mdifferentiable (by simp) z)
  have hZ (j : κ) (i : ι) : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ)
      (StateVector.coefficient (Z j) e b i) z := by
    rw [show Z j = f j • V j from rfl, StateVector.coefficient_smul]
    exact (hf j).mul (hV j i)
  have he' : ∀ᶠ y in 𝓝 z, W y = (∑ j, Z j) y := by
    simpa only [Z, V, Pi.smul_apply', Finset.sum_apply] using he
  rw [conn.localStateDerivative_congr e b W _ z w he',
    conn.localStateDerivative_sum e b Finset.univ Z z w (fun j _ => hZ j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Z j = f j • V j from rfl,
    conn.localStateDerivative_smul e b (f j) (V j) z w hz (hf j) (hV j),
    conn.localStateDerivative_restriction e b (Y j) z w hz (hY j)]

omit e b [Fintype ι] [MemTrivializationAtlas e] in
/-- The connection operator applied to the recorded velocity on D. -/
def connector (z : D.Point) (w : TangentSpace Q.evolutionModel z) : Q.Velocity (D.configuration z) :=
  conn.localStateDerivative (trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z))
    (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis D.velocity z w

end ReferenceConnection

end AOCM
