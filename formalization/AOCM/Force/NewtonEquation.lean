/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Correspondence
public import AOCM.Kinematics.StateDerivative

/-!
# Newton's equation in covariant form

The equivalence uses the actual derivative of each admissible state history.
It does not assume that the history is already a motion in the reverse direction.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace StateVector

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

theorem coefficient_contMDiffAt {ι : Type} (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis ι ℝ Q.ModelSpace) (W : (z : D.Point) → Q.Velocity (D.configuration z))
    (i : ι) (z : D.Point) (hz : D.configuration z ∈ e.baseSet)
    (hW : ContMDiffAt Q.evolutionModel Q.model.tangent 1
      (fun y => (⟨D.configuration y, W y⟩ : Q.KinematicState)) z) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1 (coefficient W e b i) z := by
  let l : Q.ModelSpace →ₗ[ℝ] ℝ :=
    { toFun := fun v => b.repr v i
      map_add' := by simp
      map_smul' := by simp }
  have hc := (e.contMDiffAt_iff
    (f := fun y : D.Point => (⟨D.configuration y, W y⟩ : Q.KinematicState))
    (e.mem_source.mpr hz)).mp hW
  apply ((l.toContinuousLinearMap.contMDiff (n := 1)).contMDiffAt.comp z hc.2).congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hz)] with y hy
  change e.localFrameCoeff Q.model b i (D.configuration y) (W y) =
    b.repr (e (⟨D.configuration y, W y⟩ : Q.KinematicState)).2 i
  simpa only [FiberBundle.extend_apply_self] using
    (e.localFrameCoeff_eq_coeff (I := Q.model) (b := b)
      (s := FiberBundle.extend Q.ModelSpace (W y)) (i := i) hy)

end StateVector



namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {D : EvolutionDomain Q}
  {I : TimeInterval}

/-- The connection operator on an arbitrary admitted history is its actual acceleration. -/
theorem connector_stateTangent (γ : AdmissibleHistory D I) (t : I.Point) :
    conn.connector (γ.stateHistory t) (γ.stateTangent t) = conn.acceleration γ.history t := by
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (γ.history t)
  let b := (EuclideanSpace.basisFun (Fin Q.dim) ℝ).toBasis
  have ht : γ.history t ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hd (i : Fin Q.dim) :
      D.scalarRate (StateVector.coefficient D.velocity e b i) (γ.stateHistory t) (γ.stateTangent t) =
        TimeInterval.scalarDeriv (HistoryField.coefficient γ.history.velocity e b i) t := by
    exact (mfderiv_comp_apply t
      ((StateVector.coefficient_contMDiffAt e b D.velocity i (γ.stateHistory t) ht
        (D.velocity_smooth.of_le (by simp) _)).mdifferentiableAt (by norm_num))
      (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)).symm
  rw [conn.acceleration_eq_frame e b γ.history t ht]
  unfold connector localStateDerivative
  rw [γ.stateTangent_configuration t]
  apply Finset.sum_congr rfl
  intro i _
  change StateVector.coefficient D.velocity e b i (γ.stateHistory t) •
      conn.cov (e.localFrame b i) (γ.history t) (γ.history.velocity t) +
      D.scalarRate (StateVector.coefficient D.velocity e b i) (γ.stateHistory t) (γ.stateTangent t) •
        e.localFrame b i (γ.history t) = _
  rw [hd i]
  rfl

end ReferenceConnection

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) (conn : ReferenceConnection Q)
  {D : EvolutionDomain Q} {I : TimeInterval}

/-- The intrinsic state equation is equivalent to the covariant force equation. -/
theorem isMotion_iff_Newton (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) :
    γ.IsMotion (g.lawOfForce conn F) ↔ ∀ t : I.Point,
      g.flat (γ.history t) (conn.acceleration γ.history t) = F.toFun (γ.stateHistory t) := by
  constructor
  · intro hγ t
    have h := g.associatedForce_on_motion conn (g.lawOfForce conn F) γ hγ t
    simpa only [g.associatedForce_lawOfForce conn F] using h.symm
  · intro h t
    apply conn.connector_injective_secondOrder (γ.stateHistory t) (γ.stateTangent t)
      ((g.lawOfForce conn F).toFun (γ.stateHistory t))
      (γ.stateTangent_time t) ((g.lawOfForce conn F).time_component _)
      (γ.stateTangent_configuration t) ((g.lawOfForce conn F).configuration_component _)
    rw [conn.connector_stateTangent γ t, ← conn.lawAcceleration_eq_connector,
      g.lawOfForce_acceleration]
    exact (g.flat_eq_iff _ _ _).mp (h t)

end MassMetric

namespace NewtonianModel

/-- Newton's equation characterizes the motions of the constructed model. -/
theorem isMotion_iff_Newton (P : NewtonianModel) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) : γ.IsMotion P.model.law ↔ ∀ t : I.Point,
      P.massMetric.flat (γ.history t) (P.connection.acceleration γ.history t) =
        P.force.toFun (γ.stateHistory t) :=
  P.massMetric.isMotion_iff_Newton P.connection P.force γ

end NewtonianModel

end AOCM
