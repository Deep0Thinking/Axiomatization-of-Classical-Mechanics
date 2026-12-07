/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.NewtonianModel
public import AOCM.Particles.Basic

/-!
# Evolution derived from Newtonian particle data

Positive constant masses and admitted net particle forces determine a Newtonian
model and its common evolution model. The native motion predicate is the
component equation `mᵢ aᵢ = fᵢ`; its histories correspond bijectively to normalized
state motions. No interaction decomposition or reciprocity assumption is required.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

-- Expose the Cartesian manifold's model space when elaborating component accelerations.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

/-- The component form of Newton's second law for supplied masses and net forces. -/
def NewtonianPrinciple {N d : ℕ} {D : EvolutionDomain (Configuration N d)}
    (m : Fin N → ℝ)
    (F : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d)
      D.Point (Space d) 1) {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ (t : I.Point) (i : Fin N),
    m i • component N d i (IntervalCoordinates.acceleration γ.history t) =
      F i (γ.stateHistory t)

end AOCM.Particles

namespace AOCM.Particles.Model

variable {N d : ℕ} (P : Model N d)

/-- The particle mass metric, flat connection and net forces form a Newtonian model. -/
def toNewtonianModel : NewtonianModel := P.newtonianModel

/-- Particle dynamics as a common evolution model on the tangent state space. -/
def toEvolutionModel : EvolutionModel := P.toNewtonianModel.toEvolutionModel

/-- The supplied regular data certify the associated evolution field as C¹. -/
instance toEvolutionModel_isC1 : P.toEvolutionModel.field.IsC1 :=
  P.toNewtonianModel.toEvolutionModel_isC1

/-- The particle field is the field of the induced Newtonian model. -/
@[simp] theorem toEvolutionModel_field :
    P.toEvolutionModel.field = P.toNewtonianModel.toEvolutionModel.field := rfl

/-- The particle evolution field has the second-order property for its configuration. -/
theorem toEvolutionModel_isSecondOrder :
    P.toEvolutionModel.IsSecondOrder (Configuration N d) rfl :=
  P.toNewtonianModel.toEvolutionModel_isSecondOrder

/-- A particle motion satisfies Newton's equation separately for every particle. -/
def IsMotion {I : TimeInterval} (γ : AdmissibleHistory P.domain I) : Prop :=
  Particles.NewtonianPrinciple P.mass P.force γ

/-- All particle histories permitted by the component Newton equations. -/
abbrev Motion (I : TimeInterval) :=
  {γ : AdmissibleHistory P.domain I // P.IsMotion γ}

/-- The particle specification uses the component Newton equations, without
assuming an interaction decomposition, reciprocity or centrality. -/
def motionSpecification :
    MotionSpecification (Configuration N d).tangentStateSpace P.domain.toStateDomain :=
  AdmissibleHistory.motionSpecification P.IsMotion

/-- The particle equations are exactly the induced covariant Newton equation. -/
theorem isMotion_iff_newtonian {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    P.IsMotion γ ↔ P.toNewtonianModel.IsMotion γ :=
  (P.newton_second_law γ).symm.trans (P.newtonianModel.isMotion_iff_Newton γ)

/-- A lifted particle history follows the evolution exactly when its Newton equations hold. -/
theorem toEvolutionModel_motion_iff {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion γ.evolutionHistory ↔ P.IsMotion γ :=
  (P.toNewtonianModel.toEvolutionModel_motion_iff γ).trans
    (P.isMotion_iff_newtonian γ).symm

/-- The common evolution criterion written in the original particle components. -/
theorem toEvolutionModel_motion_iff_Newton {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion γ.evolutionHistory ↔
      ∀ (t : I.Point) (i : Fin N),
        P.mass i • component N d i (IntervalCoordinates.acceleration γ.history t) =
          P.force i (γ.stateHistory t) :=
  P.toEvolutionModel_motion_iff γ

/-- Particle histories and normalized state motions carry the same motion data. -/
def motionEquiv (I : TimeInterval) :
    P.Motion I ≃ P.toEvolutionModel.Motion I :=
  (show {γ : AdmissibleHistory P.domain I // P.IsMotion γ} ≃
      {γ : AdmissibleHistory P.domain I // P.toNewtonianModel.IsMotion γ} from
    { toFun := fun γ => ⟨γ.val, (P.isMotion_iff_newtonian γ.val).mp γ.property⟩
      invFun := fun γ => ⟨γ.val, (P.isMotion_iff_newtonian γ.val).mpr γ.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (P.toNewtonianModel.motionEquiv I)

/-- Every normalized state motion has exactly one history satisfying the particle equations. -/
theorem motionEquiv_bijective (I : TimeInterval) : Function.Bijective (P.motionEquiv I) :=
  (P.motionEquiv I).bijective

/-- The particle correspondence preserves the actual position–velocity state history. -/
theorem motionEquiv_stateHistory {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) (t : I.Point) :
    (P.motionEquiv I γ).curve t = γ.val.stateHistory t :=
  P.toNewtonianModel.motionEquiv_stateHistory
    ⟨γ.val, (P.isMotion_iff_newtonian γ.val).mp γ.property⟩ t

/-- The correspondence is the admitted time–position–velocity lift as a C¹ map. -/
theorem motionEquiv_curve {I : TimeInterval}
    (γ : {γ : AdmissibleHistory P.domain I // P.IsMotion γ}) :
    (P.motionEquiv I γ).curve = γ.val.evolutionHistory :=
  ContMDiffMap.ext (P.motionEquiv_stateHistory γ)

end AOCM.Particles.Model
