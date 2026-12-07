/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.EvolutionModel
public import AOCM.Evolution.MotionSpecification
public import AOCM.Force.NewtonianModel
public import AOCM.Hamiltonian.EvolutionModel
public import AOCM.Hamiltonian.LegendreCorrespondence
public import AOCM.Hamiltonian.SymplecticMotion
public import AOCM.Lagrangian.Model
public import AOCM.Lagrangian.Natural
public import AOCM.Lagrangian.NaturalDomain
public import AOCM.Particles.EvolutionModel

/-!
# Realizations and correspondence of mechanical models

These adapters retain each model's native governing law and its actual
history interpretation. Lagrangian stationarity is specified without regularity;
regularity is needed only to realize it by a field. Natural Newtonian and
Lagrangian systems share a field under their stated metric/potential hypotheses.
The Legendre correspondence instead uses a supplied inverse branch between
different state domains. Forced laws are not silently substituted for these laws.

## Usage and hypotheses

| Type | Native motion | Evolution requirement |
| --- | --- | --- |
| `NewtonianModel` | Admitted C² history satisfying the covariant Newton equation. | Bundled metric, connection and C¹ force. |
| `LagrangianModel` | Admitted C² history stationary under fixed-endpoint variations. | `h : P.IsRegular`. |
| `CotangentHamiltonianModel` | Admitted C¹ phase history satisfying the symplectic equation. | Bundled smooth Hamiltonian. |
| `HolonomicNewtonianModel n` | Admitted C² history satisfying ambient Newton balance with an ideal reaction. | `Fact (1 ≤ n)`. |
| `Particles.Model N d` | Admitted C² history satisfying the component Newton equations. | Bundled positive masses and C¹ forces. |

Use `P.IsMotion` for the law condition and `P.Motion I` for its derived
motion family. `P.toEvolutionModel` constructs the common evolution model.
Particle and holonomic models also expose `toNewtonianModel`.
Their data remain available for energy, force and reaction calculations.

Import `AOCM.Models.Realization` and use `open scoped AOCM` for `E ⤇ P`.
Realization means exact correspondence through the prescribed lift.
`toEvolutionModel_motion_iff` gives the motion criterion;
`motionEquiv` supplies the bijection, and `motionEquiv_curve` identifies
the lifted curve. Configuration histories use `.evolutionHistory`;
Hamiltonian models use `P.liftHistory`.

| History interface | Values |
| --- | --- |
| `ConfigurationHistory.timeStateHistory` | Time, configuration and velocity. |
| `AdmissibleHistory.timeStateHistory` | Those values restricted to the admitted domain. |
| `AdmissibleHistory.evolutionHistory` | The admitted lift bundled as a C¹ map. |
| `EvolutionModel.Motion.timeStateHistory` | The admitted trajectory, equal to `.curve`. |
| `EvolutionModel.Motion.stateHistory` | The state curve with the clock omitted. |

The natural Newtonian–Lagrangian correspondence uses the mass metric's
Levi–Civita connection and a potential force. Legendre correspondence uses
an admitted inverse branch; hyperregularity gives a global state-space map,
not global-in-time existence. Equal motions do not identify all mechanical
data or observables.

A singular Lagrangian may be supplied as model data, but regular realization
does not apply. `VariationalExamples.singularModel_not_realizedBy` gives
a model without a full-domain evolution realization. A smaller constraint
space may permit a different description.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff AOCM

namespace AOCM

universe u


namespace NewtonianModel

/-- Realization uses this model's native histories and prescribed state lift. -/
instance : RealizationRelation EvolutionModel (NewtonianModel) :=
  ⟨fun E P => P.motionSpecification.RealizedBy E⟩

variable (P : NewtonianModel)

/-- The constructed Newtonian field faithfully realizes the covariant force law. -/
theorem realizes : P.motionSpecification.Realizes P.toEvolutionModel.field :=
  MotionSpecification.Realizes.ofMotionEquiv
    (fun I => (P.motionEquiv I).trans EvolutionModel.Motion.fieldEquiv)
    (fun _ γ => P.motionEquiv_curve γ)

/-- The certified Newtonian evolution model realizes the native force law. -/
theorem realizesModel : P.toEvolutionModel ⤇ P :=
  ⟨P.toEvolutionModel.field, P.toEvolutionModel.data.localExistence,
    P.toEvolutionModel.data.localUniqueness, rfl, P.realizes⟩


/-- The prescribed state space, domain and native lift determine the realizing model uniquely. -/
theorem realization_unique {E : EvolutionModel} (h : E ⤇ P) :
    E = P.toEvolutionModel :=
  MotionSpecification.RealizedBy.unique_model h (P.realizesModel)

/-- Under the stated data hypotheses there exists exactly one realizing evolution model. -/
theorem existsUnique_realization : ∃! E : EvolutionModel, E ⤇ P :=
  ⟨P.toEvolutionModel, P.realizesModel, fun _ h => P.realization_unique h⟩

end NewtonianModel

namespace LagrangianModel

/-- Realization uses this model's native histories and prescribed state lift. -/
instance : RealizationRelation EvolutionModel (LagrangianModel) :=
  ⟨fun E P => P.motionSpecification.RealizedBy E⟩

variable (P : LagrangianModel)

/-- Hessian regularity proves faithful realization; it is not part of the native law. -/
theorem realizes (hP : P.IsRegular) :
    P.motionSpecification.Realizes (P.toEvolutionModel hP).field :=
  MotionSpecification.Realizes.ofMotionEquiv
    (fun I => (P.motionEquiv hP I).trans EvolutionModel.Motion.fieldEquiv)
    (fun _ γ => P.motionEquiv_curve hP γ)

/-- The certified regular-Lagrangian model realizes the stationary-action law. -/
theorem realizesModel (hP : P.IsRegular) : P.toEvolutionModel hP ⤇ P :=
  ⟨(P.toEvolutionModel hP).field, (P.toEvolutionModel hP).data.localExistence,
    (P.toEvolutionModel hP).data.localUniqueness, rfl, P.realizes hP⟩


/-- The prescribed state space, domain and native lift determine the realizing model uniquely. -/
theorem realization_unique (hP : P.IsRegular) {E : EvolutionModel} (h : E ⤇ P) :
    E = P.toEvolutionModel hP :=
  MotionSpecification.RealizedBy.unique_model h (P.realizesModel hP)

/-- Under the stated data hypotheses there exists exactly one realizing evolution model. -/
theorem existsUnique_realization (hP : P.IsRegular) : ∃! E : EvolutionModel, E ⤇ P :=
  ⟨P.toEvolutionModel hP, P.realizesModel hP, fun _ h => P.realization_unique hP h⟩

end LagrangianModel

namespace HolonomicNewtonianModel

/-- Realization uses this model's native histories and prescribed state lift. -/
instance {n : ℕ∞} : RealizationRelation EvolutionModel (HolonomicNewtonianModel n) :=
  ⟨fun E C => C.motionSpecification.RealizedBy E⟩

variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)

/-- The intrinsic Newton construction faithfully realizes the ideal ambient law. -/
theorem realizes : C.motionSpecification.Realizes C.toEvolutionModel.field :=
  MotionSpecification.Realizes.ofMotionEquiv
    (fun I => (C.motionEquiv I).trans EvolutionModel.Motion.fieldEquiv)
    (fun _ γ => C.motionEquiv_curve γ)

/-- The certified holonomic evolution model realizes the ideal-reaction law. -/
theorem realizesModel : C.toEvolutionModel ⤇ C :=
  ⟨C.toEvolutionModel.field, C.toEvolutionModel.data.localExistence,
    C.toEvolutionModel.data.localUniqueness, rfl, C.realizes⟩


/-- The prescribed state space, domain and native lift determine the realizing model uniquely. -/
theorem realization_unique {E : EvolutionModel} (h : E ⤇ C) :
    E = C.toEvolutionModel :=
  MotionSpecification.RealizedBy.unique_model h (C.realizesModel)

/-- Under the stated data hypotheses there exists exactly one realizing evolution model. -/
theorem existsUnique_realization : ∃! E : EvolutionModel, E ⤇ C :=
  ⟨C.toEvolutionModel, C.realizesModel, fun _ h => C.realization_unique h⟩

end HolonomicNewtonianModel

namespace Particles.Model

/-- Realization uses this model's native histories and prescribed state lift. -/
instance {N d : ℕ} : RealizationRelation EvolutionModel (Model N d) :=
  ⟨fun E P => P.motionSpecification.RealizedBy E⟩

variable {N d : ℕ} (P : Model N d)

/-- Positive constant masses and C¹ net forces faithfully realize the particle law. -/
theorem realizes : P.motionSpecification.Realizes P.toEvolutionModel.field :=
  MotionSpecification.Realizes.ofMotionEquiv
    (fun I => (P.motionEquiv I).trans EvolutionModel.Motion.fieldEquiv)
    (fun _ γ => P.motionEquiv_curve γ)

/-- The certified particle evolution model realizes the native particle law. -/
theorem realizesModel : P.toEvolutionModel ⤇ P :=
  ⟨P.toEvolutionModel.field, P.toEvolutionModel.data.localExistence,
    P.toEvolutionModel.data.localUniqueness, rfl, P.realizes⟩


/-- The prescribed state space, domain and native lift determine the realizing model uniquely. -/
theorem realization_unique {E : EvolutionModel} (h : E ⤇ P) :
    E = P.toEvolutionModel :=
  MotionSpecification.RealizedBy.unique_model h (P.realizesModel)

/-- Under the stated data hypotheses there exists exactly one realizing evolution model. -/
theorem existsUnique_realization : ∃! E : EvolutionModel, E ⤇ P :=
  ⟨P.toEvolutionModel, P.realizesModel, fun _ h => P.realization_unique h⟩

end Particles.Model


namespace CotangentHamiltonianModel

/-- Realization uses this model's native histories and prescribed state lift. -/
instance : RealizationRelation EvolutionModel (CotangentHamiltonianModel) :=
  ⟨fun E P => P.motionSpecification.RealizedBy E⟩

variable (P : CotangentHamiltonianModel)

/-- Canonical nondegeneracy and smoothness realize Hamilton's native symplectic law. -/
theorem realizes : P.motionSpecification.Realizes P.toEvolutionModel.field := by
  refine ⟨?_, ?_⟩
  · intro I σ
    exact P.toEvolutionModel_motion_iff σ
  · intro I η
    let ξ := EvolutionModel.Motion.ofFieldMotion (E := P.toEvolutionModel) η
    let hσ := P.hamiltonian.stateHistory_isMotion ξ
    refine ⟨⟨ξ.stateHistory, fun t => (hσ t).choose⟩, ?_⟩
    apply ContMDiffMap.ext
    intro t
    exact Subtype.ext (ξ.curve_eq_time_state t).symm

/-- The certified Hamiltonian evolution model realizes the native symplectic law. -/
theorem realizesModel : P.toEvolutionModel ⤇ P :=
  ⟨P.toEvolutionModel.field, P.toEvolutionModel.data.localExistence,
    P.toEvolutionModel.data.localUniqueness, rfl, P.realizes⟩


/-- The prescribed state space, domain and native lift determine the realizing model uniquely. -/
theorem realization_unique {E : EvolutionModel} (h : E ⤇ P) :
    E = P.toEvolutionModel :=
  MotionSpecification.RealizedBy.unique_model h (P.realizesModel)

/-- Under the stated data hypotheses there exists exactly one realizing evolution model. -/
theorem existsUnique_realization : ∃! E : EvolutionModel, E ⤇ P :=
  ⟨P.toEvolutionModel, P.realizesModel, fun _ h => P.realization_unique h⟩

end CotangentHamiltonianModel

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- Natural Newtonian data use the metric's Levi-Civita connection and the specified potential. -/
def naturalNewtonianModel (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    NewtonianModel := ⟨Q, D, g, g.leviCivita, U.conservativeForce D⟩

/-- The corresponding natural Lagrangian retains the same configuration and domain. -/
def naturalLagrangianModel (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    LagrangianModel := ⟨Q, D, g.naturalLagrangian U D⟩

/-- Natural Newtonian and Lagrangian specifications are dynamically equivalent
with their identical position-velocity lift, under the actual natural-system data. -/
theorem natural_dynamicallyEquivalent (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    (g.naturalNewtonianModel U D).motionSpecification.DynamicallyEquivalent
      (g.naturalLagrangianModel U D).motionSpecification := by
  apply (g.naturalNewtonianModel U D).realizes.dynamicallyEquivalent_of_field_eq
    ((g.naturalLagrangianModel U D).realizes (g.natural_regular U D))
  change (g.lawOfForce g.leviCivita (U.conservativeForce D)).toEvolutionField =
    ((g.naturalLagrangian U D).dynamics (g.natural_regular U D)).toEvolutionField
  rw [g.newton_lagrange]

/-- Natural Newtonian data for a potential defined only on a covering open base domain. -/
def naturalNewtonianModelOn {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (U : SmoothPotentialOn B) (hD : B.Covers D) : NewtonianModel :=
  ⟨Q, D, g, g.leviCivita, U.conservativeForce hD⟩

/-- The corresponding natural Lagrangian uses the same admitted domain and local potential. -/
def naturalLagrangianModelOn {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (U : SmoothPotentialOn B) (hD : B.Covers D) : LagrangianModel :=
  ⟨Q, D, g.naturalLagrangianOn U hD⟩

/-- Natural correspondence needs the potential only on an open base domain
covering admitted states; neither a global potential nor global evolution is assumed. -/
theorem naturalOn_dynamicallyEquivalent {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (U : SmoothPotentialOn B) (hD : B.Covers D) :
    (g.naturalNewtonianModelOn U hD).motionSpecification.DynamicallyEquivalent
      (g.naturalLagrangianModelOn U hD).motionSpecification := by
  apply (g.naturalNewtonianModelOn U hD).realizes.dynamicallyEquivalent_of_field_eq
    ((g.naturalLagrangianModelOn U hD).realizes (g.naturalOn_regular U hD))
  change (g.lawOfForce g.leviCivita (U.conservativeForce hD)).toEvolutionField =
    ((g.naturalLagrangianOn U hD).dynamics (g.naturalOn_regular U hD)).toEvolutionField
  rw [g.newton_lagrangeOn]

/-- Natural Newtonian and Lagrangian models have the same associated evolution,
with the Levi-Civita connection and the specified common potential. -/
theorem natural_evolutionModel_eq (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    (g.naturalNewtonianModel U D).toEvolutionModel =
      (g.naturalLagrangianModel U D).toEvolutionModel (g.natural_regular U D) := by
  change (g.lawOfForce g.leviCivita (U.conservativeForce D)).toEvolutionModel =
    ((g.naturalLagrangian U D).dynamics (g.natural_regular U D)).toEvolutionModel
  rw [g.newton_lagrange]

/-- The natural models select the same native histories by their independently stated principles. -/
theorem natural_motion_iff (U : SmoothPotential Q) (D : EvolutionDomain Q)
    {I : TimeInterval} (γ : AdmissibleHistory D I) :
    (g.naturalNewtonianModel U D).IsMotion γ ↔
      (g.naturalLagrangianModel U D).IsMotion γ := by
  rw [← (g.naturalNewtonianModel U D).toEvolutionModel_motion_iff γ,
    ← (g.naturalLagrangianModel U D).toEvolutionModel_motion_iff (g.natural_regular U D) γ]
  change (g.lawOfForce g.leviCivita (U.conservativeForce D)).toEvolutionField.IsMotion
      γ.evolutionHistory ↔
    ((g.naturalLagrangian U D).dynamics (g.natural_regular U D)).toEvolutionField.IsMotion
      γ.evolutionHistory
  rw [g.newton_lagrange]

/-- The corresponding identity of evolution models only needs a potential on a covering domain. -/
theorem naturalOn_evolutionModel_eq {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (U : SmoothPotentialOn B) (hD : B.Covers D) :
    (g.naturalNewtonianModelOn U hD).toEvolutionModel =
      (g.naturalLagrangianModelOn U hD).toEvolutionModel (g.naturalOn_regular U hD) := by
  change (g.lawOfForce g.leviCivita (U.conservativeForce hD)).toEvolutionModel =
    ((g.naturalLagrangianOn U hD).dynamics (g.naturalOn_regular U hD)).toEvolutionModel
  rw [g.newton_lagrangeOn]

/-- Native Newtonian and Lagrangian motions agree on their specified admitted domain. -/
theorem naturalOn_motion_iff {B : PotentialDomain Q} {D : EvolutionDomain Q}
    (U : SmoothPotentialOn B) (hD : B.Covers D) {I : TimeInterval}
    (γ : AdmissibleHistory D I) :
    (g.naturalNewtonianModelOn U hD).IsMotion γ ↔
      (g.naturalLagrangianModelOn U hD).IsMotion γ := by
  rw [← (g.naturalNewtonianModelOn U hD).toEvolutionModel_motion_iff γ,
    ← (g.naturalLagrangianModelOn U hD).toEvolutionModel_motion_iff
      (g.naturalOn_regular U hD) γ]
  change (g.lawOfForce g.leviCivita (U.conservativeForce hD)).toEvolutionField.IsMotion
      γ.evolutionHistory ↔
    ((g.naturalLagrangianOn U hD).dynamics (g.naturalOn_regular U hD)).toEvolutionField.IsMotion
      γ.evolutionHistory
  rw [g.newton_lagrangeOn]

end MassMetric

namespace Lagrangian.Branch

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {L : Lagrangian D} (B : L.Branch)

/-- The stationary histories and Hamiltonian motions on this specified inverse
branch correspond through the actual Legendre phase lift, despite different state spaces. -/
def nativeMotionEquiv (I : TimeInterval) :
    {γ : AdmissibleHistory B.domain I // B.restrictedLagrangian.IsStationary γ} ≃
      {σ : Hamiltonian.History Q I // B.hamiltonian.IsMotion σ} :=
  Equiv.ofBijective
    (fun γ => ⟨B.phaseLift γ.val, (B.stationary_iff_hamiltonian γ.val).mp γ.property⟩)
    (B.history_bijection I)

/-- The forward branch correspondence is precisely the supplied Legendre lift. -/
@[simp] theorem nativeMotionEquiv_phaseLift {I : TimeInterval}
    (γ : {γ : AdmissibleHistory B.domain I // B.restrictedLagrangian.IsStationary γ}) :
    (B.nativeMotionEquiv I γ).val = B.phaseLift γ.val := rfl

/-- The native correspondence retains physical time and uses the chosen branch map. -/
theorem nativeMotionEquiv_state {I : TimeInterval}
    (γ : {γ : AdmissibleHistory B.domain I // B.restrictedLagrangian.IsStationary γ})
    (t : I.Point) :
    (B.diffeo (γ.val.stateHistory t)).val = (t.val, (B.nativeMotionEquiv I γ).val t) :=
  B.state_correspondence γ.val t

/-- The Lagrangian model restricted to the supplied Legendre branch. -/
def lagrangianModel : LagrangianModel := ⟨Q, B.domain, B.restrictedLagrangian⟩

/-- The Hamiltonian model on precisely the supplied branch's image domain. -/
def hamiltonianModel : CotangentHamiltonianModel := ⟨Q, B.phaseDomain, B.hamiltonian⟩

/-- The branch comparison is a correspondence of the two models' native motions,
through the actual Legendre state transformation. -/
def modelMotionEquiv (I : TimeInterval) :
    B.lagrangianModel.Motion I ≃ B.hamiltonianModel.Motion I :=
  (B.nativeMotionEquiv I).trans (B.hamiltonianModel.phaseMotionEquiv I).symm

/-- The native-model correspondence preserves the prescribed Legendre lift exactly. -/
theorem modelMotionEquiv_state {I : TimeInterval} (γ : B.lagrangianModel.Motion I)
    (t : I.Point) :
    (B.diffeo (γ.val.stateHistory t)).val =
      (t.val, (B.modelMotionEquiv I γ).val.history t) :=
  B.nativeMotionEquiv_state γ t

/-- The supplied Legendre branch preserves physical time. -/
theorem diffeo_preserves_time (z : B.domain.Point) : (B.diffeo z).val.1 = z.val.1 := by
  rw [B.formula]
  rfl

/-- Passing to the two associated evolution motions gives exactly the branch state map. -/
theorem modelMotionEquiv_evolutionCurve {I : TimeInterval}
    (γ : B.lagrangianModel.Motion I) (t : I.Point) :
    (B.hamiltonianModel.motionEquiv I (B.modelMotionEquiv I γ)).curve t =
      B.diffeo ((B.lagrangianModel.motionEquiv B.restricted_isRegular I γ).curve t) := by
  apply Subtype.ext
  exact (B.modelMotionEquiv_state γ t).symm

set_option backward.isDefEq.respectTransparency false in
/-- The Legendre branch intertwines the evolution fields on the specified domains.
The identity follows from the actual motion correspondence and local existence. -/
theorem evolutionField_conjugacy (z : B.domain.Point) :
    mfderiv Q.evolutionModel Q.extendedPhaseModel B.diffeo z
        ((B.lagrangianModel.toEvolutionModel B.restricted_isRegular).field.toFun z) =
      B.hamiltonianModel.toEvolutionModel.field.toFun (B.diffeo z) := by
  let E := B.lagrangianModel.toEvolutionModel B.restricted_isRegular
  obtain ⟨I, η, t, ht⟩ := E.exists_motion_through z
  let γ : B.lagrangianModel.Motion I :=
    (B.lagrangianModel.motionEquiv B.restricted_isRegular I).symm η
  have hη : B.lagrangianModel.motionEquiv B.restricted_isRegular I γ = η :=
    (B.lagrangianModel.motionEquiv B.restricted_isRegular I).apply_symm_apply η
  let ξ := B.hamiltonianModel.motionEquiv I (B.modelMotionEquiv I γ)
  have hcurve : (ξ.curve : I.Point → B.phaseDomain.Point) = B.diffeo ∘ η.curve := by
    funext s
    rw [Function.comp_apply, ← hη]
    exact B.modelMotionEquiv_evolutionCurve γ s
  let c : ContMDiffMap 𝓘(ℝ, ℝ) Q.evolutionModel I.Point B.domain.Point 1 :=
    ⟨η.curve, η.curve.contMDiff⟩
  have heq := ξ.equation t
  rw [hcurve] at heq
  change mfderiv 𝓘(ℝ, ℝ) Q.extendedPhaseModel (B.diffeo ∘ c) t (1 : ℝ) =
    B.hamiltonianModel.toEvolutionModel.field.toFun (B.diffeo (c t)) at heq
  rw [mfderiv_comp t (B.diffeo.contMDiff.mdifferentiable (by simp) (c t))
    (c.contMDiff.mdifferentiable (by simp) t)] at heq
  change mfderiv Q.evolutionModel Q.extendedPhaseModel B.diffeo (c t)
      (mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel c t (1 : ℝ)) =
    B.hamiltonianModel.toEvolutionModel.field.toFun (B.diffeo (c t)) at heq
  have hc : mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel c t (1 : ℝ) = E.field.toFun (c t) :=
    η.equation t
  rw [hc, show c t = z from ht] at heq
  exact heq

end Lagrangian.Branch
end AOCM
