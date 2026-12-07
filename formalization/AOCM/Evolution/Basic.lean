/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.StateManifold
public import AOCM.Kinematics.TimeInterval
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Evolution with a normalized clock

`StateDomain` specifies admitted time–state pairs. `EvolutionField` is a
vector field on that domain whose time component is one. `EvolutionModel`
bundles the state geometry, domain, and field with local existence and uniqueness
of classical C¹ motions. Ambient continuity is an optional additional property.
`EvolutionModel.Motion` records a solution at its actual physical time.

## Usage and hypotheses

`EvolutionField` requires the unit clock condition, without ambient continuity.
`EvolutionModel` adds `HasLocalExistence` and `HasLocalUniqueness` for classical
C¹ integral curves. `EvolutionField.hasLocalExistence_iff` and
`EvolutionField.hasLocalUniqueness_iff` identify the germ conditions with
clock-normalized local motions.

Every model has unique maximal motions. Completeness, continuous dependence
and a uniform nearby lifetime are separate properties.

| Property | Use |
| --- | --- |
| `IsC1` | Sufficient for local determinism and C² state histories. |
| `IsLocallyLipschitz` | Sufficient for local determinism and uniform nearby existence. |
| `HasUniformLocalExistence` | Additional common lifetime used in compact continuation. |
| `IsContinuous` | Optional ambient continuity; not a model requirement. |

The Lean Lipschitz certificate concerns the full field in extended time–state
charts. It is stronger than continuity in time and locally uniform state
Lipschitz bounds. General Peano existence and continuous dependence from
continuity plus uniqueness are not yet formalized.

`Applications.Counterexamples.LowRegularity` and `Applications.Counterexamples.DiscontinuousEvolution` construct
deterministic models by explicit solutions. `Applications.Norton.Evolution`
proves nonuniqueness for a raw field. Failure of a sufficient regularity
condition alone does not prove nonuniqueness.

Use `Evolution.Continuation`, `FirstIntegral` and `Dissipation` for general
state results. Identification from all local motions requires a fixed state
space, domain and clock and uses local existence. It does not identify
mechanical parameters from finite observations.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace AOCM

universe u

/-- A nonempty open domain of admitted time–state pairs. -/
structure StateDomain (S : StateManifold) where
  openSet : TopologicalSpace.Opens S.ExtendedSpace
  nonempty : (openSet : Set S.ExtendedSpace).Nonempty

namespace StateDomain

variable {S : StateManifold}

/-- An admitted time–state pair, retaining its membership proof. -/
abbrev Point (U : StateDomain S) := U.openSet

instance (U : StateDomain S) : Nonempty U.Point := U.nonempty.to_subtype

/-- The physical time recorded in an admitted state. -/
abbrev time (U : StateDomain S) (z : U.Point) : ℝ := z.val.1

/-- The state recorded in an admitted time–state pair. -/
def state (U : StateDomain S) (z : U.Point) : S.Carrier := z.val.2

/-- The time projection is smooth on the open domain. -/
theorem time_smooth (U : StateDomain S) :
    ContMDiff S.extendedModel 𝓘(ℝ, ℝ) ∞ U.time :=
  contMDiff_fst.comp contMDiff_subtype_val

/-- The state projection is smooth on the open domain. -/
theorem state_smooth (U : StateDomain S) :
    ContMDiff S.extendedModel S.model ∞ U.state :=
  contMDiff_snd.comp contMDiff_subtype_val

end StateDomain

/-- An evolution field with unit physical-time component. Its value at an
admitted point belongs to the tangent space at that point, not merely to a total bundle. -/
structure EvolutionField {S : StateManifold} (U : StateDomain S) where
  toFun : (z : U.Point) → TangentSpace S.extendedModel z
  time_component : ∀ z : U.Point,
    mfderiv S.extendedModel 𝓘(ℝ, ℝ) U.time z (toFun z) = (1 : ℝ)

namespace EvolutionField

/-- Continuity of the field across admitted states is an optional regularity property. -/
class IsContinuous {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D) : Prop where
  continuous : Continuous
    (fun z => (⟨z, Γ.toFun z⟩ : TangentBundle S.extendedModel D.Point))

/-- Access the separately supplied continuity certificate. -/
theorem continuous {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    [h : Γ.IsContinuous] : Continuous
      (fun z => (⟨z, Γ.toFun z⟩ : TangentBundle S.extendedModel D.Point)) := h.continuous

/-- C¹ regularity is an additional sufficient hypothesis for local determinism,
not part of an evolution field itself. -/
class IsC1 {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D) : Prop where
  regular : ContMDiff S.extendedModel S.extendedModel.tangent 1
    (fun z => (⟨z, Γ.toFun z⟩ : TangentBundle S.extendedModel D.Point))

/-- Compatibility access to C¹ regularity when it has been supplied separately. -/
theorem regular {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    [h : Γ.IsC1] : ContMDiff S.extendedModel S.extendedModel.tangent 1
      (fun z => (⟨z, Γ.toFun z⟩ : TangentBundle S.extendedModel D.Point)) := h.regular

/-- C¹ field regularity implies ambient continuity. -/
instance isContinuous_of_isC1 {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) [Γ.IsC1] : Γ.IsContinuous := ⟨Γ.regular.continuous⟩

/-- The evolution equation for an admitted C¹ curve. Clock normalization is a
separate condition; no local existence or uniqueness is assumed by this predicate. -/
def SatisfiesEquation {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    {I : TimeInterval}
    (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1) : Prop :=
  ∀ t : I.Point,
    mfderiv 𝓘(ℝ, ℝ) S.extendedModel η t (1 : ℝ) = Γ.toFun (η t)

/-- A classical C¹ local integral curve exists through every admitted point. -/
class HasLocalExistence {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) : Prop where
  exists_curve : ∀ (s₀ : ℝ) (z₀ : D.Point),
    ∃ η : ℝ → D.Point, η s₀ = z₀ ∧ IsMIntegralCurveAt η Γ.toFun s₀ ∧
      ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η s₀

/-- Classical C¹ local integral curves through one state agree near their initial time. -/
class HasLocalUniqueness {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) : Prop where
  eq_near : ∀ {s₀ : ℝ} {η₁ η₂ : ℝ → D.Point},
    IsMIntegralCurveAt η₁ Γ.toFun s₀ → IsMIntegralCurveAt η₂ Γ.toFun s₀ →
    η₁ s₀ = η₂ s₀ →
    ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₁ s₀ →
    ContMDiffAt 𝓘(ℝ, ℝ) S.extendedModel 1 η₂ s₀ → η₁ =ᶠ[nhds s₀] η₂

/-- Local classical existence and uniqueness; continuous dependence is a separate property. -/
class IsLocallyDeterministic {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) : Prop extends HasLocalExistence Γ, HasLocalUniqueness Γ

/-- Compatibility spelling for local existence and uniqueness only.
This does not assert continuous dependence on initial data. -/
abbrev LocallyWellPosed {S : StateManifold} {D : StateDomain S}
    (Γ : EvolutionField D) := Γ.IsLocallyDeterministic

/-- Equality of field values determines a clock-normalized evolution field. -/
@[ext] theorem ext {S : StateManifold} {D : StateDomain S}
    {Γ Δ : EvolutionField D} (h : Γ.toFun = Δ.toFun) : Γ = Δ := by
  cases Γ
  cases Δ
  cases h
  rfl

/-- Internal raw-field solution criterion: the clock and evolution equations.
Use `EvolutionModel.IsMotion` for motions of a certified evolution model. -/
def IsMotion {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    {I : TimeInterval}
    (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1) : Prop :=
  (∀ t : I.Point, D.time (η t) = t.val) ∧ Γ.SatisfiesEquation η

/-- Internal solution type for a raw field, without existence or uniqueness. -/
abbrev Motion {S : StateManifold} {D : StateDomain S} (Γ : EvolutionField D)
    (I : TimeInterval) :=
  {η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1 // Γ.IsMotion η}

namespace Motion

variable {S : StateManifold} {D : StateDomain S} {Γ : EvolutionField D} {I : TimeInterval}

/-- The admitted time–state curve of a raw-field motion. -/
abbrev curve (η : Γ.Motion I) := η.val

/-- The governing equation of a raw-field motion. -/
theorem equation (η : Γ.Motion I) (t : I.Point) :
    mfderiv 𝓘(ℝ, ℝ) S.extendedModel η.curve t (1 : ℝ) = Γ.toFun (η.curve t) :=
  η.property.2 t

/-- The parameter of a raw-field motion is physical time. -/
theorem time_eq (η : Γ.Motion I) (t : I.Point) : D.time (η.curve t) = t.val :=
  η.property.1 t

/-- A bundled raw motion satisfies the trajectory predicate. -/
theorem isMotion (η : Γ.Motion I) : Γ.IsMotion η.curve := η.property

/-- Bundle a raw trajectory satisfying the governing equation. -/
def ofIsMotion (η : ContMDiffMap 𝓘(ℝ, ℝ) S.extendedModel I.Point D.Point 1)
    (h : Γ.IsMotion η) : Γ.Motion I := ⟨η, h⟩

/-- Equality of admitted trajectories determines a raw-field motion. -/
@[ext] theorem ext {η ξ : Γ.Motion I} (h : ∀ t, η.curve t = ξ.curve t) : η = ξ :=
  Subtype.ext (ContMDiffMap.ext h)

end Motion

end EvolutionField

/-- Evolution data on a specified state manifold. This is the shared storage for
all models; additional mechanical hypotheses are recorded separately. -/
structure EvolutionModelOn (S : StateManifold.{u}) where
  domain : StateDomain S
  field : EvolutionField domain
  localExistence : field.HasLocalExistence
  localUniqueness : field.HasLocalUniqueness

/-- A finite-dimensional state manifold with a deterministic clock-normalized law.
Mass, forces, action, and symplectic structure are additional model data. -/
structure EvolutionModel where
  ofData ::
  stateSpace : StateManifold.{u}
  data : EvolutionModelOn stateSpace

namespace EvolutionModel

/-- The admitted domain of the evolution model. -/
abbrev domain (E : EvolutionModel) : StateDomain E.stateSpace := E.data.domain

/-- The clock-normalized evolution field. -/
abbrev field (E : EvolutionModel) : EvolutionField E.domain := E.data.field

/-- Form an evolution model from its state manifold, domain, and field. -/
abbrev mk (S : StateManifold) (D : StateDomain S) (Γ : EvolutionField D)
    [Γ.HasLocalExistence] [Γ.HasLocalUniqueness] : EvolutionModel :=
  ofData S ⟨D, Γ, inferInstance, inferInstance⟩

end EvolutionModel

namespace EvolutionModelOn

/-- Every bundled model supplies its local classical existence certificate. -/
instance hasLocalExistence {S : StateManifold} (E : EvolutionModelOn S) :
    E.field.HasLocalExistence := E.localExistence

/-- Every bundled model supplies its local classical uniqueness certificate. -/
instance hasLocalUniqueness {S : StateManifold} (E : EvolutionModelOn S) :
    E.field.HasLocalUniqueness := E.localUniqueness

/-- Local determinism is part of every evolution model. -/
instance isLocallyDeterministic {S : StateManifold} (E : EvolutionModelOn S) :
    E.field.IsLocallyDeterministic where
  toHasLocalExistence := E.localExistence
  toHasLocalUniqueness := E.localUniqueness

/-- Supply the state manifold to obtain the common bundled evolution model. -/
abbrev toEvolutionModel {S : StateManifold} (E : EvolutionModelOn S) : EvolutionModel :=
  EvolutionModel.ofData S E

@[simp] theorem toEvolutionModel_data {S : StateManifold} (E : EvolutionModelOn S) :
    E.toEvolutionModel.data = E := rfl

end EvolutionModelOn

namespace EvolutionModel

/-- A candidate C¹ admitted trajectory solves the evolution equation at its recorded time. -/
abbrev IsMotion (E : EvolutionModel) {I : TimeInterval}
    (η : ContMDiffMap 𝓘(ℝ, ℝ) E.stateSpace.extendedModel I.Point E.domain.Point 1) : Prop :=
  E.field.IsMotion η

/-- A C¹ admitted state trajectory whose parameter is the recorded physical time. -/
structure Motion (E : EvolutionModel) (I : TimeInterval) where
  curve : ContMDiffMap 𝓘(ℝ, ℝ) E.stateSpace.extendedModel I.Point E.domain.Point 1
  equation : ∀ t : I.Point,
    mfderiv 𝓘(ℝ, ℝ) E.stateSpace.extendedModel curve t (1 : ℝ) =
      E.field.toFun (curve t)
  time_eq : ∀ t : I.Point, E.domain.time (curve t) = t.val

namespace Motion

variable {E : EvolutionModel} {I : TimeInterval}

/-- The admitted time–state history, retaining the physical clock.
This is `curve`; `stateHistory` below forgets the clock. -/
abbrev timeStateHistory (η : E.Motion I) :
    ContMDiffMap 𝓘(ℝ, ℝ) E.stateSpace.extendedModel I.Point E.domain.Point 1 :=
  η.curve

/-- A bundled motion satisfies the unbundled trajectory predicate. -/
theorem isMotion (η : E.Motion I) : E.IsMotion η.curve :=
  ⟨η.time_eq, η.equation⟩

/-- Bundle a trajectory whose time normalization and evolution equation are proved. -/
def ofIsMotion
    (η : ContMDiffMap 𝓘(ℝ, ℝ) E.stateSpace.extendedModel I.Point E.domain.Point 1)
    (h : E.IsMotion η) : E.Motion I :=
  ⟨η, h.2, h.1⟩

/-- Forget the determinism certificates attached to the ambient model. -/
def toFieldMotion (η : E.Motion I) : E.field.Motion I := ⟨η.curve, η.isMotion⟩

/-- A raw-field motion is a motion of any model carrying that field. -/
def ofFieldMotion (η : E.field.Motion I) : E.Motion I :=
  ⟨η.curve, η.equation, η.time_eq⟩

/-- Bundling the same field into a model does not change its classical motions. -/
def fieldEquiv : E.Motion I ≃ E.field.Motion I where
  toFun := toFieldMotion
  invFun := ofFieldMotion
  left_inv η := by cases η; rfl
  right_inv η := by cases η; rfl

/-- The state history obtained by forgetting only the recorded clock. -/
def stateHistory (η : E.Motion I) :
    ContMDiffMap 𝓘(ℝ, ℝ) E.stateSpace.model I.Point E.stateSpace.Carrier 1 :=
  ⟨fun t => E.domain.state (η.curve t),
    (E.domain.state_smooth.of_le (by simp)).comp η.curve.contMDiff⟩

/-- A normalized trajectory is the time lift of its state history. -/
theorem curve_eq_time_state (η : E.Motion I) (t : I.Point) :
    (η.curve t).val = (t.val, η.stateHistory t) := by
  exact Prod.ext (η.time_eq t) rfl

/-- Equality of the admitted trajectories determines an evolution motion. -/
@[ext] theorem ext {η ξ : E.Motion I} (h : ∀ t, η.curve t = ξ.curve t) : η = ξ := by
  have hc : η.curve = ξ.curve := ContMDiffMap.ext h
  cases η
  cases ξ
  cases hc
  rfl

end Motion
end EvolutionModel

end AOCM
