/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Basic
public import AOCM.Geometry.MassMetric
public import AOCM.Kinematics.History

/-!
# Force laws, force histories and Newtonian models

Forces are covectors over the actual configuration,
with regularity in the cotangent Hom bundle. No dynamics is assumed here.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

universe u

/-- A C¹ covector-valued law on the admitted state domain. -/
structure GeneralizedForceLaw {Q : ConfigurationManifold} (D : EvolutionDomain Q) where
  toFun : (z : D.Point) → Q.Covector (D.configuration z)
  regular : ContMDiff Q.evolutionModel Q.cotangentModel 1
    (fun z => (⟨D.configuration z, toFun z⟩ : Q.CotangentBundle))

/-- A continuous covector field along a specified history. -/
structure ForceHistory {Q : ConfigurationManifold} {I : TimeInterval}
    (γ : ConfigurationHistory Q I) where
  toFun : (t : I.Point) → Q.Covector (γ t)
  continuous : Continuous (fun t => (⟨γ t, toFun t⟩ : Q.CotangentBundle))

/-- The configuration, admitted domain, mass metric, connection and force law
of a Newtonian model. Its motions are selected by the Newtonian principle. -/
structure NewtonianModel where
  configuration : ConfigurationManifold.{u}
  domain : EvolutionDomain configuration
  massMetric : MassMetric configuration
  connection : ReferenceConnection configuration
  force : GeneralizedForceLaw domain

namespace GeneralizedForceLaw

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}

/-- Zero is a C¹ force law on every admitted state domain. -/
def zero (D : EvolutionDomain Q) : GeneralizedForceLaw D where
  toFun := fun _ => 0
  regular := (Bundle.contMDiff_zeroSection ℝ (F := Q.CotangentModelSpace) Q.Covector).comp
    (D.configuration_smooth.of_le (by simp))

@[simp] theorem zero_apply (z : D.Point) : (zero D).toFun z = 0 := rfl

/-- Restriction to an admissible history preserves C¹ regularity. -/
theorem alongHistory_contMDiff (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) :
    ContMDiff 𝓘(ℝ, ℝ) Q.cotangentModel 1
      (fun t => (⟨γ.history t, F.toFun (γ.stateHistory t)⟩ : Q.CotangentBundle)) :=
  F.regular.comp γ.stateHistory_contMDiff

/-- A prescribed force law induces a continuous force history by evaluation. -/
def alongHistory (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) : ForceHistory γ.history where
  toFun := fun t => F.toFun (γ.stateHistory t)
  continuous := (F.alongHistory_contMDiff γ).continuous

@[simp] theorem alongHistory_apply (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I)
    (t : I.Point) : (F.alongHistory γ).toFun t = F.toFun (γ.stateHistory t) := rfl

/-- Virtual work is linear in the tangent displacement at the same configuration. -/
theorem work_add (F : GeneralizedForceLaw D) (z : D.Point)
    (v w : Q.Velocity (D.configuration z)) : F.toFun z (v + w) = F.toFun z v + F.toFun z w :=
  map_add (F.toFun z) v w

theorem work_smul (F : GeneralizedForceLaw D) (z : D.Point)
    (c : ℝ) (v : Q.Velocity (D.configuration z)) : F.toFun z (c • v) = c * F.toFun z v :=
  map_smul (F.toFun z) c v

end GeneralizedForceLaw

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) {D : EvolutionDomain Q}

/-- Metric lowering turns a C¹ tangent-vector family into a force law.
The family need not be the covariant acceleration of a second-order field. -/
def forceOfVector (A : (z : D.Point) → Q.Velocity (D.configuration z))
    (hA : ContMDiff Q.evolutionModel Q.model.tangent 1
      (fun z => (⟨D.configuration z, A z⟩ : Q.KinematicState))) : GeneralizedForceLaw D where
  toFun := fun z => g.flat (D.configuration z) (A z)
  regular := ((g.regular.of_le (by simp)).comp
    (D.configuration_smooth.of_le (by simp))).clm_bundle_apply hA

@[simp] theorem forceOfVector_apply
    (A : (z : D.Point) → Q.Velocity (D.configuration z))
    (hA : ContMDiff Q.evolutionModel Q.model.tangent 1
      (fun z => (⟨D.configuration z, A z⟩ : Q.KinematicState))) (z : D.Point) :
    (g.forceOfVector A hA).toFun z = g.flat (D.configuration z) (A z) := rfl

end MassMetric

end AOCM
