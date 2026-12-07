/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Associated
public import AOCM.Force.Construction
public import AOCM.Force.IndexRaising

/-!
# Force–dynamics correspondence

The inverse is constructed for a prescribed C¹ force on the admitted domain.
Smoothness, chart agreement and uniqueness are consequences of earlier proofs.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

@[ext] theorem GeneralizedForceLaw.ext {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    {F G : GeneralizedForceLaw D} (h : F.toFun = G.toFun) : F = G := by
  cases F
  cases G
  cases h
  rfl

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) (conn : ReferenceConnection Q)
  {D : EvolutionDomain Q}

/-- With metric and connection fixed, the associated force identifies the law. -/
theorem associatedForce_injective : Function.Injective (g.associatedForce (D := D) conn) := by
  intro Γ Δ h
  apply conn.lawAcceleration_injective
  funext z
  apply g.flat_injective (D.configuration z)
  exact congrArg (fun F : GeneralizedForceLaw D => F.toFun z) h

/-- The constructed law has covariant acceleration g-sharp F. -/
def lawOfForce (F : GeneralizedForceLaw D) : SecondOrderField D :=
  conn.lawFromVector (fun z => g.sharp (D.configuration z) (F.toFun z)) (g.sharp_force_contMDiff F)

theorem lawOfForce_acceleration (F : GeneralizedForceLaw D) (z : D.Point) :
    conn.lawAcceleration (g.lawOfForce conn F) z = g.sharp (D.configuration z) (F.toFun z) :=
  conn.lawFromVector_acceleration _ _ z

set_option backward.isDefEq.respectTransparency false in
/-- The inverse construction has the paper's coordinate acceleration on the exact chart image. -/
theorem lawOfForce_coordinate_equation (F : GeneralizedForceLaw D) (φ : ConfigurationChart Q)
    (w : φ.coordinateDomain (D := D)) (k : Fin Q.dim) :
    (φ.acceleration (g.lawOfForce conn F) w) k =
      (show Q.ModelSpace from mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ.chart
        (D.configuration ((φ.stateChart D).symm w))
        (g.sharp (D.configuration ((φ.stateChart D).symm w))
          (F.toFun ((φ.stateChart D).symm w)))) k -
        ∑ i, ∑ j, φ.connectionCoefficient conn i j k w.val.2.1 * w.val.2.2 i * w.val.2.2 j := by
  have h := conn.lawAcceleration_coordinate_components (g.lawOfForce conn F) φ w k
  rw [g.lawOfForce_acceleration] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem associatedForce_lawOfForce (F : GeneralizedForceLaw D) :
    g.associatedForce conn (g.lawOfForce conn F) = F := by
  apply GeneralizedForceLaw.ext
  funext z
  rw [g.associatedForce_apply, g.lawOfForce_acceleration, g.flat_sharp]

/-- The paper's actual associated-force map is bijective. -/
theorem associatedForce_bijective : Function.Bijective (g.associatedForce (D := D) conn) :=
  ⟨g.associatedForce_injective conn, fun F => ⟨g.lawOfForce conn F, g.associatedForce_lawOfForce conn F⟩⟩

theorem lawOfForce_associatedForce (Γ : SecondOrderField D) :
    g.lawOfForce conn (g.associatedForce conn Γ) = Γ :=
  g.associatedForce_injective conn (g.associatedForce_lawOfForce conn _)

/-- Uniqueness of the Newtonian field is proved from the force–dynamics correspondence. -/
theorem existsUnique_lawOfForce (F : GeneralizedForceLaw D) :
    ∃! Γ : SecondOrderField D, g.associatedForce conn Γ = F := by
  refine ⟨g.lawOfForce conn F, g.associatedForce_lawOfForce conn F, ?_⟩
  intro Γ hΓ
  exact g.associatedForce_injective conn (hΓ.trans (g.associatedForce_lawOfForce conn F).symm)

end MassMetric

namespace NewtonianModel

/-- Compatibility packaging of the constructed evolution and its second-order certificate. -/
def model (P : NewtonianModel) : MechanicalModel :=
  MechanicalModel.mk P.configuration P.domain (P.massMetric.lawOfForce P.connection P.force)

theorem model_associatedForce (P : NewtonianModel) :
    P.massMetric.associatedForce P.connection P.model.law = P.force :=
  P.massMetric.associatedForce_lawOfForce P.connection P.force

end NewtonianModel

end AOCM
