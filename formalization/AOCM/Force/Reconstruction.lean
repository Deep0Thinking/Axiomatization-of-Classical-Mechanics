/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.NewtonEquation

/-!
# Reconstructed force histories
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) (conn : ReferenceConnection Q)
  {I : TimeInterval}

/-- The reconstructed force is defined for every C² history, without a motion premise. -/
def reconstructedForce (γ : ConfigurationHistory Q I) : ForceHistory γ where
  toFun := fun t => g.flat (γ t) (conn.acceleration γ t)
  continuous := (g.regular.continuous.comp γ.contMDiff.continuous).clm_bundle_apply
    (conn.acceleration_continuous γ)

@[simp] theorem reconstructedForce_apply (γ : ConfigurationHistory Q I) (t : I.Point) :
    (g.reconstructedForce conn γ).toFun t = g.flat (γ t) (conn.acceleration γ t) := rfl

theorem reconstructedForce_eq_prescribed_iff {D : EvolutionDomain Q}
    (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) :
    (∀ t, (g.reconstructedForce conn γ.history).toFun t = (F.alongHistory γ).toFun t) ↔
      γ.IsMotion (g.lawOfForce conn F) := (g.isMotion_iff_Newton conn F γ).symm

end AOCM.MassMetric
