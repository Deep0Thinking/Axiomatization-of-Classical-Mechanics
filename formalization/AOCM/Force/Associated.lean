/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Acceleration
public import AOCM.Force.Basic

/-!
# The force family associated with an evolution law

The associated-force construction lowers the covariant acceleration with the supplied mass metric.
The C¹ conclusion is proved. Bijectivity of the force–dynamics correspondence
is a subsequent theorem, not a field of this definition.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) {D : EvolutionDomain Q}

/-- The associated force law, with its C¹ regularity proved from covariant acceleration. -/
def associatedForce (conn : ReferenceConnection Q) (Γ : SecondOrderField D) :
    GeneralizedForceLaw D :=
  g.forceOfVector (conn.lawAcceleration Γ) (conn.lawAcceleration_contMDiff Γ)

@[simp] theorem associatedForce_apply (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    (z : D.Point) : (g.associatedForce conn Γ).toFun z =
      g.flat (D.configuration z) (conn.lawAcceleration Γ z) := rfl

/-- Along a motion, the associated force is the lowered actual covariant acceleration. -/
theorem associatedForce_on_motion (conn : ReferenceConnection Q) (Γ : SecondOrderField D)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion Γ) (t : I.Point) :
    (g.associatedForce conn Γ).toFun (γ.stateHistory t) =
      g.flat (γ.history t) (conn.acceleration γ.history t) := by
  rw [g.associatedForce_apply, conn.lawAcceleration_on_motion Γ γ hγ t]
  rfl

end AOCM.MassMetric
