/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Lagrangian.ForcedNatural

/-!
# Forced variational reduction on an admitted constraint domain

A verified split of the induced force into a smooth potential and a C¹
residual identifies ideal constrained motion with the forced natural
Euler–Lagrange equations and the Lagrange–d'Alembert principle. The potential
need only be defined on an open base domain covering the admitted states.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- The force split uses the same dependent configuration fibers as Newton's equation.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)
  {B : PotentialDomain C.configuration} (U : SmoothPotentialOn B)
  (hD : B.Covers C.domain) (F : GeneralizedForceLaw C.domain)
  (hF : ∀ z, C.inducedForce.toFun z =
    -U.configurationDifferential (C.domain.time z) (C.domain.configuration z) + F.toFun z)

include hF

/-- The given force split identifies ideal motion with forced natural equations. -/
theorem ideal_iff_forcedEulerLagrange {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔
      (C.metric.naturalLagrangianOn U hD).SatisfiesForcedEulerLagrange F γ := by
  have he : C.inducedForce = U.forceWithResidual hD F := by
    apply GeneralizedForceLaw.ext
    exact funext hF
  rw [(C.ideal_iff_intrinsic γ).2, C.metric.naturalOn_forced_iff_motion U hD F γ]
  change γ.IsMotion (C.metric.lawOfForce C.metric.leviCivita C.inducedForce) ↔ _
  rw [he]
  rfl

/-- Ideal constrained motion satisfies exactly the reduced forced action principle. -/
theorem ideal_iff_lagrangeDAlembert {I : TimeInterval}
    (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔
      (C.metric.naturalLagrangianOn U hD).SatisfiesLagrangeDAlembert F γ :=
  (C.ideal_iff_forcedEulerLagrange U hD F hF γ).trans
    ((C.metric.naturalLagrangianOn U hD).lagrangeDAlembert_iff_forcedEulerLagrange F γ).symm

end AOCM.HolonomicNewtonianModel
