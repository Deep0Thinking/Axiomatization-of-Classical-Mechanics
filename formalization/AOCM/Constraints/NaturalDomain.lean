/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Constraints.PotentialDomain

/-!
# Natural reduction and energy on open holonomic domains

Conservative ideal motion is equivalent to stationarity of the reduced natural
Lagrangian. A supplied residual force gives the mechanical-energy balance.
Neither result assumes a potential defined across an excluded configuration.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
-- The induced-force fibers are the same tangent fibers used by the pullback.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n) {B : PotentialDomain C.ambient}
  (U : SmoothPotentialOn B)
  (hne : ∃ x : ℝ × C.configuration.Carrier, (x.1, C.constraint.toFun x.2) ∈ B.openSet)
  (hD : ∀ z : C.domain.Point,
    (C.domain.time z, C.constraint.toFun (C.domain.configuration z)) ∈ B.openSet)

/-- Ideal conservative motion reduces to the natural Lagrangian on the actual open domain. -/
theorem natural_reductionOn
    (hF : ∀ z, C.applied z = -U.configurationDifferential
      (C.domain.time z) (C.constraint.toFun (C.domain.configuration z)))
    {I : TimeInterval} (γ : AdmissibleHistory C.domain I) :
    C.IsIdealMotion γ ↔
      (C.metric.naturalLagrangianOn (C.constraint.pullPotentialOn U hne) hD).IsStationary γ := by
  have hf : C.inducedForce = (C.constraint.pullPotentialOn U hne).conservativeForce hD := by
    apply GeneralizedForceLaw.ext
    funext z
    apply ContinuousLinearMap.ext
    intro w
    change C.applied z (C.constraint.differential (C.domain.configuration z) w) =
      -(C.constraint.pullPotentialOn U hne).configurationDifferential
        (C.domain.time z) (C.domain.configuration z) w
    rw [hF z, C.constraint.pullPotentialOn_differential U hne _ _ (hD z)]
    rfl
  rw [(C.ideal_iff_intrinsic γ).2,
    ← (C.metric.naturalLagrangianOn (C.constraint.pullPotentialOn U hne) hD).dynamics_stationary
      (C.metric.naturalOn_regular (C.constraint.pullPotentialOn U hne) hD) γ,
    C.metric.newton_lagrangeOn, ← hf]
  rfl

/-- A verified potential/residual split packages the existing intrinsic force. -/
def potentialDecompositionOn (R : GeneralizedForceLaw C.domain)
    (hF : ∀ z, C.inducedForce.toFun z =
      -(U.configurationDifferential (C.domain.time z)
        (C.constraint.toFun (C.domain.configuration z))).comp
          (C.constraint.differential (C.domain.configuration z)) + R.toFun z) :
    PotentialDecompositionOn C.inducedForce where
  domain := C.constraint.pullbackBaseDomain B hne
  covers := hD
  potential := (C.constraint.pullPotentialOn U hne).toPotential
  residual := R
  equation z := by
    change C.inducedForce.toFun z =
      -(C.constraint.pullPotentialOn U hne).configurationDifferential
        (C.domain.time z) (C.domain.configuration z) + R.toFun z
    rw [C.constraint.pullPotentialOn_differential U hne _ _ (hD z)]
    exact hF z

omit [Fact (1 ≤ n)] in
/-- Reduced natural energy is ambient kinetic energy evaluated on tangent velocities,
plus the potential's value at the admitted ambient point. -/
theorem natural_reductionOn_energy (z : C.domain.Point) :
    (C.metric.naturalLagrangianOn (C.constraint.pullPotentialOn U hne) hD).energy z =
      (1 / 2 : ℝ) * C.ambientMetric.form (C.constraint.toFun (C.domain.configuration z))
        (C.constraint.differential (C.domain.configuration z) (C.domain.velocity z))
        (C.constraint.differential (C.domain.configuration z) (C.domain.velocity z)) +
      U ⟨(C.domain.time z, C.constraint.toFun (C.domain.configuration z)), hD z⟩ := by
  rw [C.metric.naturalOn_energy]
  change (1 / 2 : ℝ) * C.metric.form _ _ _ +
    (C.constraint.pullPotentialOn U hne).extend
      (C.domain.time z, C.domain.configuration z) = _
  rw [(C.constraint.pullPotentialOn U hne).extend_at
    ⟨(C.domain.time z, C.domain.configuration z), hD z⟩,
    C.constraint.pullPotentialOn_apply, C.constraint.inducedMetric_apply]

/-- The decomposed mechanical energy equals the energy of the same reduced natural Lagrangian. -/
theorem potentialDecompositionOn_energy (R : GeneralizedForceLaw C.domain)
    (hF : ∀ z, C.inducedForce.toFun z =
      -(U.configurationDifferential (C.domain.time z)
        (C.constraint.toFun (C.domain.configuration z))).comp
          (C.constraint.differential (C.domain.configuration z)) + R.toFun z)
    (z : C.domain.Point) :
    (C.potentialDecompositionOn U hne hD R hF).mechanicalEnergy C.metric z =
      (C.metric.naturalLagrangianOn (C.constraint.pullPotentialOn U hne) hD).energy z := by
  rw [C.metric.naturalOn_energy]
  rfl

/-- Mechanical-energy change is explicit ambient time dependence plus residual power. -/
theorem potentialDecompositionOn_balance (R : GeneralizedForceLaw C.domain)
    (hF : ∀ z, C.inducedForce.toFun z =
      -(U.configurationDifferential (C.domain.time z)
        (C.constraint.toFun (C.domain.configuration z))).comp
          (C.constraint.differential (C.domain.configuration z)) + R.toFun z)
    (z : C.domain.Point) :
    C.model.law.observableRate
      ((C.potentialDecompositionOn U hne hD R hF).mechanicalEnergy C.metric) z =
        U.timeDerivative (C.domain.time z) (C.constraint.toFun (C.domain.configuration z)) +
          R.power z := by
  have h := (C.potentialDecompositionOn U hne hD R hF).mechanicalEnergy_balance C.metric
    C.metric.leviCivita C.metric.leviCivita_compatible z
  change C.model.law.observableRate _ z =
    (C.constraint.pullPotentialOn U hne).timeDerivative
      (C.domain.time z) (C.domain.configuration z) + R.power z at h
  rw [h, C.constraint.pullPotentialOn_timeDerivative U hne _ _ (hD z)]

end AOCM.HolonomicNewtonianModel
