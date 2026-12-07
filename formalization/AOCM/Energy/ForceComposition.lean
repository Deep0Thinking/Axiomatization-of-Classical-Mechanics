/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Basic
public import AOCM.Force.Composition

/-!
# Power of assembled force laws

Addition takes place at the same state and in the same cotangent fiber.
-/

@[expose] public section

noncomputable section

namespace AOCM.GeneralizedForceLaw
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- Power is additive for force covectors at the same state. -/
theorem add_power (F G : GeneralizedForceLaw D) (z : D.Point) :
    (F.add G).power z = F.power z + G.power z := rfl

/-- Power of a finite assembled force is the sum of the component powers. -/
theorem sum_power {ι : Type*} (s : Finset ι) (F : ι → GeneralizedForceLaw D) (z : D.Point) :
    (sum s F).power z = ∑ i ∈ s, (F i).power z := _root_.sum_apply _ _ _

end AOCM.GeneralizedForceLaw
