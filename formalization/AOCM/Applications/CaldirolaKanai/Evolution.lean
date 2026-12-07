/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CaldirolaKanai.Lagrangian
public import AOCM.Lagrangian.Model

/-!
# Evolution of the Caldirola–Kanai model

The supplied Lagrangian and its proved regularity construct deterministic
evolution with exactly the damped oscillator equation.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.VariationalExamples.CaldirolaKanai


/-- Supplied oscillator data, with no equation of motion stored in the model. -/
def oscillatorModel (m k β : ℝ) : LagrangianModel where
  configuration := Cartesian.configuration 1
  domain := Cartesian.domain 1
  lagrangian := lagrangian m k β

theorem oscillatorModel_regular (m k β : ℝ) (hm : 0 < m) : (oscillatorModel m k β).IsRegular :=
  regular m k β hm

-- The derived common evolution has the damped oscillator equation, in both directions.
set_option backward.isDefEq.respectTransparency false in
theorem oscillatorModel_evolution_iff (m k β : ℝ) (hm : 0 < m) {I : TimeInterval}
    (γ : AdmissibleHistory (Cartesian.domain 1) I) :
    ((oscillatorModel m k β).toEvolutionModel (regular m k β hm)).IsMotion
        γ.evolutionHistory ↔
      ∀ t, m * (show Cartesian.Space 1 from IntervalCoordinates.acceleration γ.history t) 0 +
        m * β * (show Cartesian.Space 1 from γ.history.velocity t) 0 +
        k * (show Cartesian.Space 1 from γ.history t) 0 = 0 :=
  ((oscillatorModel m k β).toEvolutionModel_motion_iff_stationary
    (regular m k β hm) γ).trans (stationary m k β γ)

end AOCM.VariationalExamples.CaldirolaKanai
