/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Hamiltonian.Position

/-!
# Position-Hamiltonian contracts

The singular momentum Hessian is compatible with a complete, uniquely evolving
Hamiltonian model. These contracts use the intrinsic cotangent construction and
its common evolution interface, rather than a separate coordinate ODE.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.PositionHamiltonian

open AOCM AOCM.PositionHamiltonian

-- The constructed Hamiltonian on the admitted cotangent domain is exactly H=q.
example (z : (PhaseDomain.full Q).Point) :
    hamiltonian z = (show E from z.val.2.proj) 0 :=
  hamiltonian_apply z

-- Its explicit bundled motion keeps position fixed and changes momentum at unit rate.
example (z₀ : model.domain.Point) (t : TimeInterval.all.Point) :
    (Cartesian.chart 1).cotangentChart ((motion z₀).stateHistory t) =
      (z₀.val.2.proj, (show Dual from z₀.val.2.snd) - (t.val - z₀.val.1) • coordinate) :=
  motion_coordinates z₀ t

-- Global determinism and completeness hold despite a zero momentum Hessian and
-- an everywhere noninjective momentum-to-velocity rule extracted from the actual field.
example : model.IsComplete ∧
    (∀ z₀ : model.domain.Point,
      ∃! η : model.Motion TimeInterval.all, η.HasInitialState z₀) ∧
    (∀ (t : ℝ) (q : E) (p : Dual),
      fderiv ℝ (fderiv ℝ (fun r : Dual =>
        hamiltonian.inChart (Cartesian.chart 1) (t, (q, r)))) p = 0) ∧
    (∀ (t : ℝ) (q : E), ¬ Function.Injective (velocityRule t q)) :=
  ⟨complete, existsUnique_global_motion, momentum_hessian_zero, velocityRule_not_injective⟩

-- The generic maximal motion is global; the explicit construction therefore certifies
-- the completeness predicate used elsewhere in the formalization.
example (z₀ : model.domain.Point) {I : TimeInterval} (η : model.Motion I)
    (hη : η.HasInitialState z₀) (hmax : η.IsMaximal) : I = TimeInterval.all :=
  TimeInterval.ext (le_antisymm le_top
    (η.maximal_domain_contains hmax hη (motion z₀) (motion_hasInitialState z₀)))

end AOCMTest.PositionHamiltonian
