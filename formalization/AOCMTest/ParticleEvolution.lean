/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.EvolutionModel
public import AOCM.Particles.Spring

/-!
# Particle evolution contracts

An arbitrary normalized state motion reconstructs exactly one particle history
satisfying the actual component Newton equations. The existing two-particle
spring retains its separate mass coefficients and opposite forces through the
common evolution interface.
-/

@[expose] public section

noncomputable section

-- Match the Cartesian model-space elaboration used by the original particle equations.
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.ParticleEvolution

open AOCM AOCM.Particles

-- The input is an arbitrary state motion; no configuration history or interaction law is assumed.
example {N d : ℕ} (P : Model N d) (I : TimeInterval)
    (η : P.toEvolutionModel.Motion I) :
    ∃! γ : {γ : AdmissibleHistory P.domain I //
      ∀ (t : I.Point) (i : Fin N),
        P.mass i • component N d i (IntervalCoordinates.acceleration γ.history t) =
          P.force i (γ.stateHistory t)},
      ∀ t, η.curve t = γ.val.stateHistory t := by
  let e := P.motionEquiv I
  refine ⟨e.symm η, ?_, ?_⟩
  · intro t
    exact (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.curve t)
      (e.apply_symm_apply η).symm).trans
        (DFunLike.congr_fun (P.motionEquiv_curve (e.symm η)) t)
  · intro γ hγ
    apply e.injective
    apply EvolutionModel.Motion.ext
    intro t
    exact (DFunLike.congr_fun (P.motionEquiv_curve γ) t).trans ((hγ t).symm.trans
      (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.curve t)
        (e.apply_symm_apply η).symm))

-- The spring interface preserves unequal positive masses; no positive stiffness is needed.
example (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {I : TimeInterval} (γ : AdmissibleHistory Spring.domain I) :
    (Spring.mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).toEvolutionModel.IsMotion
        γ.evolutionHistory ↔
      ∀ t, m₁ * Spring.particleAcceleration γ 0 t = k * Spring.historyExtension ℓ γ t ∧
        m₂ * Spring.particleAcceleration γ 1 t = -k * Spring.historyExtension ℓ γ t := by
  let P := Spring.mechanicalModel ℓ m₁ m₂ k hm₁ hm₂
  exact (P.toEvolutionModel_motion_iff_Newton γ).trans
    ((P.newton_second_law γ).symm.trans (Spring.motion_iff ℓ m₁ m₂ k hm₁ hm₂ γ))

end AOCMTest.ParticleEvolution
