/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Gravity.TwoBody
public import AOCM.Applications.Particles.ThreeParticle

/-!
# Component-constructor regression contracts

The concrete three-particle construction is exported by the library. These
contracts retain dissipative sign, independent constraint rank and inverse-distance
force compatibility.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCMTest.ModelConstruction
open AOCM AOCM.ThreeParticleConstruction

/-- General drag is dissipative under exactly the sign hypothesis used by the constructor. -/
example (η : Fin 3 → ℝ) (hη : ∀ i, 0 ≤ η i) (z : domain.Point) :
    (Particles.dragLaw domain η).power z ≤ 0 :=
  Particles.linearDrag_power_nonpos η hη (domain.velocity z)


/-- Repeating a scalar constraint cannot supply a rank-two constraint map. -/
example (A : E →L[ℝ] ℝ) : ¬ Function.Surjective (A.prod A) := by
  intro h
  obtain ⟨v, hv⟩ := h (0, 1)
  have h0 : A v = 0 := congrArg Prod.fst hv
  have h1 : A v = 1 := congrArg Prod.snd hv
  linarith

/-- Reusing the inverse-distance constructor leaves the old two-body force formula intact. -/
example (κ : ℝ) (z : TwoBodyGravity.domain.Point) :
    ((TwoBodyGravity.potential κ).conservativeForce
      TwoBodyGravity.baseDomain.covers_evolutionDomain).toFun z =
        Particles.forceCovector (TwoBodyGravity.forcePair κ
          (TwoBodyGravity.domain.configuration z)) := TwoBodyGravity.conservativeForce_apply κ z

end AOCMTest.ModelConstruction
