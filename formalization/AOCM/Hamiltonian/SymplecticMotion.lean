/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Motion

/-!
# The native symplectic equation for Hamiltonian motion

`Hamiltonian.SatisfiesSymplecticEquation` states the mechanical law directly:
the canonical form paired with the actual phase-history derivative is the
phase differential of the supplied Hamiltonian. Admission to the original
time–phase domain is part of this predicate. Nondegeneracy proves its
equivalence to the existing solved-field motion equation.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCM.Hamiltonian

variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)

/-- The supplied Hamiltonian determines the unique tangent vector satisfying
the canonical symplectic equation at an admitted phase state. -/
theorem eq_field_iff_symplecticEquation (z : Ω.Point)
    (X : Canonical.Tangent Q z.val.2) :
    X = H.field z ↔
      ∀ w : Canonical.Tangent Q z.val.2,
        Canonical.form Q z.val.2 X w = H.phaseDifferential z w := by
  constructor
  · rintro rfl w
    exact congrArg (fun p => p w)
      (Canonical.form_sharp Q z.val.2 (H.phaseDifferential z))
  · intro h
    apply (Canonical.nondegenerate Q z.val.2).1
    ext w
    exact (h w).trans
      (congrArg (fun p => p w)
        (Canonical.form_sharp Q z.val.2 (H.phaseDifferential z))).symm

/-- An admitted phase history satisfies the native Hamiltonian law when the
canonical form applied to its actual tangent derivative equals the phase
differential of the Hamiltonian on every test tangent vector. -/
def SatisfiesSymplecticEquation {I : TimeInterval} (σ : History Q I) : Prop :=
  ∀ t : I.Point, ∃ ht : (t.val, σ t) ∈ Ω.openSet,
    ∀ w : Canonical.Tangent Q (σ t),
      Canonical.form Q (σ t)
        (mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel σ t (1 : ℝ)) w =
          H.phaseDifferential ⟨(t.val, σ t), ht⟩ w

/-- Solving the native symplectic equation gives exactly the existing
Hamiltonian motion predicate, with the same history, clock, and domain. -/
theorem isMotion_iff_symplecticEquation {I : TimeInterval} (σ : History Q I) :
    H.IsMotion σ ↔ H.SatisfiesSymplecticEquation σ := by
  constructor
  · intro h t
    obtain ⟨ht, heq⟩ := h t
    exact ⟨ht, (H.eq_field_iff_symplecticEquation ⟨(t.val, σ t), ht⟩ _).mp heq⟩
  · intro h t
    obtain ⟨ht, heq⟩ := h t
    exact ⟨ht, (H.eq_field_iff_symplecticEquation ⟨(t.val, σ t), ht⟩ _).mpr heq⟩

end AOCM.Hamiltonian
