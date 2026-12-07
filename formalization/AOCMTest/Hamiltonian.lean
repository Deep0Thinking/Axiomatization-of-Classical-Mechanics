/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Motion

/-!
# Hamiltonian interface checks

Exercise the focused import without the library umbrella, forces, Lagrangians
or application models. These checks preserve generic configuration universes,
open phase domains and the actual tangent-fiber equation.
-/

@[expose] public section

open scoped Manifold ContDiff
open AOCM

noncomputable section

example (Q : ConfigurationManifold.{1}) (ζ : Q.PhaseSpace) : Q.Carrier :=
  Q.phaseProjection ζ

example (Q : ConfigurationManifold) (ζ : Q.PhaseSpace) (p : Canonical.Covector Q ζ) :
    Canonical.form Q ζ (Canonical.sharp Q ζ p) = p :=
  Canonical.form_sharp Q ζ p

example (Q : ConfigurationManifold) (O : TopologicalSpace.Opens Q.PhaseSpace)
    (h : ContMDiffMap Q.cotangentModel 𝓘(ℝ, ℝ) O ℝ ∞) (ζ : O)
    (w : Canonical.Tangent Q ζ.val) :
    Canonical.form Q ζ.val (Canonical.field Q O h ζ) w =
      mfderiv Q.cotangentModel 𝓘(ℝ, ℝ) h ζ w :=
  Canonical.field_characterization Q O h ζ w

example (Q : ConfigurationManifold.{1}) (Ω : PhaseDomain Q)
    (H : Hamiltonian Ω) (z : Ω.Point) : Canonical.Tangent Q z.val.2 := H.field z

example {Q : ConfigurationManifold} {Ω : PhaseDomain Q}
    (H : Hamiltonian Ω) (I : TimeInterval) (σ : Hamiltonian.History Q I) : Prop :=
  H.IsMotion σ
