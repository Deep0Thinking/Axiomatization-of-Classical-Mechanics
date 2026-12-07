/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.InteractionCalculus
public import AOCM.Lagrangian.PotentialForces
public import AOCM.Models.Cartesian

/-!
# Reusable Cartesian potential constructors

Construct domain potentials from time-independent formulas and assemble springs
and inverse-distance interactions without extending them smoothly through their
singularities. A common domain is supplied together with its coverage proofs.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- The packaged Cartesian carrier and its tangent fibers are the ambient vector space.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Cartesian

variable {n : ℕ} (B : PotentialDomain (configuration n))

local instance : ChartedSpace (Space n) (configuration n).Carrier :=
  inferInstanceAs (ChartedSpace (configuration n).ModelSpace (configuration n).Carrier)

local instance : ChartedSpace (configuration n).ModelSpace (Space n) :=
  inferInstanceAs (ChartedSpace (Space n) (Space n))

/-- A configuration formula smooth at every admitted base point gives a domain potential. -/
def potentialOfConfiguration (f : Space n → ℝ)
    (hf : ∀ x : B.Point, ContDiffAt ℝ ∞ f x.val.2) : SmoothPotentialOn B :=
  SmoothPotentialOn.ofFormula B (fun x => f x.2) (fun x hx =>
    ((hf ⟨x, hx⟩).contMDiffAt.comp x contMDiffAt_snd))

/-- The constructed potential has the actual differential of its input formula. -/
theorem potentialOfConfiguration_differential (f : Space n → ℝ)
    (hf : ∀ x : B.Point, ContDiffAt ℝ ∞ f x.val.2)
    (t : ℝ) (q : Space n) (hx : (t, q) ∈ B.openSet) :
    (potentialOfConfiguration B f hf).configurationDifferential t q = fderiv ℝ f q := by
  erw [(potentialOfConfiguration B f hf).configurationDifferential_eq_mfderiv t q hx]
  have he : (fun r : Space n => (potentialOfConfiguration B f hf).extend (t, r))
      =ᶠ[𝓝 q] f := by
    filter_upwards [(B.openSet.isOpen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hx]
      with r hr
    exact (potentialOfConfiguration B f hf).extend_at ⟨(t, r), hr⟩
  erw [he.mfderiv_eq (I := (configuration n).model) (I' := 𝓘(ℝ, ℝ)), mfderiv_eq_fderiv]
  rfl

/-- A time-independent formula has zero explicit time derivative on its open domain. -/
theorem potentialOfConfiguration_timeDerivative (f : Space n → ℝ)
    (hf : ∀ x : B.Point, ContDiffAt ℝ ∞ f x.val.2)
    (t : ℝ) (q : Space n) (hx : (t, q) ∈ B.openSet) :
    (potentialOfConfiguration B f hf).timeDerivative t q = 0 := by
  have he := SmoothPotentialOn.ofFormula_extend_eventuallyEq B (fun x => f x.2)
    (fun x hx => (hf ⟨x, hx⟩).contMDiffAt.comp x contMDiffAt_snd) hx
  unfold DomainPotential.timeDerivative
  erw [he.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod (configuration n).model) (I' := 𝓘(ℝ, ℝ))]
  have hq := (hf ⟨(t, q), hx⟩).contMDiffAt.mdifferentiableAt (by simp)
  change mfderiv (𝓘(ℝ, ℝ).prod (configuration n).model) 𝓘(ℝ, ℝ)
    (f ∘ Prod.snd) (t, q) (1, 0) = 0
  erw [mfderiv_comp (t, q) hq mdifferentiableAt_snd, mfderiv_snd]
  change (mfderiv (configuration n).model 𝓘(ℝ, ℝ) f q) 0 = 0
  exact map_zero _

/-- A scalar spring restricted to any nonempty open base domain. -/
def scalarSpringPotential (A : Space n →L[ℝ] ℝ) (k a : ℝ) : SmoothPotentialOn B :=
  potentialOfConfiguration B (Interaction.quadratic A k a)
    (fun _ => (Interaction.quadratic_contDiff A k a).contDiffAt)

/-- The scalar spring constructor has the expected restoring-force differential. -/
theorem scalarSpringPotential_differential (A : Space n →L[ℝ] ℝ) (k a t : ℝ)
    (q : Space n) (hx : (t, q) ∈ B.openSet) :
    (scalarSpringPotential B A k a).configurationDifferential t q = (k * (A q - a)) • A :=
  (potentialOfConfiguration_differential B _ _ t q hx).trans
    (Interaction.quadratic_hasFDerivAt A k a q).fderiv

/-- A scalar spring has no explicit time dependence. -/
theorem scalarSpringPotential_timeDerivative (A : Space n →L[ℝ] ℝ) (k a t : ℝ)
    (q : Space n) (hx : (t, q) ∈ B.openSet) :
    (scalarSpringPotential B A k a).timeDerivative t q = 0 :=
  potentialOfConfiguration_timeDerivative B _ _ t q hx

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An inverse-distance interaction on a domain excluding its zero displacement. -/
def inverseDistancePotential (A : Space n →L[ℝ] V) (κ : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) : SmoothPotentialOn B :=
  potentialOfConfiguration B (Interaction.inverseDistance A κ)
    (fun x => Interaction.inverseDistance_contDiffAt A κ (hA x))

/-- A fixed inverse-distance coupling has no explicit time dependence. -/
theorem inverseDistancePotential_timeDerivative (A : Space n →L[ℝ] V) (κ : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) (t : ℝ) (q : Space n)
    (hx : (t, q) ∈ B.openSet) :
    (inverseDistancePotential B A κ hA).timeDerivative t q = 0 :=
  potentialOfConfiguration_timeDerivative B _ _ t q hx

/-- The domain constructor gives the inverse-square interaction covector. -/
theorem inverseDistancePotential_differential (A : Space n →L[ℝ] V) (κ : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) (t : ℝ) (q : Space n)
    (hx : (t, q) ∈ B.openSet) :
    (inverseDistancePotential B A κ hA).configurationDifferential t q =
      (κ / ‖A q‖ ^ 3) • (innerSL ℝ (A q)).comp A := by
  erw [potentialOfConfiguration_differential B _ _ t q hx]
  exact (Interaction.inverseDistance_hasFDerivAt A κ (hA ⟨(t, q), hx⟩)).fderiv

/-- A central spring on a domain excluding zero relative displacement. -/
def centralSpringPotential (A : Space n →L[ℝ] V) (k l : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) : SmoothPotentialOn B :=
  potentialOfConfiguration B (Interaction.centralSpring A k l)
    (fun x => Interaction.centralSpring_contDiffAt A k l (hA x))

/-- A central spring with fixed parameters has no explicit time dependence. -/
theorem centralSpringPotential_timeDerivative (A : Space n →L[ℝ] V) (k l : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) (t : ℝ) (q : Space n)
    (hx : (t, q) ∈ B.openSet) :
    (centralSpringPotential B A k l hA).timeDerivative t q = 0 :=
  potentialOfConfiguration_timeDerivative B _ _ t q hx

/-- The central spring constructor retains its physical differential. -/
theorem centralSpringPotential_differential (A : Space n →L[ℝ] V) (k l : ℝ)
    (hA : ∀ x : B.Point, A x.val.2 ≠ 0) (t : ℝ) (q : Space n)
    (hx : (t, q) ∈ B.openSet) :
    (centralSpringPotential B A k l hA).configurationDifferential t q =
      (k * (1 - l / ‖A q‖)) • (innerSL ℝ (A q)).comp A := by
  erw [potentialOfConfiguration_differential B _ _ t q hx]
  exact (Interaction.centralSpring_hasFDerivAt A k l (hA ⟨(t, q), hx⟩)).fderiv

end AOCM.Cartesian
