/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.PotentialDomain

/-!
# Constructing and combining potentials on a common open domain

A formula is required to be smooth only at admitted base points. Finite sums
use that same domain; its nonemptiness is supplied independently, so combining
interaction domains never silently assumes that their intersection is nonempty.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Tangent spaces of product models use their canonical product identification.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.SmoothPotentialOn

variable {Q : ConfigurationManifold} (B : PotentialDomain Q)

/-- Restrict a formula which is smooth at every point of the declared open domain. -/
def ofFormula (f : ℝ × Q.Carrier → ℝ)
    (hf : ∀ x ∈ B.openSet, ContMDiffAt (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) ∞ f x) :
    SmoothPotentialOn B :=
  ⟨fun x => f x.val, fun x => contMDiffAt_subtype_iff.mpr (hf x.val x.property)⟩

/-- The constructor retains the input formula at every admitted point. -/
@[simp] theorem ofFormula_apply (f : ℝ × Q.Carrier → ℝ)
    (hf : ∀ x ∈ B.openSet, ContMDiffAt (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) ∞ f x)
    (x : B.Point) : ofFormula B f hf x = f x.val := rfl

/-- The derivative representative agrees locally with the supplied formula. -/
theorem ofFormula_extend_eventuallyEq (f : ℝ × Q.Carrier → ℝ)
    (hf : ∀ x ∈ B.openSet, ContMDiffAt (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) ∞ f x)
    {x : ℝ × Q.Carrier} (hx : x ∈ B.openSet) :
    (ofFormula B f hf).extend =ᶠ[𝓝 x] f := by
  filter_upwards [B.openSet.isOpen.mem_nhds hx] with y hy
  exact (ofFormula B f hf).extend_at ⟨y, hy⟩

variable {B}

/-- Add two smooth potentials on their common admitted domain. -/
def add (U V : SmoothPotentialOn B) : SmoothPotentialOn B :=
  ⟨fun x => U x + V x, U.contMDiff.add V.contMDiff⟩

/-- Assemble finitely many interactions already restricted to a common domain. -/
def sum {ι : Type} (s : Finset ι) (U : ι → SmoothPotentialOn B) : SmoothPotentialOn B :=
  ⟨fun x => ∑ i ∈ s, U i x, ContMDiff.sum (fun i _ => (U i).contMDiff)⟩

@[simp] theorem sum_apply {ι : Type} (s : Finset ι) (U : ι → SmoothPotentialOn B)
    (x : B.Point) : sum s U x = ∑ i ∈ s, U i x := rfl

/-- The total representatives of finite sums agree, also outside the domain. -/
theorem sum_extend {ι : Type} (s : Finset ι) (U : ι → SmoothPotentialOn B) :
    (sum s U).extend = fun x => ∑ i ∈ s, (U i).extend x := by
  classical
  funext x
  by_cases hx : x ∈ B.openSet <;> simp [DomainPotential.extend, hx, sum]

/-- Differentiation of an assembled potential adds its interaction covectors. -/
theorem sum_configurationDifferential {ι : Type} (s : Finset ι)
    (U : ι → SmoothPotentialOn B) (t : ℝ) (q : Q.Carrier) (hx : (t, q) ∈ B.openSet) :
    (sum s U).configurationDifferential t q =
      ∑ i ∈ s, (U i).configurationDifferential t q := by
  unfold DomainPotential.configurationDifferential
  rw [sum_extend]
  have h := (HasMFDerivAt.sum (I := 𝓘(ℝ, ℝ).prod Q.model) (E' := ℝ)
    (z := (t, q)) (f := fun i => (U i).extend) (t := s) (fun i _ =>
    (((U i).extend_contMDiffAt ⟨(t, q), hx⟩).mdifferentiableAt
      (by simp)).hasMFDerivAt)).mfderiv
  have he : (∑ i ∈ s, (U i).extend) = (fun x => ∑ i ∈ s, (U i).extend x) := by
    funext x
    exact Finset.sum_apply _ _ _
  rw [he] at h
  erw [h]
  ext w
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Explicit time derivatives add on the admitted domain. -/
theorem sum_timeDerivative {ι : Type} (s : Finset ι) (U : ι → SmoothPotentialOn B)
    (t : ℝ) (q : Q.Carrier) (hx : (t, q) ∈ B.openSet) :
    (sum s U).timeDerivative t q = ∑ i ∈ s, (U i).timeDerivative t q := by
  unfold DomainPotential.timeDerivative
  rw [sum_extend]
  have h := (HasMFDerivAt.sum (I := 𝓘(ℝ, ℝ).prod Q.model) (E' := ℝ)
    (z := (t, q)) (f := fun i => (U i).extend) (t := s) (fun i _ =>
    (((U i).extend_contMDiffAt ⟨(t, q), hx⟩).mdifferentiableAt
      (by simp)).hasMFDerivAt)).mfderiv
  have he : (∑ i ∈ s, (U i).extend) = (fun x => ∑ i ∈ s, (U i).extend x) := by
    funext x
    exact Finset.sum_apply _ _ _
  rw [he] at h
  erw [h]
  exact _root_.sum_apply _ _ _

end AOCM.SmoothPotentialOn
