/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.History
public import AOCM.Kinematics.TimeInterval
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Tactic.NormNum

/-!
# Scalar differentiation on time intervals and admitted states

These are ordinary manifold differentials and their product and sum rules.
They require neither a reference connection nor a Newtonian model.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

variable {I : TimeInterval}

namespace TimeInterval

/-- Scalar differentiation on the original open time interval. -/
def scalarDeriv (f : I.Point → ℝ) (t : I.Point) : ℝ :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t (1 : ℝ)

theorem scalarDeriv_congr {f g : I.Point → ℝ} {t : I.Point}
    (h : f =ᶠ[𝓝 t] g) : scalarDeriv f t = scalarDeriv g t :=
  congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.mfderiv_eq

theorem scalarDeriv_add {f g : I.Point → ℝ} {t : I.Point}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) :
    scalarDeriv (f + g) t = scalarDeriv f t + scalarDeriv g t := by
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mvfderiv_add hf hg)

theorem scalarDeriv_mul {f g : I.Point → ℝ} {t : I.Point}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) :
    scalarDeriv (f * g) t = f t * scalarDeriv g t + scalarDeriv f t * g t := by
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mvfderiv_mul hf hg)
  change scalarDeriv (f * g) t = f t * scalarDeriv g t + g t * scalarDeriv f t at h
  simpa only [mul_comm (g t)] using h

theorem scalar_sum_mdifferentiableAt {ι : Type*} (s : Finset ι) (f : ι → I.Point → ℝ)
    (t : I.Point) (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f i) t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∑ i ∈ s, f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : I.Point => (0 : ℝ)) t
    exact mdifferentiableAt_const
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem scalarDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → I.Point → ℝ) (t : I.Point)
    (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f i) t) :
    scalarDeriv (∑ i ∈ s, f i) t = ∑ i ∈ s, scalarDeriv (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : I.Point => (0 : ℝ)) t (1 : ℝ) = 0
    rw [mfderiv_const]
    rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∑ j ∈ s, f j) t :=
      scalar_sum_mdifferentiableAt s f t (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [scalarDeriv_add (hf i (Finset.mem_insert_self ..)) hs,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem scalarDeriv_zero_iff_constant (f : I.Point → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f) :
    (∀ t, scalarDeriv f t = 0) ↔ ∀ s t, f s = f t := by
  constructor
  · intro hd s t
    have hreg (x : I.Point) : DifferentiableAt ℝ (I.extend f) x :=
      (((I.contMDiffAt_extend_iff f x).mpr (hf x)).contDiffAt).differentiableAt (by norm_num)
    have hder (x : I.Point) : deriv (I.extend f) x = scalarDeriv f x := by
      unfold scalarDeriv
      rw [← I.mfderiv_extend f x (hf x), mfderiv_eq_fderiv]
      rfl
    have h := I.openSet.isOpen.is_const_of_deriv_eq_zero I.ordConnected.isPreconnected
      (fun x hx => (hreg ⟨x, hx⟩).differentiableWithinAt)
      (fun x hx => (hder ⟨x, hx⟩).trans (hd ⟨x, hx⟩)) s.property t.property
    simpa only [I.extend_apply] using h
  · intro hc t
    have he : f = fun _ => f t := funext (fun s => hc s t)
    rw [he]
    simp [scalarDeriv, mfderiv_const]

end TimeInterval

namespace EvolutionDomain

variable {Q : ConfigurationManifold} (D : EvolutionDomain Q)

def scalarRate (f : D.Point → ℝ) (z : D.Point) (w : TangentSpace Q.evolutionModel z) : ℝ :=
  mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) f z w

theorem scalarRate_congr {f g : D.Point → ℝ} {z : D.Point} (w : TangentSpace Q.evolutionModel z)
    (h : f =ᶠ[𝓝 z] g) : D.scalarRate f z w = D.scalarRate g z w :=
  congrArg (fun L : TangentSpace Q.evolutionModel z →L[ℝ] ℝ => L w) h.mfderiv_eq

theorem scalarRate_mul {f g : D.Point → ℝ} {z : D.Point} (w : TangentSpace Q.evolutionModel z)
    (hf : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) f z)
    (hg : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) g z) :
    D.scalarRate (f * g) z w = f z * D.scalarRate g z w + D.scalarRate f z w * g z := by
  have h := congrArg (fun L : TangentSpace Q.evolutionModel z →L[ℝ] ℝ => L w) (mvfderiv_mul hf hg)
  change D.scalarRate (f * g) z w = f z * D.scalarRate g z w + g z * D.scalarRate f z w at h
  simpa only [mul_comm (g z)] using h

theorem scalarRate_add {f g : D.Point → ℝ} {z : D.Point} (w : TangentSpace Q.evolutionModel z)
    (hf : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) f z)
    (hg : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) g z) :
    D.scalarRate (f + g) z w = D.scalarRate f z w + D.scalarRate g z w := by
  exact congrArg (fun L : TangentSpace Q.evolutionModel z →L[ℝ] ℝ => L w) (mvfderiv_add hf hg)

theorem scalarRate_sum {ι : Type} (s : Finset ι) (f : ι → D.Point → ℝ) (z : D.Point)
    (w : TangentSpace Q.evolutionModel z)
    (hf : ∀ i ∈ s, MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (f i) z) :
    D.scalarRate (∑ i ∈ s, f i) z w = ∑ i ∈ s, D.scalarRate (f i) z w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) (fun _ : D.Point => (0 : ℝ)) z w = 0
    rw [mfderiv_const]
    rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : MDifferentiableAt Q.evolutionModel 𝓘(ℝ, ℝ) (∑ j ∈ s, f j) z :=
      MDifferentiableAt.sum (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [D.scalarRate_add w (hf i (Finset.mem_insert_self ..)) hs,
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

end EvolutionDomain

end AOCM
