/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Real

/-!
# Natural mechanics in Euclidean configuration space

This independent statement is the Euclidean, constant scalar mass, full-domain
specialization of AOCM Theorem 10.30. The potential may depend on time and on
arbitrarily many configuration coordinates. The statement concerns all admitted
histories on every nonempty open time interval, not one selected trajectory.

Stationarity below means zero first variation of the actual action integral;
it is not defined by the Newton or Euler–Lagrange equation. Hamiltonian motions
satisfy the two canonical Hamilton equations for the displayed Hamiltonian.
The reverse statement includes the gain from a C¹ phase history to a C²
configuration history. No assertion about global existence is made.

Only Mathlib is imported. The theorem holes are the independent questions;
`Palomar.Solution` supplies their proofs using AOCM.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace AOCM

/-- A nonempty open real interval; boundedness is not required. -/
structure TimeInterval where
  openSet : TopologicalSpace.Opens ℝ
  nonempty : (openSet : Set ℝ).Nonempty
  ordConnected : Set.OrdConnected (openSet : Set ℝ)

namespace TimeInterval

/-- The points of the interval, with their inherited smooth structure. -/
abbrev Point (I : TimeInterval) := I.openSet

instance (I : TimeInterval) : Nonempty I.Point := I.nonempty.to_subtype

/-- A total extension used only at times belonging to the original interval. -/
def extend (I : TimeInterval) {α : Type*} (f : I.Point → α) (t : ℝ) : α := by
  classical
  exact if h : t ∈ I.openSet then f ⟨t, h⟩ else f (Classical.choice inferInstance)

end TimeInterval

namespace Palomar

/-- Euclidean configuration space of arbitrary finite dimension. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A C² configuration history on the specified open interval. -/
abbrev History (n : ℕ) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) I.Point (Space n) 2

/-- The derivative with respect to the inherited time coordinate. -/
def velocity {n : ℕ} {I : TimeInterval} (γ : History n I) (t : I.Point) : Space n :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) γ t (1 : ℝ)

/-- The second time derivative of a configuration history. -/
def acceleration {n : ℕ} {I : TimeInterval} (γ : History n I) (t : I.Point) : Space n :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) (velocity γ) t (1 : ℝ)

/-- Kinetic energy minus potential energy, with positive mass assumed in the results. -/
def lagrangian {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (t : ℝ) (q v : Space n) : ℝ :=
  (1 / 2 : ℝ) * (m * inner ℝ v v) - U (t, q)

/-- The action integral on a compact time segment. -/
def action {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (a b : ℝ) (q : ℝ → Space n) : ℝ :=
  ∫ t in a..b, lagrangian m U t (q t)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) q t (1 : ℝ))

/-- A fixed-endpoint C² variation on an open neighborhood of a parameter strip. -/
structure Variation {n : ℕ} {I : TimeInterval} (γ : History n I) (a b : ℝ) where
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  toFun : ℝ × ℝ → Space n
  neighborhood : Set (ℝ × ℝ)
  open_neighborhood : IsOpen neighborhood
  strip_subset : Set.Ioo (-epsilon) epsilon ×ˢ Set.Icc a b ⊆ neighborhood
  regular : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space n) 2 toFun neighborhood
  initial : ∀ t ∈ Set.Icc a b, toFun (0, t) = I.extend γ t
  endpoints : ∀ e ∈ Set.Ioo (-epsilon) epsilon,
    toFun (e, a) = I.extend γ a ∧ toFun (e, b) = I.extend γ b

/-- Every fixed-endpoint variation on every compact subinterval has zero first variation. -/
def IsStationary {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (γ : History n I) : Prop :=
  ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I.openSet →
    ∀ V : Variation γ a b,
      deriv (fun e => action m U a b (fun t => V.toFun (e, t))) 0 = 0

/-- Newton's equation in covector form, tested against every displacement vector. -/
def IsNewtonian {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (γ : History n I) : Prop :=
  ∀ t : I.Point, ∀ u : Space n,
    m * inner ℝ (acceleration γ t) u =
      -fderiv ℝ (fun q => U (t.val, q)) (γ t) u

/-- The actual cotangent bundle, with its base point and covector retained. -/
abbrev PhaseSpace (n : ℕ) :=
  Bundle.TotalSpace (Space n →L[ℝ] ℝ)
    (fun q : Space n => TangentSpace 𝓘(ℝ, Space n) q →L[ℝ] ℝ)

/-- A C¹ cotangent history; no C² regularity of its base is assumed. -/
abbrev PhaseHistory (n : ℕ) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) (𝓘(ℝ, Space n).prod 𝓘(ℝ, Space n →L[ℝ] ℝ))
    I.Point (PhaseSpace n) 1

/-- Kinetic energy in momentum coordinates plus the prescribed potential. -/
def hamiltonian {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (z : ℝ × (Space n × (Space n →L[ℝ] ℝ))) : ℝ :=
  (1 / 2 : ℝ) * z.2.2 (m⁻¹ • (InnerProductSpace.toDual ℝ (Space n)).symm z.2.2)
    + U (z.1, z.2.1)

/-- Both canonical Hamilton equations, with the partial derivatives written explicitly. -/
def IsHamiltonian {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (σ : PhaseHistory n I) : Prop :=
  ∀ t : I.Point,
    let y : Space n × (Space n →L[ℝ] ℝ) := ((σ t).proj, (σ t).snd)
    let dy := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n × (Space n →L[ℝ] ℝ))
      (fun s => ((σ s).proj, (show Space n →L[ℝ] ℝ from (σ s).snd))) t (1 : ℝ)
    (∀ p : Space n →L[ℝ] ℝ,
      p dy.1 = fderiv ℝ (hamiltonian m U) (t.val, y) (0, (0, p))) ∧
    (∀ u : Space n,
      dy.2 u = -fderiv ℝ (hamiltonian m U) (t.val, y) (0, (u, 0)))

/-- Newtonian histories are exactly stationary histories, which lift to Hamiltonian motions
by the physical momentum map `p = m ⟪q', ·⟫`. -/
theorem natural_correspondence (n : ℕ) (m : ℝ) (hm : 0 < m)
    (U : ℝ × Space n → ℝ) (hU : ContDiff ℝ ∞ U)
    (I : TimeInterval) (γ : History n I) :
    (IsNewtonian m U γ ↔ IsStationary m U γ) ∧
    (IsStationary m U γ ↔ ∃ σ : PhaseHistory n I,
      (∀ t, σ t = ⟨γ t, m • innerSL ℝ (velocity γ t)⟩) ∧ IsHamiltonian m U σ) := by
  sorry

/-- Every C¹ Hamiltonian motion has exactly one C² configuration history under the inverse
momentum lift. That history satisfies both Newton's equation and stationary action. -/
theorem natural_reconstruction (n : ℕ) (m : ℝ) (hm : 0 < m)
    (U : ℝ × Space n → ℝ) (hU : ContDiff ℝ ∞ U)
    (I : TimeInterval) (σ : PhaseHistory n I) (hσ : IsHamiltonian m U σ) :
    ∃! γ : History n I, IsNewtonian m U γ ∧ IsStationary m U γ ∧
      ∀ t, σ t = ⟨γ t, m • innerSL ℝ (velocity γ t)⟩ := by
  sorry

end Palomar
end AOCM
