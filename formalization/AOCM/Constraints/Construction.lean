/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.RegularLevel
public import AOCM.Constraints.Tangent
public import AOCM.Energy.PotentialDomain

/-!
# Assembling holonomic models from ambient data

The constructors use the existing configuration, equation and model
structures. Rank is required for the combined equation map, and an admitted
initial state requires both the position and velocity constraints. No claim
that individually regular constraints remain independent is made.

## Usage and hypotheses

Supply a fixed smooth embedding `i : HolonomicConstraint Q M`.
Alternatively, prove surjectivity of the combined derivative on a nonempty
zero level and use `exists_regular_constraint` to construct the manifold,
embedding and constraint equations. Duplicate equations need not be independent.

For a potential `U : SmoothPotentialOn B`, supply a witness that the constraint
meets `B`. Then:

- `i.pullbackBaseDomain B hne` admits exactly the pairs whose embedded values
  lie in `B`.
- `i.pullPotentialOn U hne` restricts the potential and proves its configuration
  and time derivative formulas. The time formula uses the fixed embedding.
- `modelOfAmbient` constructs the holonomic model.
- `exists_admittedState` lifts initial data satisfying the constraint,
  its tangent equation and domain membership.

For a holonomic model `C`, `natural_reductionOn` identifies ideal motion
with stationarity of the reduced natural action when the applied force is
the potential force. `natural_reductionOn_energy` identifies the energy.
A proved residual split `potentialDecompositionOn` gives
`potentialDecompositionOn_balance`: `dE/dt = ∂t U + R(v)`.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- Package a regular nonempty zero level with its actual constraint equations. -/
theorem exists_regular_constraint (M : ConfigurationManifold) (k : ℕ)
    (hk : 0 < k) (hkm : k ≤ M.dim)
    (f : ContMDiffMap M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      M.Carrier (EuclideanSpace ℝ (Fin k)) ∞)
    (hne : {x | f x = 0}.Nonempty)
    (hreg : ∀ x, f x = 0 →
      Function.Surjective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f x)) :
    ∃ (Q : ConfigurationManifold) (i : HolonomicConstraint Q M)
      (c : ConstraintEquations i k), Q.dim = M.dim - k ∧ c.function = f := by
  obtain ⟨Q, i, hdim, him⟩ := exists_regular_level_embedding M k hkm f hne hreg
  exact ⟨Q, i, ⟨hk, hkm, f, hreg, him⟩, hdim, rfl⟩

namespace HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

/-- Admit exactly the constrained base points lying in a supplied ambient base domain.
The witness ensures that this intersection is nonempty. -/
def pullbackBaseDomain (B : PotentialDomain M)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet) : PotentialDomain Q where
  openSet := ⟨{x | (x.1, i.toFun x.2) ∈ B.openSet}, B.openSet.isOpen.preimage
    (continuous_fst.prodMk (i.embedding.contMDiff.continuous.comp continuous_snd))⟩
  nonempty := hne

/-- Embed admitted states in a specified ambient state domain, with a membership proof. -/
def admittedStateMap (D : EvolutionDomain Q) (A : EvolutionDomain M)
    (h : ∀ z : D.Point, i.stateMap z.val ∈ A.openSet) (z : D.Point) : A.Point :=
  ⟨i.stateMap z.val, h z⟩

/-- The admitted state map uses the actual tangent map of the embedding. -/
theorem admittedStateMap_smooth (D : EvolutionDomain Q) (A : EvolutionDomain M)
    (h : ∀ z : D.Point, i.stateMap z.val ∈ A.openSet) :
    ContMDiff Q.evolutionModel M.evolutionModel ∞ (i.admittedStateMap D A h) := by
  apply (ContMDiff.subtypeVal_comp_iff A.openSet _).mp
  exact D.time_smooth.prodMk
    ((i.embedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp D.velocity_smooth)

/-- Build an existing holonomic model from an independently supplied Cⁿ ambient force. -/
def modelOfAmbient {n : ℕ∞} (g : MassMetric M) (D : EvolutionDomain Q) (A : EvolutionDomain M)
    (h : ∀ z : D.Point, i.stateMap z.val ∈ A.openSet)
    (F : (z : A.Point) → M.Covector (A.configuration z))
    (hF : ContMDiff M.evolutionModel M.cotangentModel n
      (fun z => (⟨A.configuration z, F z⟩ : M.CotangentBundle))) : HolonomicNewtonianModel n where
  ambient := M
  ambientMetric := g
  configuration := Q
  constraint := i
  domain := D
  applied z := F (i.admittedStateMap D A h z)
  regular := hF.comp ((i.admittedStateMap_smooth D A h).of_le
    (WithTop.coe_le_coe.mpr le_top))

/-- Applied virtual work is obtained by evaluating the supplied ambient force. -/
theorem modelOfAmbient_applied {n : ℕ∞} (g : MassMetric M) (D : EvolutionDomain Q)
    (A : EvolutionDomain M) (h : ∀ z : D.Point, i.stateMap z.val ∈ A.openSet)
    (F : (z : A.Point) → M.Covector (A.configuration z))
    (hF : ContMDiff M.evolutionModel M.cotangentModel n
      (fun z => (⟨A.configuration z, F z⟩ : M.CotangentBundle))) (z : D.Point) :
    (i.modelOfAmbient g D A h F hF).applied z =
      F (i.admittedStateMap D A h z) := rfl

end HolonomicConstraint

namespace ConstraintEquations
variable {Q M : ConfigurationManifold} {i : HolonomicConstraint Q M} {k : ℕ}
  (f : ConstraintEquations i k)

/-- Compatible ambient position and velocity data lift to an actual constrained state. -/
theorem exists_liftedState (t : ℝ) (x : M.Carrier) (u : M.Velocity x)
    (hx : f.function x = 0)
    (hu : mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function x u = 0) :
    ∃ z : Q.EvolutionSpace, i.stateMap z = M.state t x u := by
  have hx' : x ∈ Set.range i.toFun := by rw [f.realizes]; exact hx
  obtain ⟨q, rfl⟩ := hx'
  have hk : u ∈ LinearMap.ker (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      f.function (i.toFun q)).toLinearMap := hu
  rw [← f.tangent_eq_kernel q] at hk
  obtain ⟨v, hv⟩ := hk
  refine ⟨Q.state t q v, ?_⟩
  change M.state t (i.toFun q) (i.differential q v) = _
  exact congrArg (M.state t (i.toFun q)) hv

/-- Compatible ambient data in a covering base domain give an admitted constrained state. -/
theorem exists_admittedState (B : PotentialDomain M)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (x : M.Carrier) (u : M.Velocity x)
    (hx : f.function x = 0) (hB : (t, x) ∈ B.openSet)
    (hu : mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) f.function x u = 0) :
    ∃ z : (i.pullbackBaseDomain B hne).evolutionDomain.Point,
      i.stateMap z.val = M.state t x u := by
  obtain ⟨z, hz⟩ := f.exists_liftedState t x u hx hu
  have hp := congrArg (fun s : M.EvolutionSpace => (s.1, s.2.proj)) hz
  refine ⟨⟨z, ?_⟩, hz⟩
  change (z.1, i.toFun z.2.proj) ∈ B.openSet
  change (z.1, i.toFun z.2.proj) = (t, x) at hp
  rw [hp]
  exact hB

end ConstraintEquations
end AOCM
