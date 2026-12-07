/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Basic
public import AOCM.Models.Cartesian

/-!
# Cartesian phase charts and Hamiltonians

The original Cartesian cotangent-chart identities are shared by the damping
obstruction and variational examples. A smooth scalar phase formula defines
an actual Hamiltonian on the full phase domain.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Cartesian


/-- The induced Cartesian cotangent chart records the actual position and covector. -/
theorem cotangentChart_apply (n : ℕ) (ζ : (configuration n).PhaseSpace) :
    (chart n).cotangentChart ζ = (ζ.proj, ζ.snd) := by
  rw [(chart n).cotangentChart_spec.1]
  change (ζ.proj, ζ.snd.comp (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (id : Space n → Space n) ζ.proj)) = _
  rw [mfderiv_id]
  rfl

/-- Every model phase vector belongs to the Cartesian cotangent chart target. -/
theorem cotangentChart_target (n : ℕ) : (chart n).cotangentChart.target = Set.univ := by
  rw [(chart n).cotangentChart_spec.2.2.1]
  change (Set.univ : Set (Space n)) ×ˢ Set.univ = Set.univ
  simp

/-- The Cartesian inverse cotangent chart reconstructs the pair in the actual bundle. -/
theorem cotangentChart_symm_apply (n : ℕ) (y : (configuration n).PhaseModelSpace) :
    (chart n).cotangentChart.symm y = ⟨y.1, y.2⟩ := by
  have hs : (⟨y.1, y.2⟩ : (configuration n).PhaseSpace) ∈ (chart n).cotangentChart.source := by
    rw [(chart n).cotangentChart_spec.2.1]
    exact Set.mem_univ _
  have h := (chart n).cotangentChart.left_inv hs
  rw [cotangentChart_apply] at h
  exact h

variable {n : ℕ}

theorem cotangentChart_smooth :
    ContMDiff (configuration n).cotangentModel 𝓘(ℝ, (configuration n).PhaseModelSpace) ∞
      (chart n).cotangentChart := by
  intro ζ
  apply (chart n).cotangentChart_contMDiffAt
  rw [(chart n).cotangentChart_spec.2.1]
  exact Set.mem_univ _

theorem mem_cotangentChart_target (y : (configuration n).PhaseModelSpace) :
    y ∈ (chart n).cotangentChart.target := by
  rw [(chart n).cotangentChart_spec.2.2.1]
  exact ⟨Set.mem_univ _, Set.mem_univ _⟩

theorem cotangentChart_apply_symm (y : (configuration n).PhaseModelSpace) :
    (chart n).cotangentChart ((chart n).cotangentChart.symm y) = y :=
  (chart n).cotangentChart.right_inv (mem_cotangentChart_target y)

/-- Smooth full-domain Hamiltonians from their ordinary Cartesian phase formulas. -/
def hamiltonian (f : ℝ × (configuration n).PhaseModelSpace → ℝ) (hf : ContDiff ℝ ∞ f) :
    Hamiltonian (PhaseDomain.full (configuration n)) :=
  ⟨fun z => f (z.val.1, (chart n).cotangentChart z.val.2),
    hf.contMDiff.comp ((contMDiff_fst.comp contMDiff_subtype_val).prodMk_space
      (cotangentChart_smooth.comp (contMDiff_snd.comp contMDiff_subtype_val)))⟩

theorem hamiltonian_inChart (f : ℝ × (configuration n).PhaseModelSpace → ℝ)
    (hf : ContDiff ℝ ∞ f) : (hamiltonian f hf).inChart (chart n) = f := by
  funext y
  unfold Hamiltonian.inChart Hamiltonian.extend
  rw [dite_eq_left (show (y.1,(chart n).cotangentChart.symm y.2) ∈
    (PhaseDomain.full (configuration n)).openSet from Set.mem_univ _)]
  change f (y.1, (chart n).cotangentChart ((chart n).cotangentChart.symm y.2)) = f y
  rw [cotangentChart_apply_symm]

end AOCM.Cartesian
