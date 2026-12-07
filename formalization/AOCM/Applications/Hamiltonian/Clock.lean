/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.EvolutionModel

/-!
# A time-dependent Hamiltonian with stationary phase motion

The Hamiltonian equals recorded time; its phase differential vanishes.
Time dependence of the Hamiltonian does not imply motion of the phase point.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.ClockHamiltonian
open AOCM

/-- A time-dependent Hamiltonian with no phase dependence. -/
def clockHamiltonian (Q : ConfigurationManifold) : Hamiltonian (PhaseDomain.full Q) :=
  ⟨fun z => z.val.1, contMDiff_fst.comp contMDiff_subtype_val⟩

-- Time dependence remains in the Hamiltonian, while its phase dynamics is stationary.
theorem clockHamiltonian_stationary_motion (Q : ConfigurationManifold) (I : TimeInterval) (ζ : Q.PhaseSpace) :
    (clockHamiltonian Q).toEvolutionModel.IsMotion
      ((clockHamiltonian Q).liftHistory
        (⟨fun _ => ζ, contMDiff_const⟩ : Hamiltonian.History Q I)
        (fun _ => Set.mem_univ _)) := by
  apply ((clockHamiltonian Q).isMotion_iff_liftHistory _ _).mp
  intro t
  refine ⟨Set.mem_univ _, ?_⟩
  have hd : (clockHamiltonian Q).phaseDifferential ⟨(t.val, ζ), Set.mem_univ _⟩ = 0 := by
    unfold Hamiltonian.phaseDifferential
    have he : (fun ξ => (clockHamiltonian Q).extend (t.val, ξ)) = fun _ => t.val := by
      funext ξ
      simp [Hamiltonian.extend, clockHamiltonian, PhaseDomain.full]
      rfl
    rw [he, mfderiv_const]
    rfl
  change mfderiv 𝓘(ℝ, ℝ) Q.cotangentModel (fun _ : I.Point => ζ) t (1 : ℝ) =
    Canonical.sharp Q ζ ((clockHamiltonian Q).phaseDifferential ⟨(t.val, ζ), Set.mem_univ _⟩)
  simp only [mfderiv_const, hd, map_zero]
  rfl

end AOCM.ClockHamiltonian
