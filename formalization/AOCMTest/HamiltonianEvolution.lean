module

public import AOCM.Evolution.MaximalMotion
public import AOCM.Hamiltonian.EvolutionModel

/-!
# Hamiltonian evolution contracts

The common evolution interface recovers exactly one Hamiltonian phase history
and provides maximal phase motions through admitted states. It applies to a
genuinely time-dependent Hamiltonian without assuming conservation of its value,
a Legendre correspondence, or a second-order interpretation.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.HamiltonianEvolution

open AOCM

-- The field construction is unique under its phase equation and bundled unit clock.
-- The input is an arbitrary smooth Hamiltonian, with no momentum-Hessian assumption.
example {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω) :
    ∃! Γ : EvolutionField Ω.toStateDomain,
      ContMDiff Q.extendedPhaseModel Q.extendedPhaseModel.tangent ∞
        (fun z : Ω.Point => (⟨z, Γ.toFun z⟩ : TangentBundle Q.extendedPhaseModel Ω.Point)) ∧
      ∀ z : Ω.Point,
        mfderiv Q.extendedPhaseModel Q.cotangentModel (fun w : Ω.Point => w.val.2) z
          (Γ.toFun z) = H.field z :=
  H.existsUnique_evolutionField

-- The bundled interface reconstructs the actual admitted phase history uniquely.
example (P : CotangentHamiltonianModel) (I : TimeInterval)
    (η : P.toEvolutionModel.Motion I) :
    ∃! σ : P.Motion I, η.stateHistory = σ.val.history := by
  let e := P.motionEquiv I
  refine ⟨e.symm η, ?_, ?_⟩
  · exact (congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.stateHistory)
      (e.apply_symm_apply η).symm).trans (P.motionEquiv_stateHistory (e.symm η))
  · intro σ hσ
    apply Subtype.ext
    apply Hamiltonian.AdmissibleHistory.ext
    exact hσ.symm.trans
      ((congrArg (fun ξ : P.toEvolutionModel.Motion I => ξ.stateHistory)
        (e.apply_symm_apply η).symm).trans (P.motionEquiv_stateHistory (e.symm η)))

-- Admission is kinematic data, independent of the Hamiltonian principle.
example (P : CotangentHamiltonianModel) {I : TimeInterval}
    (σ : Hamiltonian.AdmissibleHistory P.domain I) :
    P.toEvolutionModel.IsMotion (P.liftHistory σ) ↔ P.IsMotion σ :=
  P.toEvolutionModel_motion_iff σ

-- The canonical correspondence retains both the physical clock and the original phase history.
example (P : CotangentHamiltonianModel) {I : TimeInterval} (σ : P.Motion I) :
    (P.motionEquiv I σ).timeStateHistory = P.liftHistory σ.val ∧
      (P.motionEquiv I σ).stateHistory = σ.val.history :=
  ⟨P.motionEquiv_curve σ, P.motionEquiv_stateHistory σ⟩

-- An arbitrary normalized state trajectory has exactly one Hamiltonian reconstruction.
example {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)
    (I : TimeInterval) (η : H.toEvolutionModel.Motion I) :
    ∃! σ : {σ : Hamiltonian.History Q I // H.IsMotion σ},
      H.toEvolutionMotion σ.val σ.property = η := by
  let e := H.motionEquiv I
  refine ⟨e.symm η, e.apply_symm_apply η, ?_⟩
  intro σ hσ
  exact e.injective (hσ.trans (e.apply_symm_apply η).symm)

-- The common existence theorem yields an actual phase motion at the specified phase state.
example {Q : ConfigurationManifold} {Ω : PhaseDomain Q} (H : Hamiltonian Ω)
    (z₀ : Ω.Point) :
    ∃ (I : TimeInterval) (σ : Hamiltonian.History Q I) (t₀ : I.Point),
      H.IsMotion σ ∧ t₀.val = z₀.val.1 ∧ σ t₀ = z₀.val.2 := by
  obtain ⟨I, η, t₀, h₀⟩ := H.toEvolutionModel.exists_motion_through z₀
  refine ⟨I, η.stateHistory, t₀, H.stateHistory_isMotion η, ?_, ?_⟩
  · have ht := η.time_eq t₀
    rw [h₀] at ht
    exact ht.symm
  · change (η.curve t₀).val.2 = z₀.val.2
    rw [h₀]

-- Generic maximality reconstructs a native Hamiltonian history extending every phase motion.
example (P : CotangentHamiltonianModel) (z₀ : P.domain.Point) :
    ∃ (I : TimeInterval) (σ : Hamiltonian.AdmissibleHistory P.domain I)
      (hσ : P.IsMotion σ),
      (P.motionEquiv I ⟨σ, hσ⟩).HasInitialState z₀ ∧
      (P.motionEquiv I ⟨σ, hσ⟩).IsMaximal ∧
      ∀ (J : TimeInterval) (τ : Hamiltonian.AdmissibleHistory P.domain J)
        (hτ : P.IsMotion τ),
        (P.motionEquiv J ⟨τ, hτ⟩).HasInitialState z₀ →
          (P.motionEquiv I ⟨σ, hσ⟩).Extends (P.motionEquiv J ⟨τ, hτ⟩) := by
  obtain ⟨I, η, hη, hmax, hext⟩ :=
    P.toEvolutionModel.exists_maximal_motion_extending_all z₀
  let σ := (P.motionEquiv I).symm η
  have hback : P.motionEquiv I σ = η := (P.motionEquiv I).apply_symm_apply η
  refine ⟨I, σ.val, σ.property, ?_, ?_, ?_⟩
  · change (P.motionEquiv I σ).HasInitialState z₀
    rwa [hback]
  · change (P.motionEquiv I σ).IsMaximal
    rwa [hback]
  · intro J τ hτ h₀
    change (P.motionEquiv I σ).Extends (P.motionEquiv J ⟨τ, hτ⟩)
    rw [hback]
    exact hext J (P.motionEquiv J ⟨τ, hτ⟩) h₀

/-- A time-dependent Hamiltonian with no phase dependence. -/
def clockHamiltonian (Q : ConfigurationManifold) : Hamiltonian (PhaseDomain.full Q) :=
  ⟨fun z => z.val.1, contMDiff_fst.comp contMDiff_subtype_val⟩

-- Time dependence remains in the Hamiltonian, while its phase dynamics is stationary.
example (Q : ConfigurationManifold) (I : TimeInterval) (ζ : Q.PhaseSpace) :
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

end AOCMTest.HamiltonianEvolution
