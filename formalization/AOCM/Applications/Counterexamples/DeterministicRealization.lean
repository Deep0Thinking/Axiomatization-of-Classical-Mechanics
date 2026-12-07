/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Counterexamples.SingularLagrangian
public import AOCM.Models.Realization

/-!
# A singular native law without a faithful full-domain evolution realization

The existing position-only Lagrangian has only the zero stationary history.
Its full admitted tangent domain also contains nonzero configurations. Local
existence through those states contradicts faithful reconstruction of every
state motion. The claim keeps the original domain and actual history lift;
it does not exclude reduced-domain or other descriptions of the example.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff AOCM

namespace AOCM.VariationalExamples

/-- The position-only singular Lagrangian is valid supplied model data. -/
def singularModel : LagrangianModel :=
  ⟨Cartesian.configuration 2, Cartesian.domain 2, singularLagrangian⟩

/-- No locally solvable field on this full original state domain faithfully realizes the
singular stationary-action law through its actual position-velocity lift. -/
theorem singularModel_not_realizes
    (Γ : EvolutionField (Cartesian.domain 2).toStateDomain) [Γ.HasLocalExistence] :
    ¬ singularModel.motionSpecification.Realizes Γ := by
  intro r
  let z : (Cartesian.domain 2).Point :=
    ⟨(Cartesian.configuration 2).state 0
      (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1)
      (0 : Cartesian.Space 2), Set.mem_univ _⟩
  obtain ⟨I, η, t, ht⟩ := Γ.exists_motion_through z
  obtain ⟨γ, hγ, _⟩ := r.existsUnique_history η
  have hzero := (singularLagrangian_stationary γ).mp hγ.1 t
  have hstate : γ.stateHistory t = z :=
    (congrArg (fun f => f t) hγ.2).trans ht
  have hq : γ.history t = (show Cartesian.Space 2 from EuclideanSpace.single (0 : Fin 2) 1) :=
    congrArg (Cartesian.domain 2).configuration hstate
  have h := congrArg (fun q : Cartesian.Space 2 => q 0) (hq.symm.trans hzero)
  norm_num [PiLp.single_apply] at h

/-- No deterministic evolution model realizes this singular model on its full
specified domain with the canonical position–velocity interpretation. -/
theorem singularModel_not_realizedBy (E : EvolutionModel) : ¬ (E ⤇ singularModel) := by
  intro h
  change singularModel.motionSpecification.RealizedBy E at h
  obtain ⟨Γ, hE, _, _, hr⟩ := h
  exact @singularModel_not_realizes Γ hE hr

end AOCM.VariationalExamples
