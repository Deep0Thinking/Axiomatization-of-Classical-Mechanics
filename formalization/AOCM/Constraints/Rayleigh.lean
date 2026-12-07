/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Construction
public import AOCM.Lagrangian.Rayleigh

/-!
# Rayleigh dissipation under fixed holonomic reduction

The actual admitted tangent map pulls back a C² dissipation potential. Its
velocity differential, force and power are the corresponding virtual-work
pullbacks. No globally defined angle or extension through excluded states is used.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)
  (D : EvolutionDomain Q) (A : EvolutionDomain M)
  (h : ∀ z : D.Point, i.stateMap z.val ∈ A.openSet) (R : RayleighPotential A)

/-- Pull back a dissipation potential through the admitted tangent embedding. -/
def pullRayleigh : RayleighPotential D :=
  ⟨R ∘ i.admittedStateMap D A h,
    R.contMDiff.comp ((i.admittedStateMap_smooth D A h).of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))⟩

/-- The velocity derivative is the ambient derivative composed with the actual tangent map. -/
theorem pullRayleigh_fiberDerivative (z : D.Point) :
    (i.pullRayleigh D A h R).fiberDerivative z =
      (R.fiberDerivative (i.admittedStateMap D A h z)).comp
        (i.differential (D.configuration z)) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  let : NormedAddCommGroup (M.Velocity (i.toFun (D.configuration z))) :=
    inferInstanceAs (NormedAddCommGroup M.ModelSpace)
  let : NormedSpace ℝ (M.Velocity (i.toFun (D.configuration z))) :=
    inferInstanceAs (NormedSpace ℝ M.ModelSpace)
  let : NormedAddCommGroup (M.Velocity (A.configuration (i.admittedStateMap D A h z))) :=
    inferInstanceAs (NormedAddCommGroup M.ModelSpace)
  let : NormedSpace ℝ (M.Velocity (A.configuration (i.admittedStateMap D A h z))) :=
    inferInstanceAs (NormedSpace ℝ M.ModelSpace)
  have he : (i.pullRayleigh D A h R).fiberFunction (D.time z) (D.configuration z) =ᶠ[𝓝 (D.velocity z)]
      (R.fiberFunction (D.time z) (i.toFun (D.configuration z)) ∘ i.differential (D.configuration z)) := by
    filter_upwards [D.eventually_state_mem z] with v hv
    have ha := h ⟨Q.state (D.time z) (D.configuration z) v, hv⟩
    change M.state (D.time z) (i.toFun (D.configuration z))
      (i.differential (D.configuration z) v) ∈ A.openSet at ha
    unfold RayleighPotential.fiberFunction RayleighPotential.extend
    rw [dite_eq_left hv]
    dsimp only [Function.comp_apply]
    rw [dite_eq_left ha]
    rfl
  rw [RayleighPotential.fiberDerivative, he.fderiv_eq]
  exact (((R.fiberFunction_contDiffAt (i.admittedStateMap D A h z)).differentiableAt
    (by norm_num)).hasFDerivAt.comp (D.velocity z)
      (i.differential (D.configuration z)).hasFDerivAt).fderiv

/-- The reduced Rayleigh force is the ambient Rayleigh force pulled back by virtual work. -/
theorem pullRayleigh_force (z : D.Point) :
    (i.pullRayleigh D A h R).force.toFun z =
      (R.force.toFun (i.admittedStateMap D A h z)).comp
        (i.differential (D.configuration z)) := by
  change -(i.pullRayleigh D A h R).fiberDerivative z = _
  rw [i.pullRayleigh_fiberDerivative]
  rfl

/-- Pullback preserves the power of the admitted ambient tangent velocity. -/
theorem pullRayleigh_power (z : D.Point) :
    (i.pullRayleigh D A h R).force.power z =
      R.force.power (i.admittedStateMap D A h z) := by
  change (i.pullRayleigh D A h R).force.toFun z (D.velocity z) = _
  rw [i.pullRayleigh_force]
  rfl

end AOCM.HolonomicConstraint
