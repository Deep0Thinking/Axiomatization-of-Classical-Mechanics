/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Construction
public import AOCM.Energy.PotentialConstruction
public import AOCM.Lagrangian.NaturalDomain

/-!
# Pulling potentials back through holonomic constraints

The potential is needed only on its admitted ambient base domain. Its inverse
image under the fixed constraint embedding supplies the constrained domain.
All differential identities include membership in that open set.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Product tangent spaces use the inherited model identifications.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)
  {B : PotentialDomain M}

/-- Pull back an ambient potential without assigning physical values at excluded points. -/
def pullPotentialOn (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet) :
    SmoothPotentialOn (i.pullbackBaseDomain B hne) :=
  SmoothPotentialOn.ofFormula _ (fun x => U.extend (x.1, i.toFun x.2)) (by
    intro x hx
    exact (U.extend_contMDiffAt ⟨_, hx⟩).comp x
      ((contMDiff_fst.prodMk (i.embedding.contMDiff.comp contMDiff_snd)) x))

/-- The pulled potential has the ambient value at every admitted base point. -/
@[simp] theorem pullPotentialOn_apply (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (x : (i.pullbackBaseDomain B hne).Point) :
    i.pullPotentialOn U hne x = U ⟨(x.val.1, i.toFun x.val.2), x.property⟩ :=
  U.extend_at ⟨_, x.property⟩

/-- State admission is exactly the coverage needed by the pulled potential. -/
theorem pullbackBaseDomain_covers (D : EvolutionDomain Q)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (hD : ∀ z : D.Point, (D.time z, i.toFun (D.configuration z)) ∈ B.openSet) :
    (i.pullbackBaseDomain B hne).Covers D := hD

/-- Local representatives agree near each admitted point; no boundary extension is used. -/
theorem pullPotentialOn_extend_eventuallyEq (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    {x : ℝ × Q.Carrier} (hx : (x.1, i.toFun x.2) ∈ B.openSet) :
    (i.pullPotentialOn U hne).extend =ᶠ[𝓝 x]
      (fun y => U.extend (y.1, i.toFun y.2)) :=
  SmoothPotentialOn.ofFormula_extend_eventuallyEq _ _ _ hx

/-- The constrained force covector is the pullback of the ambient potential differential. -/
theorem pullPotentialOn_differential (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (q : Q.Carrier) (hx : (t, i.toFun q) ∈ B.openSet) :
    (i.pullPotentialOn U hne).configurationDifferential t q =
      (U.configurationDifferential t (i.toFun q)).comp (i.differential q) := by
  rw [(i.pullPotentialOn U hne).configurationDifferential_eq_mfderiv t q hx,
    U.configurationDifferential_eq_mfderiv t (i.toFun q) hx]
  have he := (i.pullPotentialOn_extend_eventuallyEq U hne hx).comp_tendsto
    (continuous_const.prodMk continuous_id).continuousAt
  erw [he.mfderiv_eq (I := Q.model) (I' := 𝓘(ℝ, ℝ))]
  have hU := ((U.extend_contMDiffAt ⟨_, hx⟩).comp (i.toFun q)
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  exact mfderiv_comp q hU (i.embedding.contMDiff.mdifferentiable (by simp) q)

/-- A fixed constraint embedding does not change the explicit partial time derivative. -/
theorem pullPotentialOn_timeDerivative (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (q : Q.Carrier) (hx : (t, i.toFun q) ∈ B.openSet) :
    (i.pullPotentialOn U hne).timeDerivative t q =
      U.timeDerivative t (i.toFun q) := by
  unfold DomainPotential.timeDerivative
  rw [(i.pullPotentialOn_extend_eventuallyEq U hne hx).mfderiv_eq
    (I := 𝓘(ℝ, ℝ).prod Q.model) (I' := 𝓘(ℝ, ℝ))]
  have hi := i.embedding.contMDiff.mdifferentiable (by simp) q
  erw [mfderiv_comp (t, q)
    ((U.extend_contMDiffAt ⟨_, hx⟩).mdifferentiableAt (by simp))
    (mdifferentiableAt_fst.prodMk (hi.comp (t, q) mdifferentiableAt_snd)),
    mfderiv_prodMk mdifferentiableAt_fst (hi.comp (t, q) mdifferentiableAt_snd),
    mfderiv_comp (t, q) hi mdifferentiableAt_snd, mfderiv_fst, mfderiv_snd]
  change mfderiv (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) U.extend (t, i.toFun q)
    (1, mfderiv Q.model M.model i.toFun q 0) = _
  rw [map_zero]

end AOCM.HolonomicConstraint
