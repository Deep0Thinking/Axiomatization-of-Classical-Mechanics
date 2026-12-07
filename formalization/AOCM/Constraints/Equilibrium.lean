/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Kinematics.FullDomain
public import AOCM.Lagrangian.MetricHessian

/-!
# Intrinsic equilibrium and virtual work

The original full-domain and time-independence hypotheses characterize
constant ideal motion by zero virtual work. For an autonomous conservative
force, equilibrium is exactly criticality of the pulled-back potential.
No global equation description of the constraint is needed.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Matrix
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicNewtonianModel
variable {n : ℕ∞} [Fact (1 ≤ n)] (C : HolonomicNewtonianModel n)

/-- Constrained equilibrium, defined on any domain admitting the constant history. -/
def IsEquilibrium (q₀ : C.configuration.Carrier) : Prop :=
  ∃ γ : AdmissibleHistory C.domain TimeInterval.all,
    (∀ t, γ.history t = q₀) ∧ C.IsIdealMotion γ

def TimeIndependent : Prop :=
  ∀ (s t : ℝ) (q : C.configuration.Carrier) (v : C.configuration.Velocity q)
    (hs : C.configuration.state s q v ∈ C.domain.openSet)
    (ht : C.configuration.state t q v ∈ C.domain.openSet),
      C.applied ⟨C.configuration.state s q v, hs⟩ = C.applied ⟨C.configuration.state t q v, ht⟩

def restState (hfull : C.domain.openSet = ⊤) (q : C.configuration.Carrier) : C.domain.Point :=
  ⟨C.configuration.state 0 q 0, by change C.configuration.state 0 q 0 ∈ C.domain.openSet; rw [hfull]; exact Set.mem_univ _⟩

def pullScalar (V : SmoothScalar C.ambient) : SmoothScalar C.configuration :=
  ⟨V ∘ C.constraint.toFun, V.contMDiff.comp C.constraint.embedding.contMDiff⟩

/-- Along a constant history, the reaction condition is exactly zero virtual work of the applied force. -/
theorem constant_ideal_iff {I : TimeInterval} (γ : AdmissibleHistory C.domain I)
    (q : C.configuration.Carrier) (hγ : ∀ t, γ.history t = q) :
    C.IsIdealMotion γ ↔ ∀ t, C.constraint.IsIdealReaction (γ.history t) (C.appliedAlong γ t) := by
  rw [(C.ideal_iff_intrinsic γ).1]
  apply forall_congr'
  intro t
  have ha := C.ambientMetric.leviCivita.acceleration_eq_zero_of_constant
    (C.constraint.mapHistory γ.history) (C.constraint.toFun q) (fun s => congrArg C.constraint.toFun (hγ s)) t
  change C.constraint.virtualWork (γ.history t) (C.ambientMetric.flat _ _ - C.appliedAlong γ t) = 0 ↔ _
  rw [ha, map_zero, zero_sub]
  change -(C.constraint.virtualWork (γ.history t) (C.appliedAlong γ t)) = 0 ↔
    C.constraint.virtualWork (γ.history t) (C.appliedAlong γ t) = 0
  exact neg_eq_zero

omit [Fact (1 ≤ n)] in
/-- A time-independent force has the same value along a constant rest history as at time zero. -/
theorem constant_appliedAlong (hfull : C.domain.openSet = ⊤) (ht : C.TimeIndependent)
    (q : C.configuration.Carrier) (t : TimeInterval.all.Point) :
    C.appliedAlong (C.domain.constantHistory hfull TimeInterval.all q) t =
      C.applied (C.restState hfull q) := by
  let γ := C.domain.constantHistory hfull TimeInterval.all q
  let z : C.domain.Point := ⟨C.configuration.state t.val q 0, by
    change C.configuration.state t.val q 0 ∈ C.domain.openSet
    rw [hfull]
    exact Set.mem_univ _⟩
  have he : γ.stateHistory t = z := by
    apply Subtype.ext
    change C.configuration.state t.val (γ.history t) (γ.history.velocity t) = _
    rw [γ.history.velocity_eq_zero_of_constant q (fun _ => rfl) t]
    rfl
  change C.applied (γ.stateHistory t) = C.applied (C.restState hfull q)
  rw [he]
  exact ht t.val 0 q 0 z.property (C.restState hfull q).property

/-- Evaluation at time zero uses the stated time-independence hypothesis. -/
theorem equilibrium_iff_virtualWork (hfull : C.domain.openSet = ⊤) (ht : C.TimeIndependent)
    (q₀ : C.configuration.Carrier) :
    C.IsEquilibrium q₀ ↔ C.constraint.IsIdealReaction q₀ (C.applied (C.restState hfull q₀)) := by
  let δ := C.domain.constantHistory hfull TimeInterval.all q₀
  constructor
  · rintro ⟨γ, hγ, hi⟩
    have he : γ = δ := by
      apply AdmissibleHistory.ext
      intro t
      exact hγ t
    subst γ
    have hr := (C.constant_ideal_iff δ q₀ (fun _ => rfl)).mp hi ⟨0, Set.mem_univ _⟩
    rw [C.constant_appliedAlong hfull ht] at hr
    exact hr
  · intro hr
    refine ⟨δ, (fun _ => rfl), (C.constant_ideal_iff δ q₀ (fun _ => rfl)).mpr ?_⟩
    intro t
    change C.constraint.IsIdealReaction q₀ (C.appliedAlong (C.domain.constantHistory hfull TimeInterval.all q₀) t)
    rw [C.constant_appliedAlong hfull ht]
    exact hr

omit [Fact (1 ≤ n)] in
/-- The actual differential of the autonomous pulled-back potential. -/
theorem pullScalar_differential (V : SmoothScalar C.ambient) (q : C.configuration.Carrier) :
    mfderiv C.configuration.model 𝓘(ℝ, ℝ) (C.pullScalar V) q =
      (mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q)).comp (C.constraint.differential q) :=
  mfderiv_comp q (V.contMDiff.mdifferentiable (by simp) _) (C.constraint.embedding.contMDiff.mdifferentiable (by simp) q)

/-- The critical-point criterion does not require global constraint equations. -/
theorem equilibrium_iff_critical (hfull : C.domain.openSet = ⊤) (V : SmoothScalar C.ambient)
    (hV : ∀ z, C.applied z = -mfderiv C.ambient.model 𝓘(ℝ, ℝ) V
      (C.constraint.toFun (C.domain.configuration z))) (q₀ : C.configuration.Carrier) :
    C.IsEquilibrium q₀ ↔ mfderiv C.configuration.model 𝓘(ℝ, ℝ) (C.pullScalar V) q₀ = 0 := by
  have ht : C.TimeIndependent := by
    intro s t q v hs ht
    rw [hV, hV]
    rfl
  rw [C.equilibrium_iff_virtualWork hfull ht, C.pullScalar_differential]
  unfold HolonomicConstraint.IsIdealReaction HolonomicConstraint.virtualWork
  rw [hV]
  change -((mfderiv C.ambient.model 𝓘(ℝ, ℝ) V (C.constraint.toFun q₀)).comp
    (C.constraint.differential q₀)) = 0 ↔ _
  exact neg_eq_zero

end AOCM.HolonomicNewtonianModel
