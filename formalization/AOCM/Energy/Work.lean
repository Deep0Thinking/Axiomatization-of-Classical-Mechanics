/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.PotentialDomain
public import AOCM.Kinematics.ScalarIntegral

/-!
# Finite-interval mechanical work

Force work is the integral of the force covector evaluated on the actual velocity.
Explicit potential time dependence supplies additional parameter work. The output
force is counted with the opposite sign in the supplied residual-force split.

## Usage and hypotheses

`Evolution.Work` integrates power along an actual motion on any state manifold.
For continuous powers and C¹ stored energy, `EvolutionModel.work_balance`
integrates `ΓH = Pin − Pout − δ`. `work_le_input_add_energy_drop` retains
the available stored energy; `work_le_input_of_energy_eq` gives `Wout ≤ Win`
when endpoint energies agree and `δ ≥ 0`. Endpoints belong to the motion's
admitted interval; global existence is not required.

`Energy.Work` derives the mechanical identity from a potential decomposition
and a metric-compatible reference connection. The residual-force split is
`Fin − Fout + Fd`: the actual load is `−Fout`, and passivity requires
`Fd.power ≤ 0`. `parameterWork` includes the explicit time derivative of the
potential. Omitting this input or replacing energy return with position return
would change the theorem's hypotheses.

`Applications.RodForest.Work` applies the identity to the supplied ambient drive and
actual viscous loss. Its `work_balance` and `work_le_input_of_energy_eq`
include parameter work; `reaction_work_zero` verifies that fixed ideal supports
contribute no work along admitted velocities.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Product tangent spaces use the canonical model identifications.
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace DomainPotential
variable {Q : ConfigurationManifold} {B : PotentialDomain Q} (U : PotentialOn B)

/-- The partial time derivative equals differentiation with configuration fixed. -/
theorem timeDerivative_eq_deriv (t : ℝ) (q : Q.Carrier)
    (hx : (t, q) ∈ B.openSet) :
    U.timeDerivative t q = deriv (fun s => U.extend (s, q)) t := by
  have hU := (U.extend_contMDiffAt ⟨_, hx⟩).mdifferentiableAt (by norm_num)
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod Q.model)
      (fun s : ℝ => (s, q)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Q.Velocity q)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const q t)
  have h := mfderiv_comp_apply t hU hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv, mfderiv_eq_fderiv] at h
  exact h.symm

/-- C² potential data give a C¹ parameter-power function on every covered state domain. -/
theorem timeDerivative_contMDiff {D : EvolutionDomain Q} (hD : B.Covers D) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1
      (fun z : D.Point => U.timeDerivative (D.time z) (D.configuration z)) := by
  intro z₀
  have hf : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2
      (fun p : D.Point × ℝ => U.extend (p.2, D.configuration p.1)) (z₀, D.time z₀) := by
    have hp : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod Q.model) 2
        (fun p : D.Point × ℝ => (p.2, D.configuration p.1)) (z₀, D.time z₀) :=
      contMDiffAt_snd.prodMk
        (((D.configuration_smooth.comp contMDiff_fst).of_le (by simp)) _)
    exact (U.extend_contMDiffAt ⟨_, hD z₀⟩).comp_of_eq hp rfl
  have hd := hf.mfderiv (fun z t => U.extend (t, D.configuration z)) D.time
    (D.time_smooth.of_le (by simp) z₀) (m := 1) (by norm_num)
  have he := hd.clm_apply (show ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1
    (fun _ : D.Point => (1 : ℝ)) z₀ from contMDiffAt_const)
  convert! he using 1
  funext z
  rw [U.timeDerivative_eq_deriv _ _ (hD z)]
  simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv]
  rfl

end DomainPotential

namespace GeneralizedForceLaw
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (F : GeneralizedForceLaw D)

/-- Work of a force along an admitted history on a finite time interval. -/
def work {I : TimeInterval} (γ : AdmissibleHistory D I) (a b : I.Point) : ℝ :=
  I.integral (F.power ∘ γ.stateHistory) a b

end GeneralizedForceLaw

namespace PotentialDecompositionOn
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {F : GeneralizedForceLaw D}
  (V : PotentialDecompositionOn F)

/-- Work supplied through explicit time dependence of the chosen potential. -/
def parameterWork {I : TimeInterval} (γ : AdmissibleHistory D I) (a b : I.Point) : ℝ :=
  I.integral (fun t => V.potential.timeDerivative (D.time (γ.stateHistory t))
    (D.configuration (γ.stateHistory t))) a b

/-- The supplied residual-force split yields the power balance on every actual motion.
The extracted force acts as `-Fout`; `Fd` is the actual dissipative force. -/
theorem input_output_balance (g : MassMetric Q) (conn : ReferenceConnection Q)
    (hconn : conn.IsMetricCompatible g) (Fin Fout Fd : GeneralizedForceLaw D)
    (hsplit : ∀ z, V.residual.toFun z = Fin.toFun z - Fout.toFun z + Fd.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion (g.lawOfForce conn F))
    (t : I.Point) :
    TimeInterval.scalarDeriv (V.mechanicalEnergy g ∘ γ.stateHistory) t =
      (V.potential.timeDerivative (D.time (γ.stateHistory t))
        (D.configuration (γ.stateHistory t)) + Fin.power (γ.stateHistory t)) -
      Fout.power (γ.stateHistory t) - (-Fd.power (γ.stateHistory t)) := by
  rw [(g.lawOfForce conn F).observableRate_on_motion (V.mechanicalEnergy g)
    (V.mechanicalEnergy_contMDiff g) γ hγ t,
    V.mechanicalEnergy_balance g conn hconn]
  have h := congrArg (fun f : Q.Covector (D.configuration (γ.stateHistory t)) =>
    f (D.velocity (γ.stateHistory t))) (hsplit (γ.stateHistory t))
  change V.residual.power (γ.stateHistory t) =
    Fin.power (γ.stateHistory t) - Fout.power (γ.stateHistory t) +
      Fd.power (γ.stateHistory t) at h
  rw [h]
  ring

/-- The finite-interval work identity derived from the supplied Newtonian force law. -/
theorem work_balance (g : MassMetric Q) (conn : ReferenceConnection Q)
    (hconn : conn.IsMetricCompatible g) (Fin Fout Fd : GeneralizedForceLaw D)
    (hsplit : ∀ z, V.residual.toFun z = Fin.toFun z - Fout.toFun z + Fd.toFun z)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion (g.lawOfForce conn F))
    (a b : I.Point) :
    Fout.work γ a b = V.parameterWork γ a b + Fin.work γ a b +
      V.mechanicalEnergy g (γ.stateHistory a) - V.mechanicalEnergy g (γ.stateHistory b) +
      Fd.work γ a b := by
  let p : I.Point → ℝ := fun t => V.potential.timeDerivative
    (D.time (γ.stateHistory t)) (D.configuration (γ.stateHistory t))
  have hp : Continuous p :=
    (V.potential.timeDerivative_contMDiff V.covers).continuous.comp
      γ.stateHistory_contMDiff.continuous
  have hFin := Fin.power_contMDiff.continuous.comp γ.stateHistory_contMDiff.continuous
  have hFout := Fout.power_contMDiff.continuous.comp γ.stateHistory_contMDiff.continuous
  have hFd := Fd.power_contMDiff.continuous.comp γ.stateHistory_contMDiff.continuous
  have h := TimeInterval.work_balance (V.mechanicalEnergy g ∘ γ.stateHistory)
    (fun t => p t + Fin.power (γ.stateHistory t)) (Fout.power ∘ γ.stateHistory)
    (fun t => -Fd.power (γ.stateHistory t))
    ((V.mechanicalEnergy_contMDiff g).comp γ.stateHistory_contMDiff)
    (hp.add hFin) hFout hFd.neg (V.input_output_balance g conn hconn Fin Fout Fd hsplit γ hγ) a b
  rw [TimeInterval.integral_add p (fun t => Fin.power (γ.stateHistory t)) hp hFin a b] at h
  have hneg : I.integral (fun t => -Fd.power (γ.stateHistory t)) a b =
      -Fd.work γ a b := by
    unfold TimeInterval.integral GeneralizedForceLaw.work
    have he : I.extend (fun t => -Fd.power (γ.stateHistory t)) =
        fun t => -(I.extend (Fd.power ∘ γ.stateHistory) t) := by
      funext t
      simp only [TimeInterval.extend]
      split <;> rfl
    rw [he, intervalIntegral.integral_neg]
    rfl
  rw [hneg] at h
  simpa only [sub_neg_eq_add, GeneralizedForceLaw.work, parameterWork, p, Function.comp_def] using h

/-- A passive force bounds output work by input and parameter work plus released energy. -/
theorem work_le_input_add_energy_drop (g : MassMetric Q) (conn : ReferenceConnection Q)
    (hconn : conn.IsMetricCompatible g) (Fin Fout Fd : GeneralizedForceLaw D)
    (hsplit : ∀ z, V.residual.toFun z = Fin.toFun z - Fout.toFun z + Fd.toFun z)
    (hpassive : ∀ z, Fd.power z ≤ 0)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion (g.lawOfForce conn F))
    (a b : I.Point) (hab : a.val ≤ b.val) :
    Fout.work γ a b ≤ V.parameterWork γ a b + Fin.work γ a b +
      V.mechanicalEnergy g (γ.stateHistory a) - V.mechanicalEnergy g (γ.stateHistory b) := by
  rw [V.work_balance g conn hconn Fin Fout Fd hsplit γ hγ a b]
  apply add_le_of_nonpos_right
  change (∫ t in a.val..b.val, I.extend (Fd.power ∘ γ.stateHistory) t) ≤ 0
  have hnonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hab
    (f := fun t => -(I.extend (Fd.power ∘ γ.stateHistory) t)) (fun t ht => by
      let u : I.Point := ⟨t, I.ordConnected.out a.property b.property ht⟩
      simpa only [show t = u.val from rfl, I.extend_apply, Function.comp_apply] using
        neg_nonneg.mpr (hpassive (γ.stateHistory u)))
  rw [intervalIntegral.integral_neg] at hnonneg
  exact neg_nonneg.mp hnonneg

/-- A passive stored-energy cycle exports at most the fully accounted supplied work. -/
theorem work_le_input_of_energy_eq (g : MassMetric Q) (conn : ReferenceConnection Q)
    (hconn : conn.IsMetricCompatible g) (Fin Fout Fd : GeneralizedForceLaw D)
    (hsplit : ∀ z, V.residual.toFun z = Fin.toFun z - Fout.toFun z + Fd.toFun z)
    (hpassive : ∀ z, Fd.power z ≤ 0)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : γ.IsMotion (g.lawOfForce conn F))
    (a b : I.Point) (hab : a.val ≤ b.val)
    (hreturn : V.mechanicalEnergy g (γ.stateHistory a) =
      V.mechanicalEnergy g (γ.stateHistory b)) :
    Fout.work γ a b ≤ V.parameterWork γ a b + Fin.work γ a b := by
  simpa only [hreturn, add_sub_cancel_right] using
    V.work_le_input_add_energy_drop g conn hconn Fin Fout Fd hsplit hpassive γ hγ a b hab

end PotentialDecompositionOn

end AOCM
