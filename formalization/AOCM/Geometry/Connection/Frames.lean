/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Local-frame formulas for the supplied connection

These are prerequisites for covariant differentiation along histories.
They derive the connection's local expression from its existing Koszul rules;
no independent coefficient field is substituted for the connection.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology

namespace AOCM

/-- A local trivialization of the actual tangent bundle.
Compatibility is supplied separately by `MemTrivializationAtlas`. -/
abbrev TangentTrivialization (Q : ConfigurationManifold) :=
  Bundle.Trivialization Q.ModelSpace (Bundle.TotalSpace.proj : Q.KinematicState → Q.Carrier)

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn : ReferenceConnection Q)

/-- The covariant derivative distributes over a finite sum of locally differentiable fields. -/
theorem cov_sum {ι : Type*} (s : Finset ι) (Y : ι → VectorField Q) (q : Q.Carrier)
    (hY : ∀ i ∈ s, MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Y i x⟩ : Q.KinematicState)) q) :
    conn.cov (∑ i ∈ s, Y i) q = ∑ i ∈ s, conn.cov (Y i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : MDifferentiableAt Q.model Q.model.tangent
        (fun x => (⟨x, (∑ j ∈ s, Y j) x⟩ : Q.KinematicState)) q := by
      simpa only [Finset.sum_apply] using
        (MDifferentiableAt.sum_section (fun j hj => hY j (Finset.mem_insert_of_mem hj)))
    simp only [Finset.sum_insert hi]
    rw [conn.cov.isCovariantDerivativeOnUniv.add (hY i (Finset.mem_insert_self ..)) hs,
      ih (fun j hj => hY j (Finset.mem_insert_of_mem hj))]

variable {ι : Type*} [Fintype ι]
  (e : TangentTrivialization Q) [MemTrivializationAtlas e]
  (b : Module.Basis ι ℝ Q.ModelSpace)

/-- The scalar coefficient of Y in the frame supplied by e and b. -/
def frameCoefficient (Y : VectorField Q) (i : ι) (q : Q.Carrier) : ℝ :=
  e.localFrameCoeff Q.model b i q (Y q)

omit conn [Fintype ι] in
theorem frameCoefficient_mdifferentiableAt (Y : VectorField Q) (q : Q.Carrier)
    (hq : q ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) q) (i : ι) :
    MDifferentiableAt Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Y i) q :=
  mdifferentiableAt_localFrameCoeff b hq hY i

set_option backward.isDefEq.respectTransparency false in
/-- The local connection formula follows from finite linearity, Leibniz and locality. -/
theorem cov_frame (Y : VectorField Q) (q : Q.Carrier) (hq : q ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) q) (v : Q.Velocity q) :
    conn.cov Y q v = ∑ i,
      (frameCoefficient e b Y i q • conn.cov (e.localFrame b i) q v +
        (show ℝ from mfderiv Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Y i) q v) •
          e.localFrame b i q) := by
  let f := frameCoefficient e b Y
  have hf (i : ι) := frameCoefficient_mdifferentiableAt e b Y q hq hY i
  have hs (i : ι) : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, e.localFrame b i x⟩ : Q.KinematicState)) q :=
    (contMDiffAt_localFrame_of_mem (I := Q.model) (n := 1) e b i hq).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, (∑ i, f i • e.localFrame b i) x⟩ : Q.KinematicState)) q := by
    simpa only [Finset.sum_apply] using
      (MDifferentiableAt.sum_section (s := Finset.univ) (fun i _ => (hf i).smul_section (hs i)))
  have he : Y =ᶠ[𝓝 q] ∑ i, f i • e.localFrame b i := by
    filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := Q.model) b hq (s := Y)] with x hx
    change Y x = (∑ i, f i • e.localFrame b i) x
    simp only [Finset.sum_apply]
    exact hx
  have hc := conn.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY hsum
    (by simp) he
  rw [hc, conn.cov_sum Finset.univ _ q (fun i _ => (hf i).smul_section (hs i))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L => L v) (conn.cov.isCovariantDerivativeOnUniv.leibniz (hs i) (hf i))

/-- Equal values and equal first derivatives of all frame coefficients give the
same covariant derivative. Differentiability is required, so no junk derivative is used. -/
theorem cov_eq_of_frame_firstJet (Y Z : VectorField Q) (q : Q.Carrier) (hq : q ∈ e.baseSet)
    (hY : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Y x⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent
      (fun x => (⟨x, Z x⟩ : Q.KinematicState)) q)
    (hvalue : Y q = Z q)
    (hderiv : ∀ i, mfderiv Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Y i) q =
      mfderiv Q.model 𝓘(ℝ, ℝ) (frameCoefficient e b Z i) q) :
    conn.cov Y q = conn.cov Z q := by
  ext v
  rw [conn.cov_frame e b Y q hq hY v, conn.cov_frame e b Z q hq hZ v]
  apply Finset.sum_congr rfl
  intro i _
  have hv : frameCoefficient e b Y i q = frameCoefficient e b Z i q :=
    congrArg (e.localFrameCoeff Q.model b i q) hvalue
  rw [hv, hderiv i]

end ReferenceConnection

end AOCM
