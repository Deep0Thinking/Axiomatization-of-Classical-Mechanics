/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.Oscillator.Noether

/-!
# Independent contracts for Noether momentum

The contracts retain the actual fiber momentum, fixed-endpoint stationary
histories and supplied external-force covectors. No regularity of the velocity
Hessian or independent conservation hypothesis is assumed. Concrete checks use
both constant translations and a genuinely position-dependent rotation.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace AOCMTest.Noether

open AOCM
open NoetherOscillator (Space)

/-- The generic conclusion is equality of actual intrinsic momentum pairings. -/
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (hsym : ∀ (φ : ConfigurationChart Q) (z : D.Point),
      D.configuration z ∈ φ.chart.source →
      let x := φ.stateChart D z
      fderiv ℝ (L.inChart φ) x
        (0, (φ.vectorFieldInChart Y x.2.1,
          fderiv ℝ (φ.vectorFieldInChart Y) x.2.1 x.2.2)) = 0)
    {I : TimeInterval} (γ : AdmissibleHistory D I) (hγ : L.IsStationary γ)
    (s t : I.Point) :
    L.momentum (γ.stateHistory s) (Y (γ.history s)) =
      L.momentum (γ.stateHistory t) (Y (γ.history t)) :=
  L.noether_momentum_constant Y hY hsym γ hγ s t

/-- The conserved quantity belongs to motions of the supplied Lagrangian model. -/
example (M : LagrangianModel) (Y : VectorField M.configuration)
    (hY : ContMDiff M.configuration.model M.configuration.model.tangent 1
      (fun q => (⟨q, Y q⟩ : M.configuration.KinematicState)))
    (hsym : M.lagrangian.IsNoetherSymmetry Y) {I : TimeInterval}
    (γ : M.Motion I) (s t : I.Point) :
    M.lagrangian.momentum (γ.val.stateHistory s) (Y (γ.val.history s)) =
      M.lagrangian.momentum (γ.val.stateHistory t) (Y (γ.val.history t)) :=
  M.lagrangian.noether_momentum_constant Y hY hsym γ.val γ.property s t

/-- Force balance retains the sign and the force paired with the generator, not velocity. -/
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent 1
      (fun q => (⟨q, Y q⟩ : Q.KinematicState)))
    (hsym : L.IsNoetherSymmetry Y) (F : GeneralizedForceLaw D)
    {I : TimeInterval} (γ : AdmissibleHistory D I)
    (hγ : ∀ (φ : ConfigurationChart Q) (t : I.Point),
      γ.history t ∈ φ.chart.source → ∀ i : Fin Q.dim,
      I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
        L.partialX φ i (φ.stateChart D (γ.stateHistory t)) +
          F.toFun (γ.stateHistory t) (φ.coordinateVector i (γ.history t)))
    (t : I.Point) :
    I.scalarDeriv (fun s => L.momentum (γ.stateHistory s) (Y (γ.history s))) t =
      F.toFun (γ.stateHistory t) (Y (γ.history t)) :=
  L.noether_forced_balance Y hY hsym F γ hγ t

/-- The oscillator's angular momentum is deduced from its own Lagrangian motions. -/
example {I : TimeInterval} (γ : (NoetherOscillator.model 2 3).Motion I)
    (s t : I.Point) :
    2 * ((show Space from γ.val.history s) 0 * (show Space from γ.val.history.velocity s) 1 -
      (show Space from γ.val.history s) 1 * (show Space from γ.val.history.velocity s) 0) =
    2 * ((show Space from γ.val.history t) 0 * (show Space from γ.val.history.velocity t) 1 -
      (show Space from γ.val.history t) 1 * (show Space from γ.val.history.velocity t) 0) :=
  NoetherOscillator.angularMomentum_conserved 2 3 γ.val γ.property s t

/-- Translational Noether symmetry recovers a cyclic Cartesian momentum. -/
example {I : TimeInterval} (γ : (NoetherOscillator.model 2 0).Motion I)
    (s t : I.Point) :
    2 * (show Space from γ.val.history.velocity s) 0 =
      2 * (show Space from γ.val.history.velocity t) 0 := by
  convert! NoetherOscillator.linearMomentum_conserved 2
    (EuclideanSpace.single 0 1) γ.val γ.property s t using 1 <;> simp <;> rfl

end AOCMTest.Noether
