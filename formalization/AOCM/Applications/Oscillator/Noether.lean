/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Model
public import AOCM.Lagrangian.Noether
public import AOCM.Models.CartesianLagrangian

/-!
# Rotational Noether momentum for a planar isotropic oscillator

The Lagrangian and its nonconstant infinitesimal rotation are supplied explicitly.
The angular-momentum conclusion is obtained from the general Noether theorem,
without solving the oscillator equation or assuming conservation.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology

-- Cartesian bundle fibers reduce to their Euclidean model spaces.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.NoetherOscillator

abbrev Space := Cartesian.Space 2
abbrev State := Coordinates.State Space
abbrev configuration := Cartesian.configuration 2
abbrev domain := Cartesian.domain 2

/-- Evaluation at a planar Cartesian component. -/
def component (i : Fin 2) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

/-- Infinitesimal counterclockwise rotation. -/
def rotation : Space →L[ℝ] Space :=
  (-component 1).smulRight (EuclideanSpace.single 0 1) +
    (component 0).smulRight (EuclideanSpace.single 1 1)

@[simp] theorem rotation_zero (q : Space) : rotation q 0 = -q 1 := by
  simp [rotation, component]

@[simp] theorem rotation_one (q : Space) : rotation q 1 = q 0 := by
  simp [rotation, component]

/-- The same linear map, regarded as a configuration vector field. -/
def rotationField : VectorField configuration := fun q => rotation q

/-- The infinitesimal rotation is a smooth section of the actual tangent bundle. -/
theorem rotationField_smooth :
    ContMDiff configuration.model configuration.model.tangent ∞
      (fun q => (⟨q, rotationField q⟩ : configuration.KinematicState)) := by
  have hflat : ContMDiff 𝓘(ℝ, Space × Space) 𝓘(ℝ, Space).tangent ∞
      (fun p : Space × Space => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, Space) Space)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, Space)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  exact hflat.comp (contMDiff_id.prodMk_space rotation.contDiff.contMDiff)

/-- The generator has its usual components in the global Cartesian chart. -/
theorem rotationField_inChart :
    (Cartesian.chart 2).vectorFieldInChart rotationField = rotation := by
  funext q
  have h := (Cartesian.chart 2).vectorFieldInChart_at rotationField q (Set.mem_univ _)
  change (Cartesian.chart 2).vectorFieldInChart rotationField q =
    mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (id : Space → Space) q (rotation q) at h
  rw [mfderiv_id] at h
  convert! h using 1

/-- Cartesian position evaluation on a time–state tuple. -/
def positionComponent (i : Fin 2) : State →L[ℝ] ℝ :=
  (component i).comp
    ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- Cartesian velocity evaluation on a time–state tuple. -/
def velocityComponent (i : Fin 2) : State →L[ℝ] ℝ :=
  (component i).comp
    ((ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- The planar isotropic oscillator formula; positivity is unnecessary for the symmetry identity. -/
def formula (m k : ℝ) (z : State) : ℝ :=
  m / 2 * ((z.2.2 0)^2 + (z.2.2 1)^2) -
    k / 2 * ((z.2.1 0)^2 + (z.2.1 1)^2)

theorem formula_smooth (m k : ℝ) : ContDiff ℝ ∞ (formula m k) :=
  (contDiff_const.mul (((velocityComponent 0).contDiff.pow 2).add
    ((velocityComponent 1).contDiff.pow 2))).sub
    (contDiff_const.mul (((positionComponent 0).contDiff.pow 2).add
      ((positionComponent 1).contDiff.pow 2)))

/-- The supplied formula defines a Lagrangian on the full tangent-state domain. -/
def lagrangian (m k : ℝ) : Lagrangian domain :=
  Cartesian.lagrangian (formula m k) (formula_smooth m k)

/-- The oscillator data, interpreted using the stationary-action principle. -/
def model (m k : ℝ) : LagrangianModel := ⟨configuration, domain, lagrangian m k⟩

/-- Its differential is computed from the supplied quadratic formula. -/
theorem formula_fderiv (m k : ℝ) (z w : State) :
    fderiv ℝ (formula m k) z w =
      m * (z.2.2 0 * w.2.2 0 + z.2.2 1 * w.2.2 1) -
        k * (z.2.1 0 * w.2.1 0 + z.2.1 1 * w.2.1 1) := by
  have hv := (((velocityComponent 0).hasFDerivAt (x := z)).pow 2).add
    (((velocityComponent 1).hasFDerivAt (x := z)).pow 2)
  have hq := (((positionComponent 0).hasFDerivAt (x := z)).pow 2).add
    (((positionComponent 1).hasFDerivAt (x := z)).pow 2)
  have h := congrArg (fun A => A w) (((hv.const_mul (m / 2)).sub
    (hq.const_mul (k / 2))).fderiv)
  rw [show fderiv ℝ (formula m k) z w = _ from h]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change m / 2 * (2 * z.2.2 0 * w.2.2 0 + 2 * z.2.2 1 * w.2.2 1) -
    k / 2 * (2 * z.2.1 0 * w.2.1 0 + 2 * z.2.1 1 * w.2.1 1) = _
  ring

/-- Simultaneous infinitesimal rotation of position and velocity preserves the Lagrangian. -/
theorem rotation_invariant (m k : ℝ) (z : domain.Point) :
    (lagrangian m k).noetherVariation rotationField (Cartesian.chart 2) z = 0 := by
  simp only [Lagrangian.noetherVariation, lagrangian, Cartesian.lagrangian_inChart,
    rotationField_inChart, rotation.fderiv]
  change fderiv ℝ (formula m k)
    (show State from (Cartesian.chart 2).stateChart domain z)
    (0, (rotation ((Cartesian.chart 2).stateChart domain z).2.1,
      rotation ((Cartesian.chart 2).stateChart domain z).2.2)) = 0
  rw [formula_fderiv]
  simp only [rotation_zero, rotation_one]
  ring

/-- The supplied Lagrangian's fiber derivative is mass times the Euclidean velocity. -/
theorem momentum_apply (m k : ℝ) (z : domain.Point) (u : Space) :
    (lagrangian m k).momentum z u =
      m * ((show Space from z.val.2.snd) 0 * u 0 + (show Space from z.val.2.snd) 1 * u 1) := by
  rw [lagrangian, Cartesian.lagrangian_momentum]
  let v : Space := z.val.2.snd
  let q : Space := z.val.2.proj
  have hi : HasFDerivAt (fun w : Space => (z.val.1, (q, w)))
      ((ContinuousLinearMap.inr ℝ ℝ (Space × Space)).comp
        (ContinuousLinearMap.inr ℝ Space Space)) v := by
    convert! (hasFDerivAt_const (𝕜 := ℝ) z.val.1 v).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)) using 1
  have hf := ((formula_smooth m k).differentiable (by simp) (z.val.1, (q, v))).hasFDerivAt
  have h := congrArg (fun A => A u) (hf.comp v hi).fderiv
  change fderiv ℝ (fun w : Space => formula m k (z.val.1, (q, w))) v u =
    m * (v 0 * u 0 + v 1 * u 1)
  calc
    _ = fderiv ℝ (formula m k) (z.val.1, (q, v)) (0, (0, u)) := by
      convert! h using 1
    _ = _ := by rw [formula_fderiv]; simp

/-- Rotational Noether momentum is the planar angular momentum. -/
theorem noetherMomentum_eq_angularMomentum (m k : ℝ) (z : domain.Point) :
    (lagrangian m k).noetherMomentum rotationField z =
      m * ((show Space from z.val.2.proj) 0 * (show Space from z.val.2.snd) 1 -
        (show Space from z.val.2.proj) 1 * (show Space from z.val.2.snd) 0) := by
  rw [Lagrangian.noetherMomentum, momentum_apply]
  change m * ((show Space from z.val.2.snd) 0 * rotation (show Space from z.val.2.proj) 0 +
    (show Space from z.val.2.snd) 1 * rotation (show Space from z.val.2.proj) 1) = _
  rw [rotation_zero, rotation_one]
  ring

/-- Angular momentum is conserved by the oscillator's stationary-action motions. -/
theorem angularMomentum_conserved (m k : ℝ) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) (hγ : (model m k).IsMotion γ) (s t : I.Point) :
    m * ((show Space from γ.history s) 0 * (show Space from γ.history.velocity s) 1 -
      (show Space from γ.history s) 1 * (show Space from γ.history.velocity s) 0) =
    m * ((show Space from γ.history t) 0 * (show Space from γ.history.velocity t) 1 -
      (show Space from γ.history t) 1 * (show Space from γ.history.velocity t) 0) := by
  have h := (lagrangian m k).noether_momentum_constant_inChart rotationField
    (rotationField_smooth.of_le (by simp)) γ hγ (Cartesian.chart 2)
    (fun _ => Set.mem_univ _) (fun z _ => rotation_invariant m k z) s t
  simp only [noetherMomentum_eq_angularMomentum] at h
  convert! h using 1

/-- Infinitesimal translation by a constant Cartesian vector. -/
def translationField (u : Space) : VectorField configuration := fun _ => u

theorem translationField_smooth (u : Space) :
    ContMDiff configuration.model configuration.model.tangent ∞
      (fun q => (⟨q, translationField u q⟩ : configuration.KinematicState)) := by
  have hflat : ContMDiff 𝓘(ℝ, Space × Space) 𝓘(ℝ, Space).tangent ∞
      (fun p : Space × Space => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, Space) Space)) := by
    convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, Space)) (n := ∞)) using 1
    exact modelWithCornersSelf_prod
  exact hflat.comp (contMDiff_id.prodMk_space contMDiff_const)

theorem translationField_inChart (u : Space) :
    (Cartesian.chart 2).vectorFieldInChart (translationField u) = fun _ => u := by
  funext q
  have h := (Cartesian.chart 2).vectorFieldInChart_at (translationField u) q
    (Set.mem_univ _)
  change (Cartesian.chart 2).vectorFieldInChart (translationField u) q =
    mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (id : Space → Space) q u at h
  rw [mfderiv_id] at h
  convert! h using 1

/-- Removing the spring makes translations symmetries of the supplied Lagrangian. -/
theorem translation_invariant (m : ℝ) (u : Space) (z : domain.Point) :
    (lagrangian m 0).noetherVariation (translationField u) (Cartesian.chart 2) z = 0 := by
  simp only [Lagrangian.noetherVariation, lagrangian, Cartesian.lagrangian_inChart,
    translationField_inChart]
  let x : State := (Cartesian.chart 2).stateChart domain z
  change fderiv ℝ (formula m 0) x
    (0, (u, fderiv ℝ (fun _ : Space => u) x.2.1 x.2.2)) = 0
  rw [fderiv_const_apply]
  rw [formula_fderiv]
  simp

/-- Constant generators recover the conserved linear momenta of a free particle. -/
theorem linearMomentum_conserved (m : ℝ) (u : Space) {I : TimeInterval}
    (γ : AdmissibleHistory domain I) (hγ : (model m 0).IsMotion γ) (s t : I.Point) :
    m * ((show Space from γ.history.velocity s) 0 * u 0 +
      (show Space from γ.history.velocity s) 1 * u 1) =
      m * ((show Space from γ.history.velocity t) 0 * u 0 +
        (show Space from γ.history.velocity t) 1 * u 1) := by
  have h := (lagrangian m 0).noether_momentum_constant_inChart (translationField u)
    ((translationField_smooth u).of_le (by simp)) γ hγ (Cartesian.chart 2)
    (fun _ => Set.mem_univ _) (fun z _ => translation_invariant m u z) s t
  simp only [Lagrangian.noetherMomentum, momentum_apply, translationField] at h
  convert! h using 1

end AOCM.NoetherOscillator
