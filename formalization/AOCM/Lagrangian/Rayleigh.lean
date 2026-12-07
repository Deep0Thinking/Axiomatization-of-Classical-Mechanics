/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.ForceComposition
public import AOCM.Lagrangian.Basic

/-!
# Rayleigh dissipation potentials and their force laws

A C² scalar potential on the admitted position–velocity states produces the
C¹ force minus its actual velocity-fiber differential. Nonnegativity alone
is not a dissipation theorem; power requires a separate derivative condition.
The quadratic specialization is developed separately.

## Usage and hypotheses

A C² `RayleighPotential` gives `F_R = −d_v R` and power `−d_v R(v)`.
Nonnegative `R` alone does not imply nonpositive power.
`RayleighQuadratic` proves `R(v) = ½B(v,v)`, `F_R = −B(v,·)` and
power `−2R(v)`. Positive semidefiniteness of `B` suffices for dissipation.
`Particles.rayleighPotential_force` identifies linear drag;
`HolonomicConstraint.pullRayleigh` preserves force and power under pullback.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- Fiber derivatives are expressed in the native Hom bundle.
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- A C² Rayleigh potential; a power sign is additional data, not implicit in the name. -/
abbrev RayleighPotential {Q : ConfigurationManifold} (D : EvolutionDomain Q) :=
  ContMDiffMap Q.evolutionModel 𝓘(ℝ, ℝ) D.Point ℝ 2

namespace RayleighPotential

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (R : RayleighPotential D)

/-- A total representative agreeing with R on its open domain. -/
def extend (z : Q.EvolutionSpace) : ℝ := by
  classical
  exact if h : z ∈ D.openSet then R ⟨z, h⟩ else 0

@[simp] theorem extend_at (z : D.Point) : R.extend z.val = R z := by
  simp [extend, z.property]

/-- The velocity-fiber restriction at fixed time and configuration. -/
def fiberFunction (t : ℝ) (q : Q.Carrier) (v : Q.Velocity q) : ℝ :=
  R.extend (Q.state t q v)

/-- The total representative is C² at every admitted state. -/
theorem extend_contMDiffAt (z : D.Point) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 2 R.extend z.val := by
  have h : ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 2 (fun w : D.Point => R.extend w.val) z := by
    simpa only [R.extend_at] using R.contMDiff z
  exact contMDiffAt_subtype_iff.mp h

/-- C² regularity in the actual velocity fiber follows locally from the open evolution domain. -/
theorem fiberFunction_contDiffAt (z : D.Point) :
    letI : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
      inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
    letI : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
      inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
    ContDiffAt ℝ 2 (R.fiberFunction (D.time z) (D.configuration z)) (D.velocity z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  let q := D.configuration z
  have hv : ContMDiff 𝓘(ℝ, Q.Velocity q) Q.model.tangent 2
      (fun v : Q.Velocity q => (⟨q, v⟩ : Q.KinematicState)) := by
    intro v
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_const, ?_⟩
    let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    change ContMDiffAt 𝓘(ℝ, Q.Velocity q) 𝓘(ℝ, Q.ModelSpace) 2
      (fun w : Q.Velocity q => (e ⟨q, w⟩).2) v
    have he : (fun w : Q.Velocity q => (e ⟨q, w⟩).2) =
        (e.continuousLinearMapAt ℝ q : Q.Velocity q → Q.ModelSpace) := by
      funext w
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hq w).symm
    rw [he]
    exact (e.continuousLinearMapAt ℝ q).contMDiff (n := 2) v
  have hs : ContMDiff 𝓘(ℝ, Q.Velocity q) Q.evolutionModel 2
      (Q.state (D.time z) q) := contMDiff_const.prodMk hv
  exact ((R.extend_contMDiffAt z).comp (D.velocity z) (hs (D.velocity z))).contDiffAt

/-- The actual differential in the velocity fiber, holding time and position fixed. -/
def fiberDerivative (z : D.Point) : Q.Covector (D.configuration z) :=
  fderiv ℝ (R.fiberFunction (D.time z) (D.configuration z)) (D.velocity z)

/-- In a tangent-bundle trivialization, the fiber function is jointly C² near an admitted state. -/
theorem fiberFunction_inTrivialization_contMDiffAt
    (e : Bundle.Trivialization Q.ModelSpace (Bundle.TotalSpace.proj : Q.KinematicState → Q.Carrier))
    [MemTrivializationAtlas e] (z : D.Point) (hz : D.configuration z ∈ e.baseSet) :
    ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace)) 𝓘(ℝ, ℝ) 2
      (fun p : D.Point × Q.ModelSpace =>
        R.fiberFunction (D.time p.1) (D.configuration p.1)
          (e.symmL ℝ (D.configuration p.1) p.2)) (z, (e z.val.2).2) := by
  have hq : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace)) Q.model 2
      (fun p : D.Point × Q.ModelSpace => D.configuration p.1) (z, (e z.val.2).2) :=
    ((D.configuration_smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
      contMDiff_fst) _
  have hA := (e.contMDiffAt_symmL (IB := Q.model) (n := 2) hz).comp
    (z, (e z.val.2).2) hq
  have hw : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace))
      (Q.model.prod 𝓘(ℝ, Q.ModelSpace)) 2
      (fun p : D.Point × Q.ModelSpace => (⟨D.configuration p.1, p.2⟩ :
        Bundle.TotalSpace Q.ModelSpace (Bundle.Trivial Q.Carrier Q.ModelSpace)))
      (z, (e z.val.2).2) := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hq, ?_⟩
    convert! (contMDiffAt_snd (I := Q.evolutionModel) (J := 𝓘(ℝ, Q.ModelSpace))) using 1
  have hv := hA.clm_bundle_apply hw
  have hs := (((D.time_smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
    contMDiff_fst) (z, (e z.val.2).2)).prodMk hv
  apply (R.extend_contMDiffAt z).comp_of_eq hs
  change Q.state (D.time z) (D.configuration z)
    (e.symmL ℝ (D.configuration z) (e z.val.2).2) = z.val
  rw [e.symmL_apply hz]
  change Q.state z.val.1 z.val.2.proj (e.symm z.val.2.proj (e z.val.2).2) = z.val
  rw [e.symm_proj_apply z.val.2 hz]
  rfl

/-- Trivialized velocity differentiation gives the coordinates of the actual fiber derivative. -/
theorem fiberDerivative_inTrivialization
    (e : Bundle.Trivialization Q.ModelSpace (Bundle.TotalSpace.proj : Q.KinematicState → Q.Carrier))
    [MemTrivializationAtlas e] (z : D.Point) (hz : D.configuration z ∈ e.baseSet) :
    fderiv ℝ (fun w : Q.ModelSpace => R.fiberFunction (D.time z) (D.configuration z)
      (e.symmL ℝ (D.configuration z) w)) (e z.val.2).2 =
        (R.fiberDerivative z).comp (e.symmL ℝ (D.configuration z)) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  have hv : e.symmL ℝ (D.configuration z) (e z.val.2).2 = D.velocity z := by
    change e.symmL ℝ z.val.2.proj (e z.val.2).2 = z.val.2.snd
    have hz' : z.val.2.proj ∈ e.baseSet := hz
    rw [e.symmL_apply (R := ℝ) hz', e.symm_proj_apply z.val.2 hz']
  have hf : HasFDerivAt (R.fiberFunction (D.time z) (D.configuration z)) (R.fiberDerivative z)
      (e.symmL ℝ (D.configuration z) (e z.val.2).2) := by
    rw [hv]
    exact ((R.fiberFunction_contDiffAt z).differentiableAt (by simp)).hasFDerivAt
  exact (hf.comp (e z.val.2).2 (e.symmL ℝ (D.configuration z)).hasFDerivAt).fderiv

/-- A C² dissipation potential has a C¹ velocity-fiber differential. -/
theorem fiberDerivative_regular : ContMDiff Q.evolutionModel Q.cotangentModel 1
    (fun z : D.Point => (⟨D.configuration z, R.fiberDerivative z⟩ : Q.CotangentBundle)) := by
  intro z₀
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z₀)
  have hz₀ : D.configuration z₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv : ContMDiff Q.evolutionModel Q.model.tangent 2 (fun z : D.Point => z.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hw := ((e.contMDiffAt_iff (f := fun z : D.Point => z.val.2)
    (x₀ := z₀) (e.mem_source.mpr hz₀)).mp (hv z₀)).2
  have hf := R.fiberFunction_inTrivialization_contMDiffAt e z₀ hz₀
  have hd := hf.mfderiv
    (fun z w => R.fiberFunction (D.time z) (D.configuration z)
      (e.symmL ℝ (D.configuration z) w))
    (fun z => (e z.val.2).2) (hw.of_le (by norm_num)) (m := 1) (by norm_num)
  rw [inTangentCoordinates_model_space] at hd
  simp only [mfderiv_eq_fderiv] at hd
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨D.configuration_smooth.of_le (by simp) z₀, ?_⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt
    (e.open_baseSet.mem_nhds hz₀)] with z hz
  rw [R.fiberDerivative_inTrivialization e z hz]
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ
    (D.configuration z) ∘L (R.fiberDerivative z).comp (e.symmL ℝ (D.configuration z)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- Rayleigh's force is the negative velocity-fiber derivative. -/
def force : GeneralizedForceLaw D where
  toFun z := -R.fiberDerivative z
  regular := by
    intro z
    have h := (contMDiffAt_hom_bundle _).mp (R.fiberDerivative_regular z)
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨h.1, ?_⟩
    convert! h.2.neg using 1
    funext y
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.neg_comp]

/-- Rayleigh power is the negative radial velocity derivative. -/
theorem force_power (z : D.Point) :
    R.force.power z = -R.fiberDerivative z (D.velocity z) := rfl

/-- A nonnegative radial velocity derivative makes the force dissipative. -/
theorem force_power_nonpos (z : D.Point)
    (h : 0 ≤ R.fiberDerivative z (D.velocity z)) : R.force.power z ≤ 0 := by
  rw [R.force_power]
  exact neg_nonpos.mpr h

end RayleighPotential
end AOCM
