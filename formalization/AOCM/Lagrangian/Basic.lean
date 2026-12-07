/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Dynamics
public import AOCM.Geometry.Connection.CoordinateFrame
public import AOCM.Geometry.MassMetric
public import AOCM.Kinematics.ScalarDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lagrangians, fiber derivatives, action and fixed-endpoint variations

The extension outside an open evolution domain is only a device for using total
functions in derivatives and integrals. All asserted derivatives and variations
are evaluated inside the original domain. Stationarity is defined variationally,
not by the Euler–Lagrange equation that is subsequently related to it.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

abbrev Lagrangian {Q : ConfigurationManifold} (D : EvolutionDomain Q) :=
  ContMDiffMap Q.evolutionModel 𝓘(ℝ, ℝ) D.Point ℝ ∞

namespace Lagrangian

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- A total representative agreeing with L on its open domain. -/
def extend (z : Q.EvolutionSpace) : ℝ := by
  classical
  exact if h : z ∈ D.openSet then L ⟨z, h⟩ else 0

@[simp] theorem extend_at (z : D.Point) : L.extend z.val = L z := by
  simp [extend, z.property]

/-- The velocity-fiber restriction at fixed time and configuration. -/
def fiberFunction (t : ℝ) (q : Q.Carrier) (v : Q.Velocity q) : ℝ :=
  L.extend (Q.state t q v)

/-- The total representative is smooth at every admitted state. -/
theorem extend_contMDiffAt (z : D.Point) :
    ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) ∞ L.extend z.val := by
  have h : ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) ∞ (fun w : D.Point => L.extend w.val) z := by
    simpa only [L.extend_at] using L.contMDiff z
  exact contMDiffAt_subtype_iff.mp h

/-- Smoothness in the actual velocity fiber follows locally from the open evolution domain. -/
theorem fiberFunction_contDiffAt (z : D.Point) :
    letI : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
      inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
    letI : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
      inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
    ContDiffAt ℝ ∞ (L.fiberFunction (D.time z) (D.configuration z)) (D.velocity z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  let q := D.configuration z
  have hv : ContMDiff 𝓘(ℝ, Q.Velocity q) Q.model.tangent ∞
      (fun v : Q.Velocity q => (⟨q, v⟩ : Q.KinematicState)) := by
    intro v
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_const, ?_⟩
    let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) q
    have hq : q ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    change ContMDiffAt 𝓘(ℝ, Q.Velocity q) 𝓘(ℝ, Q.ModelSpace) ∞
      (fun w : Q.Velocity q => (e ⟨q, w⟩).2) v
    have he : (fun w : Q.Velocity q => (e ⟨q, w⟩).2) =
        (e.continuousLinearMapAt ℝ q : Q.Velocity q → Q.ModelSpace) := by
      funext w
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hq w).symm
    rw [he]
    exact (e.continuousLinearMapAt ℝ q).contMDiff (n := ∞) v
  have hs : ContMDiff 𝓘(ℝ, Q.Velocity q) Q.evolutionModel ∞
      (Q.state (D.time z) q) := contMDiff_const.prodMk hv
  exact ((L.extend_contMDiffAt z).comp (D.velocity z) (hs (D.velocity z))).contDiffAt

/-- The actual Fréchet differential in the velocity fiber. -/
def momentum (z : D.Point) : Q.Covector (D.configuration z) :=
  fderiv ℝ (L.fiberFunction (D.time z) (D.configuration z)) (D.velocity z)

/-- In a tangent-bundle trivialization, the fiber function is jointly smooth near an admitted state. -/
theorem fiberFunction_inTrivialization_contMDiffAt
    (e : Bundle.Trivialization Q.ModelSpace (Bundle.TotalSpace.proj : Q.KinematicState → Q.Carrier))
    [MemTrivializationAtlas e] (z : D.Point) (hz : D.configuration z ∈ e.baseSet) :
    ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace)) 𝓘(ℝ, ℝ) ∞
      (fun p : D.Point × Q.ModelSpace =>
        L.fiberFunction (D.time p.1) (D.configuration p.1)
          (e.symmL ℝ (D.configuration p.1) p.2)) (z, (e z.val.2).2) := by
  have hq : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace)) Q.model ∞
      (fun p : D.Point × Q.ModelSpace => D.configuration p.1) (z, (e z.val.2).2) :=
    (D.configuration_smooth.comp contMDiff_fst) _
  have hA := (e.contMDiffAt_symmL (IB := Q.model) (n := ∞) hz).comp
    (z, (e z.val.2).2) hq
  have hw : ContMDiffAt (Q.evolutionModel.prod 𝓘(ℝ, Q.ModelSpace))
      (Q.model.prod 𝓘(ℝ, Q.ModelSpace)) ∞
      (fun p : D.Point × Q.ModelSpace => (⟨D.configuration p.1, p.2⟩ :
        Bundle.TotalSpace Q.ModelSpace (Bundle.Trivial Q.Carrier Q.ModelSpace)))
      (z, (e z.val.2).2) := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hq, ?_⟩
    convert! (contMDiffAt_snd (I := Q.evolutionModel) (J := 𝓘(ℝ, Q.ModelSpace))) using 1
  have hv := hA.clm_bundle_apply hw
  have hs := ((D.time_smooth.comp contMDiff_fst) (z, (e z.val.2).2)).prodMk hv
  apply (L.extend_contMDiffAt z).comp_of_eq hs
  change Q.state (D.time z) (D.configuration z)
    (e.symmL ℝ (D.configuration z) (e z.val.2).2) = z.val
  rw [e.symmL_apply hz]
  change Q.state z.val.1 z.val.2.proj (e.symm z.val.2.proj (e z.val.2).2) = z.val
  rw [e.symm_proj_apply z.val.2 hz]
  rfl

/-- The derivative in trivialized velocity coordinates is the actual momentum covector in those coordinates. -/
theorem momentum_inTrivialization
    (e : Bundle.Trivialization Q.ModelSpace (Bundle.TotalSpace.proj : Q.KinematicState → Q.Carrier))
    [MemTrivializationAtlas e] (z : D.Point) (hz : D.configuration z ∈ e.baseSet) :
    fderiv ℝ (fun w : Q.ModelSpace => L.fiberFunction (D.time z) (D.configuration z)
      (e.symmL ℝ (D.configuration z) w)) (e z.val.2).2 =
        (L.momentum z).comp (e.symmL ℝ (D.configuration z)) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  have hv : e.symmL ℝ (D.configuration z) (e z.val.2).2 = D.velocity z := by
    change e.symmL ℝ z.val.2.proj (e z.val.2).2 = z.val.2.snd
    have hz' : z.val.2.proj ∈ e.baseSet := hz
    rw [e.symmL_apply (R := ℝ) hz', e.symm_proj_apply z.val.2 hz']
  have hf : HasFDerivAt (L.fiberFunction (D.time z) (D.configuration z)) (L.momentum z)
      (e.symmL ℝ (D.configuration z) (e z.val.2).2) := by
    rw [hv]
    exact ((L.fiberFunction_contDiffAt z).differentiableAt (by simp)).hasFDerivAt
  exact (hf.comp (e z.val.2).2 (e.symmL ℝ (D.configuration z)).hasFDerivAt).fderiv

/-- Canonical momentum is a smooth covector family on the original evolution domain. -/
theorem momentum_smooth : ContMDiff Q.evolutionModel Q.cotangentModel ∞
    (fun z : D.Point => (⟨D.configuration z, L.momentum z⟩ : Q.CotangentBundle)) := by
  intro z₀
  let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) (D.configuration z₀)
  have hz₀ : D.configuration z₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv : ContMDiff Q.evolutionModel Q.model.tangent ∞ (fun z : D.Point => z.val.2) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hw := ((e.contMDiffAt_iff (f := fun z : D.Point => z.val.2)
    (x₀ := z₀) (e.mem_source.mpr hz₀)).mp (hv z₀)).2
  have hf := L.fiberFunction_inTrivialization_contMDiffAt e z₀ hz₀
  have hd := hf.mfderiv
    (fun z w => L.fiberFunction (D.time z) (D.configuration z)
      (e.symmL ℝ (D.configuration z) w))
    (fun z => (e z.val.2).2) hw (m := ∞) (by simp)
  rw [inTangentCoordinates_model_space] at hd
  simp only [mfderiv_eq_fderiv] at hd
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨D.configuration_smooth z₀, ?_⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt
    (e.open_baseSet.mem_nhds hz₀)] with z hz
  rw [L.momentum_inTrivialization e z hz]
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ
    (D.configuration z) ∘L (L.momentum z).comp (e.symmL ℝ (D.configuration z)) = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

/-- The second velocity-fiber derivative, as a bilinear map. -/
def velocityHessian (z : D.Point) :
    Q.Velocity (D.configuration z) →L[ℝ] Q.Covector (D.configuration z) :=
  fderiv ℝ (fderiv ℝ (L.fiberFunction (D.time z) (D.configuration z))) (D.velocity z)

/-- Finite-dimensional invertibility, without a positivity condition. -/
def IsRegular : Prop := ∀ z, Function.Bijective (L.velocityHessian z)

/-- A Lagrangian is singular exactly when it is not regular. -/
def IsSingular : Prop := ¬ L.IsRegular

/-- Partial time derivative holds both the configuration and velocity fixed. -/
def timeDerivative (z : D.Point) : ℝ :=
  deriv (fun t => L.extend (Q.state t (D.configuration z) (D.velocity z))) (D.time z)

/-- For a paper history use its total extension from the open interval. -/
def action (a b : ℝ) (γ : ℝ → Q.Carrier) : ℝ :=
  ∫ t in a..b, L.extend (Q.state t (γ t) (mfderiv 𝓘(ℝ, ℝ) Q.model γ t (1 : ℝ)))

/-- The total map represents a C² extension to an open
neighborhood of the parameter strip, exactly as required in the paper. -/
structure Variation {I : TimeInterval} (γ : AdmissibleHistory D I) (a b : ℝ) where
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  toFun : ℝ × ℝ → Q.Carrier
  neighborhood : Set (ℝ × ℝ)
  open_neighborhood : IsOpen neighborhood
  strip_subset : Set.Ioo (-epsilon) epsilon ×ˢ Set.Icc a b ⊆ neighborhood
  regular : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Q.model 2 toFun neighborhood
  initial : ∀ t ∈ Set.Icc a b, toFun (0, t) = I.extend γ.history t
  endpoints : ∀ e ∈ Set.Ioo (-epsilon) epsilon,
    toFun (e, a) = I.extend γ.history a ∧ toFun (e, b) = I.extend γ.history b
  admitted : ∀ e ∈ Set.Ioo (-epsilon) epsilon, ∀ t ∈ Set.Icc a b,
    Q.state t (toFun (e, t))
      (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => toFun (e, s)) t (1 : ℝ)) ∈ D.openSet

namespace Variation

variable {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Variation γ a b)

/-- Each fixed-parameter curve is C² on its open slice of the variation neighborhood. -/
theorem slice_contMDiffOn (e : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) Q.model 2 (fun t => V.toFun (e, t))
      ((fun t => (e, t)) ⁻¹' V.neighborhood) :=
  V.regular.comp (contMDiff_const.prodMk_space contMDiff_id).contMDiffOn (fun _ ht => ht)

/-- The open neighborhood gives ordinary C² regularity, including at the segment endpoints. -/
theorem slice_contMDiffAt {e t : ℝ} (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon)
    (ht : t ∈ Set.Icc a b) :
    ContMDiffAt 𝓘(ℝ, ℝ) Q.model 2 (fun s => V.toFun (e, s)) t :=
  (V.slice_contMDiffOn e).contMDiffAt
    ((V.open_neighborhood.preimage (continuous_const.prodMk continuous_id)).mem_nhds
      (V.strip_subset ⟨he, ht⟩))

/-- The actual position–velocity lift of every allowed variation curve is continuous. -/
theorem state_continuousOn {e : ℝ} (he : e ∈ Set.Ioo (-V.epsilon) V.epsilon) :
    ContinuousOn
      (fun t => Q.state t (V.toFun (e, t))
        (mfderiv 𝓘(ℝ, ℝ) Q.model (fun s => V.toFun (e, s)) t (1 : ℝ))) (Set.Icc a b) :=
  (Q.curveState_contMDiffOn
    (V.open_neighborhood.preimage (continuous_const.prodMk continuous_id))
    (V.slice_contMDiffOn e)).continuousOn.mono (fun _ ht => V.strip_subset ⟨he, ht⟩)

end Variation

/-- Every allowed compact-segment variation has zero first variation. -/
def IsStationary {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet →
    ∀ V : Variation γ a b,
      deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 = 0

/-- The coordinate expression is evaluated only on the induced chart target. -/
def inChart (φ : ConfigurationChart Q) : Coordinates.State Q.ModelSpace → ℝ :=
  L ∘ (φ.stateChart D).symm

/-- Configuration and velocity partials are actual differentials applied to coordinate axes. -/
def partialX (φ : ConfigurationChart Q) (i : Fin Q.dim) (z : Coordinates.State Q.ModelSpace) : ℝ :=
  fderiv ℝ (L.inChart φ) z (0, (EuclideanSpace.single i 1, 0))

def partialV (φ : ConfigurationChart Q) (i : Fin Q.dim) (z : Coordinates.State Q.ModelSpace) : ℝ :=
  fderiv ℝ (L.inChart φ) z (0, (0, EuclideanSpace.single i 1))

/-- The chart equation is imposed at each point in each chart source; openness
makes this equivalent to the paper's quantification over chart subintervals. -/
def SatisfiesEulerLagrange {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ (φ : ConfigurationChart Q) (t : I.Point), γ.history t ∈ φ.chart.source →
    ∀ i : Fin Q.dim,
      I.scalarDeriv (fun s => L.partialV φ i (φ.stateChart D (γ.stateHistory s))) t =
        L.partialX φ i (φ.stateChart D (γ.stateHistory t))

/-- A cyclic coordinate has vanishing configuration partial throughout the chart domain. -/
def IsCyclic (φ : ConfigurationChart Q) (i : Fin Q.dim) : Prop :=
  ∀ z ∈ (φ.stateChart D).target, L.partialX φ i z = 0

/-- Lagrangian energy is momentum paired with velocity, minus the Lagrangian. -/
def energy (z : D.Point) : ℝ := L.momentum z (D.velocity z) - L z

end Lagrangian
end AOCM
