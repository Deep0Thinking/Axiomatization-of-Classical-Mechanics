/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Dynamics
public import AOCM.Kinematics.StateDerivative
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The coordinate equation of motion

The equivalence uses the derivative of the induced state chart, with its
injectivity proved in `AOCM.Coordinates.StateChart`. No separate coordinate motion predicate
is substituted for the manuscript's manifold motion predicate.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

namespace IntervalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : TimeInterval}

set_option backward.isDefEq.respectTransparency false in
/-- A continuous linear observation commutes with the derivative of a history. -/
theorem linearMap_mfderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : I.Point → E) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f)
    (L : E →L[ℝ] F) (t : I.Point) :
    L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (L ∘ f) t (1 : ℝ) := by
  have h := mfderiv_comp t ((L.contMDiff (n := ∞)).mdifferentiable (by simp) (f t))
    ((hf t).mdifferentiableAt (by norm_num))
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact (congrArg (fun A => A (1 : ℝ)) h).symm

/-- Apply a fixed continuous linear map to a coordinate history. -/
def mapHistory {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : History I E) : History I F :=
  ⟨fun t => L (ξ t), L.contMDiff.comp ξ.contMDiff⟩

set_option backward.isDefEq.respectTransparency false in
/-- A fixed linear observation commutes with the actual history velocity. -/
theorem mapHistory_velocity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : History I E) (t : I.Point) :
    velocity (mapHistory L ξ) t = L (velocity ξ t) :=
  (linearMap_mfderiv ξ (ξ.contMDiff.of_le (by norm_num)) L t).symm

set_option backward.isDefEq.respectTransparency false in
/-- A fixed linear observation commutes with the actual history acceleration. -/
theorem mapHistory_acceleration {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : History I E) (t : I.Point) :
    acceleration (mapHistory L ξ) t = L (acceleration ξ t) := by
  have hv : velocity (mapHistory L ξ) = L ∘ velocity ξ := funext (mapHistory_velocity L ξ)
  unfold acceleration
  rw [hv]
  exact (linearMap_mfderiv (velocity ξ) (velocity_contMDiff ξ) L t).symm

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic rate agrees with the derivative of the canonical interval extension. -/
theorem rate_eq_deriv (f : I.Point → E) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f)
    (t : I.Point) : rate f t = deriv (I.extend f) t.val := by
  unfold rate
  rw [← I.mfderiv_extend f t (hf t), mfderiv_eq_fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Time differentiation commutes with subtraction of C¹ histories. -/
theorem rate_sub (f g : I.Point → E)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f) (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 g)
    (t : I.Point) : rate (fun s => f s - g s) t = rate f t - rate g t := by
  unfold rate
  erw [mfderiv_sub ((hf t).mdifferentiableAt (by norm_num))
    ((hg t).mdifferentiableAt (by norm_num))]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate acceleration of a difference is the difference of accelerations. -/
theorem acceleration_sub (γ δ : IntervalCoordinates.History I E) (t : I.Point) :
    IntervalCoordinates.acceleration
      (⟨fun s => γ s - δ s, γ.contMDiff.sub δ.contMDiff⟩ : IntervalCoordinates.History I E) t =
      IntervalCoordinates.acceleration γ t - IntervalCoordinates.acceleration δ t := by
  let η : IntervalCoordinates.History I E := ⟨fun s => γ s - δ s, γ.contMDiff.sub δ.contMDiff⟩
  have hv : IntervalCoordinates.velocity η =
      fun s => IntervalCoordinates.velocity γ s - IntervalCoordinates.velocity δ s := by
    funext s
    exact IntervalCoordinates.rate_sub γ δ (γ.contMDiff.of_le (by norm_num))
      (δ.contMDiff.of_le (by norm_num)) s
  change IntervalCoordinates.acceleration η t = _
  unfold IntervalCoordinates.acceleration
  rw [hv]
  exact IntervalCoordinates.rate_sub (IntervalCoordinates.velocity γ) (IntervalCoordinates.velocity δ)
    (IntervalCoordinates.velocity_contMDiff γ) (IntervalCoordinates.velocity_contMDiff δ) t

set_option backward.isDefEq.respectTransparency false in
/-- The product rule for a continuous bilinear observation of two C¹ histories. -/
theorem rate_bilinear {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    (f : I.Point → E) (g : I.Point → F)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f) (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 g)
    (t : I.Point) :
    rate (fun s => B (f s) (g s)) t = B (rate f t) (g t) + B (f t) (rate g t) := by
  have hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, G) 1 (fun s => B (f s) (g s)) :=
    (B.contMDiff.comp hf).clm_apply hg
  rw [rate_eq_deriv _ hb]
  have he : I.extend (fun s => B (f s) (g s)) =
      fun s => B (I.extend f s) (I.extend g s) := by
    funext s
    simp only [TimeInterval.extend]
    split <;> rfl
  rw [he]
  have hf' := ((I.contMDiffAt_extend_iff f t).mpr (hf t)).contDiffAt.differentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hg' := ((I.contMDiffAt_extend_iff g t).mpr (hg t)).contDiffAt.differentiableAt
    (by norm_num : (1 : ℕ∞ω) ≠ 0)
  rw [(B.hasDerivAt_of_bilinear (fun _ => hf'.hasDerivAt) (fun _ => hg'.hasDerivAt)).deriv,
    I.extend_apply, I.extend_apply, ← rate_eq_deriv f hf, ← rate_eq_deriv g hg]
  exact add_comm _ _

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic derivative of a coordinate state history on its time interval. -/
theorem stateHistory_mfderiv (ξ : History I E) (t : I.Point) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coordinates.State E) (stateHistory ξ) t (1 : ℝ) =
      (1, (velocity ξ t, acceleration ξ t)) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coordinates.State E) 1 (stateHistory ξ) :=
    contMDiff_subtype_val.prodMk_space
      ((ξ.contMDiff.of_le (by norm_num)).prodMk_space (velocity_contMDiff ξ))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have h := linearMap_mfderiv (stateHistory ξ) hs (ContinuousLinearMap.fst ℝ ℝ (E × E)) t
    change _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I.Point → ℝ) t (1 : ℝ) at h
    rw [(I.hasMFDerivAt_val t).mfderiv] at h
    exact h
  · exact linearMap_mfderiv (stateHistory ξ) hs
      ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) t
  · exact linearMap_mfderiv (stateHistory ξ) hs
      ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ ℝ (E × E))) t

end IntervalCoordinates

namespace ConfigurationChart

variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)
  {D : EvolutionDomain Q} {I : TimeInterval}

/-- C² chart regularity used when transporting configuration histories. -/
theorem smooth_two : ContMDiffOn Q.model 𝓘(ℝ, Q.ModelSpace) 2 φ.chart φ.chart.source :=
  (contMDiffOn_infty.mp φ.smooth) 2

/-- The coordinate configuration history on the original time interval. -/
def coordinateHistory (γ : AdmissibleHistory D I)
    (hγ : ∀ t, γ.history t ∈ φ.chart.source) : IntervalCoordinates.History I Q.ModelSpace :=
  γ.history.inCoordinates φ.chart φ.smooth_two hγ

theorem coordinateHistory_state (γ : AdmissibleHistory D I)
    (hγ : ∀ t, γ.history t ∈ φ.chart.source) :
    IntervalCoordinates.stateHistory (φ.coordinateHistory γ hγ) =
      φ.stateChart D ∘ γ.stateHistory := by
  funext t
  exact γ.history.inCoordinates_state φ.chart φ.smooth_two hγ t

set_option backward.isDefEq.respectTransparency false in
/-- Chart differentiation of the state history gives the expected three components. -/
theorem stateHistory_derivative (γ : AdmissibleHistory D I)
    (hγ : ∀ t, γ.history t ∈ φ.chart.source) (t : I.Point) :
    φ.stateDerivative (γ.stateHistory t)
      (mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel γ.stateHistory t (1 : ℝ)) =
        (1, (IntervalCoordinates.velocity (φ.coordinateHistory γ hγ) t,
          IntervalCoordinates.acceleration (φ.coordinateHistory γ hγ) t)) := by
  have hc := mfderiv_comp t
    ((φ.stateChart_contMDiffAt (γ.stateHistory t) (hγ t)).mdifferentiableAt (by simp))
    ((γ.stateHistory_contMDiff t).mdifferentiableAt (by norm_num))
  have h := IntervalCoordinates.stateHistory_mfderiv (φ.coordinateHistory γ hγ) t
  rw [φ.coordinateHistory_state γ hγ, hc] at h
  exact h

/-- Coordinate motion criterion (`prop:coordinate-motion`): the intrinsic motion equation is equivalent to its
second-order coordinate equation, on any nonempty open time interval. -/
theorem isMotion_iff_coordinate_equation (Γ : SecondOrderField D)
    (γ : AdmissibleHistory D I) (hγ : ∀ t, γ.history t ∈ φ.chart.source) :
    γ.IsMotion Γ ↔ ∀ t : I.Point,
      IntervalCoordinates.acceleration (φ.coordinateHistory γ hγ) t =
        φ.acceleration Γ (φ.coordinateState (γ.stateHistory t) (hγ t)) := by
  change (∀ t, _) ↔ _
  apply forall_congr'
  intro t
  have hs := φ.stateHistory_derivative γ hγ t
  have hΓ := φ.stateDerivative_eq Γ (γ.stateHistory t) (hγ t)
  have hv : (φ.stateChart D (γ.stateHistory t)).2.2 =
      IntervalCoordinates.velocity (φ.coordinateHistory γ hγ) t :=
    (γ.history.inCoordinates_velocity φ.chart φ.smooth_two hγ t).symm
  constructor
  · intro h
    rw [h, hΓ] at hs
    exact (congrArg (fun s : Coordinates.State Q.ModelSpace => s.2.2) hs).symm
  · intro h
    apply φ.stateChart_derivative_injective D (γ.stateHistory t) (hγ t)
    change φ.stateDerivative _ _ = φ.stateDerivative _ _
    rw [hs, hΓ, hv, h]

end ConfigurationChart

end AOCM

namespace AOCM.ConfigurationChart

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- The real extension of the coordinate state curve has the chart derivative of the original intrinsic state tangent. -/
theorem extendedStateHistory_deriv (φ : ConfigurationChart Q) {I : TimeInterval}
    (γ : AdmissibleHistory D I) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) :
    deriv (fun s : ℝ => φ.stateChart D (I.extend γ.stateHistory s)) t =
      φ.stateDerivative (γ.stateHistory t) (γ.stateTangent t) := by
  have hχ : MDifferentiableAt Q.evolutionModel 𝓘(ℝ,Coordinates.State Q.ModelSpace)
      (φ.stateChart D) (I.extend γ.stateHistory t) := by
    simpa only [I.extend_apply] using
      (φ.stateChart_contMDiffAt (γ.stateHistory t) hφ).mdifferentiableAt (by simp)
  have hs := ((I.contMDiffAt_extend_iff γ.stateHistory t).mpr
    (γ.stateHistory_contMDiff t)).mdifferentiableAt (by norm_num)
  have h := mfderiv_comp_apply (t:ℝ) hχ hs (1:ℝ)
  rw [mfderiv_eq_fderiv,I.mfderiv_extend γ.stateHistory t (γ.stateHistory_contMDiff t)] at h
  convert! h using 1
  exact congrArg (fun z : D.Point => mfderiv Q.evolutionModel
    𝓘(ℝ,Coordinates.State Q.ModelSpace) (φ.stateChart D) z (γ.stateTangent t))
    (I.extend_apply γ.stateHistory t).symm

/-- The extended coordinate state derivative has unit time component and configuration component equal to coordinate velocity. -/
theorem extendedStateHistory_deriv_components (φ : ConfigurationChart Q) {I : TimeInterval}
    (γ : AdmissibleHistory D I) (t : I.Point) (hφ : γ.history t ∈ φ.chart.source) :
    (deriv (fun s : ℝ => φ.stateChart D (I.extend γ.stateHistory s)) t).1 = 1 ∧
    (deriv (fun s : ℝ => φ.stateChart D (I.extend γ.stateHistory s)) t).2.1 =
      (φ.stateChart D (γ.stateHistory t)).2.2 := by
  rw [extendedStateHistory_deriv φ γ t hφ]
  constructor
  · rw [φ.stateDerivative_time (γ.stateHistory t) hφ,γ.stateTangent_time]
  · rw [φ.stateDerivative_configuration (γ.stateHistory t) hφ,γ.stateTangent_configuration]
    rfl

end AOCM.ConfigurationChart
