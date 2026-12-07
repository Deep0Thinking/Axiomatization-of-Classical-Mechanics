/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.FirstIntegral
public import AOCM.Models.Cartesian
public import AOCM.Reference.Changes

/-!
# Flat reference motion and Cartesian changes of description
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace IntervalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : TimeInterval}

theorem rate_zero_iff_constant (f : I.Point → E)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f) :
    (∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ) = 0) ↔ ∀ s t, f s = f t := by
  constructor
  · intro hd s t
    have hreg (x : I.Point) : DifferentiableAt ℝ (I.extend f) x :=
      (((I.contMDiffAt_extend_iff f x).mpr (hf x)).contDiffAt).differentiableAt (by norm_num)
    have hder (x : I.Point) : deriv (I.extend f) x = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f x (1 : ℝ) := by
      rw [← I.mfderiv_extend f x (hf x), mfderiv_eq_fderiv]
      rfl
    have h := I.openSet.isOpen.is_const_of_deriv_eq_zero I.ordConnected.isPreconnected
      (fun x hx => (hreg ⟨x, hx⟩).differentiableWithinAt)
      (fun x hx => (hder ⟨x, hx⟩).trans (hd ⟨x, hx⟩)) s.property t.property
    simpa only [I.extend_apply] using h
  · intro hc t
    have he : f = fun _ => f t := funext (fun s => hc s t)
    rw [he, mfderiv_const]
    rfl

/-- On the original open interval, zero actual acceleration is exactly affine motion. -/
theorem acceleration_zero_iff_affine (ξ : History I E) :
    (∀ t, acceleration ξ t = 0) ↔ ∃ q u : E, ∀ t : I.Point, ξ t = q + t.val • u := by
  constructor
  · intro h
    have hv := (rate_zero_iff_constant (velocity ξ) (velocity_contMDiff ξ)).mp h
    let t₀ : I.Point := Classical.choice inferInstance
    let u := velocity ξ t₀
    let f : I.Point → E := fun t => ξ t - t.val • u
    have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : I.Point => t.val) := contMDiff_subtype_val
    have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f :=
      (ξ.contMDiff.of_le (by norm_num)).sub (ht.smul contMDiff_const)
    have hd (t : I.Point) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ) = 0 := by
      rw [← I.mfderiv_extend f t (hf t), mfderiv_eq_fderiv]
      change deriv (I.extend f) t.val = 0
      have he : I.extend f =ᶠ[𝓝 t.val] (fun s => I.extend ξ s - s • u) := by
        filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
        change I.extend f (⟨s, hs⟩ : I.Point) = _
        rw [I.extend_apply]
        change ξ ⟨s, hs⟩ - s • u = I.extend ξ (⟨s, hs⟩ : I.Point) - s • u
        rw [I.extend_apply]
      rw [he.deriv_eq]
      have hξ := (extend_contDiffAt ξ t).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
      calc
        _ = deriv (I.extend ξ) t.val - (1 : ℝ) • u :=
          (hξ.hasDerivAt.sub ((hasDerivAt_id t.val).smul_const u)).deriv
        _ = 0 := by rw [← velocity_eq_deriv, hv t t₀, one_smul, sub_self]
    have hc := (rate_zero_iff_constant f hf).mp hd
    refine ⟨f t₀, u, fun t => ?_⟩
    exact (sub_eq_iff_eq_add).mp (hc t t₀)
  · rintro ⟨q, u, h⟩ t
    rw [acceleration_eq_deriv]
    have he : I.extend ξ =ᶠ[𝓝 t.val] (fun s : ℝ => q + s • u) := by
      filter_upwards [I.openSet.isOpen.mem_nhds t.property] with s hs
      change I.extend ξ (⟨s, hs⟩ : I.Point) = _
      rw [I.extend_apply, h]
    rw [he.deriv.deriv_eq]
    have hd : deriv (fun s : ℝ => q + s • u) = fun _ => u := by
      funext s
      simpa using (((hasDerivAt_id s).smul_const u).const_add q).deriv
    rw [hd, deriv_const]

/-- An affine history of constant norm has zero velocity. -/
theorem affine_slope_eq_zero_of_constant_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : TimeInterval} (q u : E) (c : ℝ)
    (h : ∀ t : I.Point, ‖q + t.val • u‖ = c) : u = 0 := by
  let t₀ : I.Point := Classical.choice inferInstance
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp I.openSet.isOpen t₀.val t₀.property
  have hp : t₀.val + ε / 2 ∈ I.openSet := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    rw [abs_of_pos (by positivity)]
    linarith)
  have hm : t₀.val - ε / 2 ∈ I.openSet := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]
    rw [abs_of_pos (by positivity)]
    linarith)
  let p := q + t₀.val • u
  let w := (ε / 2) • u
  have he_plus : p + w = q + (t₀.val + ε / 2) • u := by dsimp [p, w]; module
  have he_minus : p - w = q + (t₀.val - ε / 2) • u := by dsimp [p, w]; module
  have hnorm := parallelogram_law_with_norm ℝ p w
  rw [he_plus, he_minus, h ⟨_, hp⟩, h ⟨_, hm⟩, show ‖p‖ = c from h t₀] at hnorm
  have hw : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  exact (smul_eq_zero.mp hw).resolve_left (ne_of_gt (by positivity : (0 : ℝ) < ε / 2))

end IntervalCoordinates

namespace Cartesian

/-- The Cartesian coordinate vectors are the constant standard basis vectors. -/
theorem coordinateVector_eq (n : ℕ) (i : Fin n) :
    (chart n).coordinateVector i = fun _ => EuclideanSpace.basisFun (Fin n) ℝ i := by
  funext q
  have h := (chart n).derivative_coordinateVector i q (Set.mem_univ _)
  change mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (id : Space n → Space n) (show Space n from q) _ = _ at h
  rw [mfderiv_id] at h
  exact h

/-- Ordinary differentiation is a covariant derivative on Cartesian space. -/
def coordinateCovariantDerivative (n : ℕ) :
    CovariantDerivative 𝓘(ℝ, Space n) (Space n)
      (TangentSpace 𝓘(ℝ, Space n) : Space n → Type _) where
  toFun := fun Y q => fderiv ℝ Y q
  isCovariantDerivativeOnUniv := by
    have hd {Y : Space n → Space n} {q : Space n}
        (hY : MDifferentiableAt 𝓘(ℝ, Space n) 𝓘(ℝ, Space n).tangent
          (fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, Space n) (Space n))) q) :
        DifferentiableAt ℝ Y q :=
      ((contMDiff_snd_tangentBundle_modelSpace (Space n) 𝓘(ℝ, Space n)
        (n := 1)).mdifferentiable (by norm_num) _ |>.comp q hY).differentiableAt
    constructor
    · intro Y Z q hY hZ _
      exact fderiv_add (hd hY) (hd hZ)
    · intro Y g q hY hg _
      convert! fderiv_smul hg.differentiableAt (hd hY) using 1
      rw [mvfderiv, mfderiv_eq_fderiv]
      rfl

/-- The standard flat connection, including its actual history acceleration. -/
theorem exists_flatConnection (n : ℕ) :
    ∃ conn : ReferenceConnection (configuration n),
      (∀ (Y : VectorField (configuration n)) (q : Space n),
        conn.cov Y q = fderiv ℝ (fun x : Space n => (show Space n from Y x)) q) ∧
      ∀ (I : TimeInterval) (γ : ConfigurationHistory (configuration n) I) (t : I.Point),
        conn.acceleration γ t = IntervalCoordinates.acceleration γ t := by
  let cov := coordinateCovariantDerivative n
  have hregular : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
    constructor
    constructor
    intro Y hY
    have h : ContDiff ℝ (∞ + 1) Y :=
      contMDiff_vectorSpace_iff_contDiff.mp (contMDiffOn_univ.mp hY)
    apply ContMDiff.contMDiffOn
    intro q
    apply (contMDiffAt_hom_bundle _).mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simp only [inCoordinates_tangent_bundle_core_model_space]
    convert! (h.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞ + 1)).contMDiff.contMDiffAt
      using 1
  have htorsion : cov.torsion = 0 := by
    apply cov.torsion_eq_zero_iff.mpr
    intro X Y q hX hY
    change fderiv ℝ Y q (X q) - fderiv ℝ X q (Y q) = _
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    rfl
  let conn : ReferenceConnection (configuration n) := ⟨cov, hregular, htorsion⟩
  refine ⟨conn, fun _ _ => rfl, ?_⟩
  intro I γ t
  have hγ : ∀ t : I.Point, γ t ∈ (chart n).chart.source := fun _ => Set.mem_univ _
  have he : γ.inCoordinates (chart n).chart (chart n).smooth_two hγ = γ := by
    ext t
    rfl
  rw [(chart n).history_acceleration_expansion γ hγ conn t, he]
  simp only [coordinateVector_eq]
  change (∑ j : Fin n, (IntervalCoordinates.velocity γ t j •
      (fderiv ℝ (fun _ : Space n => EuclideanSpace.basisFun (Fin n) ℝ j) (γ t))
        (γ.velocity t) + IntervalCoordinates.acceleration γ t j •
          EuclideanSpace.basisFun (Fin n) ℝ j)) = _
  have hz (j : Fin n) :
      fderiv ℝ (fun _ : Space n => EuclideanSpace.basisFun (Fin n) ℝ j) (γ t) = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (E := Space n) _
  simp only [hz, zero_apply, smul_zero, zero_add]
  convert! (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (IntervalCoordinates.acceleration γ t) using 1

def flatConnection (n : ℕ) : ReferenceConnection (configuration n) :=
  Classical.choose (exists_flatConnection n)

theorem flatConnection_cov (n : ℕ) (Y : VectorField (configuration n)) (q : Space n) :
    (flatConnection n).cov Y q = fderiv ℝ (fun x : Space n => (show Space n from Y x)) q :=
  (Classical.choose_spec (exists_flatConnection n)).1 Y q

theorem flatConnection_acceleration (n : ℕ) {I : TimeInterval}
    (γ : ConfigurationHistory (configuration n) I) (t : I.Point) :
    (flatConnection n).acceleration γ t = IntervalCoordinates.acceleration γ t :=
  (Classical.choose_spec (exists_flatConnection n)).2 I γ t

/-- Free Cartesian motion, with dimension three as the paper's specialization. -/
theorem newton_first_law (n : ℕ) {I : TimeInterval} (γ : ConfigurationHistory (configuration n) I) :
    (flatConnection n).IsFreeHistory γ ↔
      ∃ q u : Space n, ∀ t : I.Point, γ t = q + t.val • u := by
  simp only [ReferenceConnection.IsFreeHistory, flatConnection_acceleration]
  exact IntervalCoordinates.acceleration_zero_iff_affine γ

/-- Fixed-clock Cartesian changes: a C² orthogonal linear part and C² translation, with the clock fixed. -/
structure Change (n : ℕ) (I : TimeInterval) where
  rotation : I.Point → Space n ≃ₗᵢ[ℝ] Space n
  rotation_regular : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n →L[ℝ] Space n) 2
    (fun t => (rotation t).toContinuousLinearEquiv.toContinuousLinearMap)
  translation : IntervalCoordinates.History I (Space n)

namespace Change

variable {n : ℕ} {I : TimeInterval} (C : Change n I)

def apply (γ : ConfigurationHistory (configuration n) I) : ConfigurationHistory (configuration n) I :=
  ⟨fun t => C.rotation t (γ t) + C.translation t,
    (C.rotation_regular.clm_apply γ.contMDiff).add C.translation.contMDiff⟩

/-- Inertial changes: preserve every free history with its original time parameter. -/
def IsInertial : Prop := ∀ γ : ConfigurationHistory (configuration n) I,
  (flatConnection n).IsFreeHistory γ → (flatConnection n).IsFreeHistory (C.apply γ)

/-- Galilean characterization: the full fixed-clock Cartesian class, with no interaction symmetry assumed. -/
theorem inertial_iff_galilean : C.IsInertial ↔
    ∃ (R : Space n ≃ₗᵢ[ℝ] Space n) (b u : Space n),
      ∀ t : I.Point, C.rotation t = R ∧ C.translation t = b + t.val • u := by
  constructor
  · intro hC
    -- Constant free histories determine the translation and every rotated vector.
    have ha (q : Space n) : ∃ a v : Space n, ∀ t : I.Point,
        C.rotation t q + C.translation t = a + t.val • v := by
      let γ : ConfigurationHistory (configuration n) I := ⟨fun _ => q, contMDiff_const⟩
      exact (newton_first_law n (C.apply γ)).mp
        (hC γ ((newton_first_law n γ).mpr ⟨q, 0, fun t => by
          change q = q + t.val • (0 : Space n)
          simp⟩))
    obtain ⟨b, u, hb⟩ := ha 0
    have hb' (t : I.Point) : C.translation t = b + t.val • u := by
      simpa using hb t
    let t₀ : I.Point := Classical.choice inferInstance
    refine ⟨C.rotation t₀, b, u, fun t => ⟨?_, hb' t⟩⟩
    ext q
    obtain ⟨a, v, hv⟩ := ha q
    have he (s : I.Point) : C.rotation s q = (a - b) + s.val • (v - u) := by
      have h := hv s
      rw [hb'] at h
      linear_combination (norm := module) h
    -- Orthogonality makes each affine rotated vector have constant norm.
    have hn (s : I.Point) : ‖(a - b) + s.val • (v - u)‖ = ‖q‖ := by
      rw [← he, LinearIsometryEquiv.norm_map]
    have hz := IntervalCoordinates.affine_slope_eq_zero_of_constant_norm
      (a - b) (v - u) ‖q‖ hn
    simp only [he, hz, smul_zero, add_zero]
  · rintro ⟨R, b, u, h⟩ γ hγ
    obtain ⟨q, v, hv⟩ := (newton_first_law n γ).mp hγ
    apply (newton_first_law n (C.apply γ)).mpr
    refine ⟨R q + b, R v + u, fun t => ?_⟩
    change C.rotation t (γ t) + C.translation t = _
    rw [(h t).1, (h t).2, hv, map_add, map_smul]
    module

end Change

end Cartesian

end AOCM
