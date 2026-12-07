/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Identification
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Ordered two-particle springs and parameter identification
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles.Spring

abbrev Q := Configuration 2 1

def ordered (q : ConfigurationSpace 2 1) : Prop := q 0 < q 1

theorem ordered_open : IsOpen {z : Q.EvolutionSpace | ordered z.2.proj} := by
  have hq : Continuous (fun z : Q.EvolutionSpace => z.2.proj) :=
    (FiberBundle.continuous_proj Q.ModelSpace (TangentSpace Q.model)).comp continuous_snd
  exact isOpen_lt
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space 2 →L[ℝ] ℝ).continuous.comp hq)
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space 2 →L[ℝ] ℝ).continuous.comp hq)

def domain : EvolutionDomain Q where
  openSet := ⟨{z | ordered z.2.proj}, ordered_open⟩
  nonempty := ⟨Q.state 0 (WithLp.toLp 2 ![0, 1]) 0, by norm_num [ordered, ConfigurationManifold.state]⟩

def extension (ℓ : ℝ) (z : domain.Point) : ℝ :=
  (show ConfigurationSpace 2 1 from domain.configuration z) 1 -
    (show ConfigurationSpace 2 1 from domain.configuration z) 0 - ℓ

def forceValue (ℓ k : ℝ) (i : Fin 2) (z : domain.Point) : Space 1 :=
  ((if i = 0 then k else -k) * extension ℓ z) • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))

theorem forceValue_regular (ℓ k : ℝ) (i : Fin 2) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, Space 1) ∞ (forceValue ℓ k i) := by
  have hq := domain.configuration_smooth
  have h₀ := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space 2 →L[ℝ] ℝ).contMDiff (n := ∞)).comp hq
  have h₁ := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space 2 →L[ℝ] ℝ).contMDiff (n := ∞)).comp hq
  have hc : ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞
      (fun _ : domain.Point => if i = 0 then k else -k) := contMDiff_const
  exact (hc.mul ((h₁.sub h₀).sub contMDiff_const)).smul contMDiff_const

def mechanicalModel (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) : Model 2 1 where
  positive_particles := by decide
  positive_dimension := by decide
  domain := domain
  mass := ![m₁, m₂]
  mass_positive := by intro i; fin_cases i <;> assumption
  force := fun i => ⟨forceValue ℓ k i, (forceValue_regular ℓ k i).of_le (by simp)⟩

def potential (ℓ k : ℝ) : Potential Q := by
  let f : ℝ × Q.Carrier → ℝ := fun x => (k / 2) *
    ((show ConfigurationSpace 2 1 from x.2) 1 - (show ConfigurationSpace 2 1 from x.2) 0 - ℓ) ^ 2
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod Q.model) Q.model 2
      (fun x : ℝ × Q.Carrier => x.2) := contMDiff_snd
  have h₀ := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space 2 →L[ℝ] ℝ).contMDiff (n := 2)).comp hq
  have h₁ := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space 2 →L[ℝ] ℝ).contMDiff (n := 2)).comp hq
  have he : ContMDiff (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) 2
      (fun x : ℝ × Q.Carrier => (show ConfigurationSpace 2 1 from x.2) 1 -
        (show ConfigurationSpace 2 1 from x.2) 0 - ℓ) := (h₁.sub h₀).sub contMDiff_const
  exact ⟨f, contMDiff_const.mul (he.pow 2)⟩

/-- The Hooke pair laws give a reciprocal central interaction with zero external forces. -/
theorem interaction_exists (ℓ m₁ m₂ k : ℝ) (hℓ : 0 < ℓ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hk : 0 < k) :
    ∃ F : Interaction (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂),
      F.Reciprocal ∧ F.Central ∧ (∀ i z, F.external i z = 0) ∧
      (∀ z, F.pair 0 1 z = forceValue ℓ k 0 z) ∧
      (∀ z, F.pair 1 0 z = forceValue ℓ k 1 z) := by
  -- The construction is algebraic; the original positive-parameter assumptions are retained.
  have _ := hℓ
  have _ := hk
  let P := mechanicalModel ℓ m₁ m₂ k hm₁ hm₂
  let F : Interaction P :=
    { external := fun _ => ContMDiffMap.const 0
      pair := fun i j => if i = j then ContMDiffMap.const 0 else P.force i
      diagonal_zero := by intro i z; simp [ContMDiffMap.const]
      equation := by intro i z; fin_cases i <;> simp [Fin.sum_univ_succ, ContMDiffMap.const] }
  have hforce (z : domain.Point) : forceValue ℓ k 1 z = -forceValue ℓ k 0 z := by
    simp [forceValue, neg_smul]
  refine ⟨F, ?_, fun _ _ _ => wedge_one _ _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  intro i j z
  fin_cases i <;> fin_cases j <;> simp [F, P, mechanicalModel, hforce, ContMDiffMap.const]

theorem potential_identity (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (z : domain.Point) :
    (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).newtonianModel.force.toFun z =
      -(potential ℓ k).configurationDifferential (domain.time z) (domain.configuration z) := by
  let t := domain.time z
  let q := domain.configuration z
  let δ : ConfigurationSpace 2 1 →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space 2 →L[ℝ] ℝ) -
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space 2 →L[ℝ] ℝ)
  have hdiff (w : ConfigurationSpace 2 1) :
      (potential ℓ k).configurationDifferential t q w = k * extension ℓ z * (w 1 - w 0) := by
    have hg : MDifferentiableAt Q.model (𝓘(ℝ, ℝ).prod Q.model)
        (fun x : Q.Carrier => (t, x)) q :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h := mfderiv_comp_apply q
      ((potential ℓ k).contMDiff.mdifferentiable (by norm_num) (t, q)) hg w
    erw [mfderiv_prodMk (f := fun _ : Q.Carrier => t) (g := fun x : Q.Carrier => x)
      mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id] at h
    change mfderiv 𝓘(ℝ, ConfigurationSpace 2 1) 𝓘(ℝ, ℝ)
      (fun x : ConfigurationSpace 2 1 => (k / 2) * (δ x - ℓ) ^ 2) q w =
      (potential ℓ k).configurationDifferential t q w at h
    rw [← h, mfderiv_eq_fderiv]
    have hd := ((((δ.hasFDerivAt (x := q)).sub_const ℓ).pow 2).const_mul (k / 2))
    rw [hd.fderiv]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    change (k / 2) * ((2 : ℝ) * (extension ℓ z) ^ (2 - 1) * (w 1 - w 0)) = _
    ring
  ext w
  change ConfigurationSpace 2 1 at w
  change forceCovector (fun i => forceValue ℓ k i z) w =
    -(potential ℓ k).configurationDifferential t q w
  rw [hdiff, forceCovector_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, star_trivial]
  change (w 0 * (k * extension ℓ z * 1)) + (w 1 * (-k * extension ℓ z * 1)) =
    -(k * extension ℓ z * (w 1 - w 0))
  ring

def decomposition (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    PotentialDecomposition (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).newtonianModel.force where
  potential := potential ℓ k
  residual := GeneralizedForceLaw.zero domain
  equation := by
    intro z
    change _ = -(potential ℓ k).configurationDifferential (domain.time z) (domain.configuration z) + 0
    rw [add_zero]
    exact potential_identity ℓ m₁ m₂ k hm₁ hm₂ z

theorem potential_timeDerivative (ℓ k t : ℝ) (q : Q.Carrier) : (potential ℓ k).timeDerivative t q = 0 := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod Q.model) (fun s : ℝ => (s, q)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h := mfderiv_comp_apply t ((potential ℓ k).contMDiff.mdifferentiable (by norm_num) (t, q)) hg (1 : ℝ)
  erw [mfderiv_prodMk (f := fun s : ℝ => s) (g := fun _ : ℝ => q)
    mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const] at h
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun _ : ℝ => (k / 2) * ((show ConfigurationSpace 2 1 from q) 1 -
      (show ConfigurationSpace 2 1 from q) 0 - ℓ) ^ 2) t (1 : ℝ) =
    (potential ℓ k).timeDerivative t q at h
  rw [mfderiv_const] at h
  exact h.symm

theorem energy_conserved (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).model.law.IsFirstIntegral
      ((decomposition ℓ m₁ m₂ k hm₁ hm₂).mechanicalEnergy
        (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).newtonianModel.massMetric) := by
  let P := mechanicalModel ℓ m₁ m₂ k hm₁ hm₂
  exact (decomposition ℓ m₁ m₂ k hm₁ hm₂).mechanicalEnergy_conserved
    P.newtonianModel.massMetric P.newtonianModel.connection
    (massMetric_compatible 2 1 P.mass P.mass_positive) (potential_timeDerivative ℓ k) rfl

def historyExtension {I : TimeInterval} (ℓ : ℝ) (γ : AdmissibleHistory domain I) (t : I.Point) : ℝ :=
  extension ℓ (γ.stateHistory t)

def particleAcceleration {I : TimeInterval} (γ : AdmissibleHistory domain I) (i : Fin 2) (t : I.Point) : ℝ :=
  IntervalCoordinates.acceleration γ.history t i

theorem motion_iff (ℓ m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {I : TimeInterval} (γ : AdmissibleHistory domain I) :
    γ.IsMotion (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).model.law ↔
      ∀ t, m₁ * particleAcceleration γ 0 t = k * historyExtension ℓ γ t ∧
        m₂ * particleAcceleration γ 1 t = -k * historyExtension ℓ γ t := by
  rw [(mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).newton_second_law γ]
  constructor
  · intro h t
    have h₀ := congrArg (fun v : Space 1 => v 0) (h t 0)
    have h₁ := congrArg (fun v : Space 1 => v 0) (h t 1)
    change m₁ * particleAcceleration γ 0 t = k * historyExtension ℓ γ t * 1 at h₀
    change m₂ * particleAcceleration γ 1 t = -k * historyExtension ℓ γ t * 1 at h₁
    simpa only [mul_one] using And.intro h₀ h₁
  · intro h t i
    ext j
    fin_cases j
    fin_cases i
    · change m₁ * particleAcceleration γ 0 t = k * historyExtension ℓ γ t * 1
      simpa only [mul_one] using (h t).1
    · change m₂ * particleAcceleration γ 1 t = -k * historyExtension ℓ γ t * 1
      simpa only [mul_one] using (h t).2

/-- Spring-parameter identification: the complete interval condition, not merely a fit at one instant. -/
theorem full_history_identification (ℓ m₁ m₂ k : ℝ)
    (_hℓ : 0 < ℓ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (_hk : 0 < k)
    {I : TimeInterval} (γ : AdmissibleHistory domain I) (t₀ : I.Point)
    (he : historyExtension ℓ γ t₀ ≠ 0) :
    let ρ₁ := particleAcceleration γ 0 t₀ / historyExtension ℓ γ t₀
    let ρ₂ := -particleAcceleration γ 1 t₀ / historyExtension ℓ γ t₀
    γ.IsMotion (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).model.law ↔
      m₁ * ρ₁ = k ∧ m₂ * ρ₂ = k ∧ ∀ t,
        particleAcceleration γ 0 t = ρ₁ * historyExtension ℓ γ t ∧
        particleAcceleration γ 1 t = -ρ₂ * historyExtension ℓ γ t := by
  dsimp only
  rw [motion_iff]
  constructor
  · intro h
    have h₁ : m₁ * (particleAcceleration γ 0 t₀ / historyExtension ℓ γ t₀) = k := by
      rw [← mul_div_assoc, (h t₀).1]
      exact mul_div_cancel_right₀ k he
    have h₂ : m₂ * (-particleAcceleration γ 1 t₀ / historyExtension ℓ γ t₀) = k := by
      rw [← mul_div_assoc, mul_neg, (h t₀).2]
      simp [he]
    refine ⟨h₁, h₂, fun t => ⟨?_, ?_⟩⟩
    · apply (mul_left_cancel₀ (ne_of_gt hm₁))
      rw [← mul_assoc, h₁]
      exact (h t).1
    · apply (mul_left_cancel₀ (ne_of_gt hm₂))
      rw [← mul_assoc, mul_neg, h₂]
      exact (h t).2
  · rintro ⟨h₁, h₂, h⟩ t
    constructor
    · rw [(h t).1, ← mul_assoc, h₁]
    · rw [(h t).2, ← mul_assoc, mul_neg, h₂]

/-- The unextended spring: a single explicit history works for every positive mass/stiffness triple. -/
theorem unextended_history (ℓ b u : ℝ) (hℓ : 0 < ℓ) :
    ∃ γ : AdmissibleHistory domain TimeInterval.all,
      (∀ t, (show ConfigurationSpace 2 1 from γ.history t) 0 = b + u * t.val ∧
        (show ConfigurationSpace 2 1 from γ.history t) 1 = b + u * t.val + ℓ) ∧
      ∀ (m₁ m₂ k : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂), 0 < k →
        γ.IsMotion (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).model.law := by
  let q : ConfigurationSpace 2 1 := WithLp.toLp 2 ![b, b + ℓ]
  let v : ConfigurationSpace 2 1 := WithLp.toLp 2 ![u, u]
  let ξ : IntervalCoordinates.History TimeInterval.all (ConfigurationSpace 2 1) :=
    ⟨fun t => q + t.val • v, contMDiff_const.add (contMDiff_subtype_val.smul contMDiff_const)⟩
  have hpos (t : TimeInterval.all.Point) : ordered (ξ t) := by
    change b + t.val * u < b + ℓ + t.val * u
    linarith
  let γ : AdmissibleHistory domain TimeInterval.all :=
    { history := ξ
      admissible := hpos }
  have ha (t : TimeInterval.all.Point) : IntervalCoordinates.acceleration γ.history t = 0 :=
    (IntervalCoordinates.acceleration_zero_iff_affine ξ).mpr ⟨q, v, fun _ => rfl⟩ t
  have he (t : TimeInterval.all.Point) : historyExtension ℓ γ t = 0 := by
    change (b + ℓ + t.val * u) - (b + t.val * u) - ℓ = 0
    ring
  refine ⟨γ, ?_, ?_⟩
  · intro t
    change b + t.val * u = b + u * t.val ∧ b + ℓ + t.val * u = b + u * t.val + ℓ
    constructor <;> ring
  · intro m₁ m₂ k hm₁ hm₂ _
    rw [motion_iff]
    intro t
    simp only [particleAcceleration, ha, he, PiLp.zero_apply, mul_zero, and_self]

/-- Mass identification from separation: positive C² separation histories determine only the reduced-mass combination. -/
theorem separation_identification (ℓ k β m₁ m₂ : ℝ)
    (hℓ : 0 < ℓ) (hk : 0 < k) (hβ : 0 < β) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {I : TimeInterval} (r : IntervalCoordinates.History I ℝ) (hr : ∀ t, 0 < r t)
    (hODE : ∀ t, IntervalCoordinates.acceleration r t = -β * (r t - ℓ))
    (hne : ∃ t, r t ≠ ℓ) :
    (∃ γ : AdmissibleHistory domain I,
      γ.IsMotion (mechanicalModel ℓ m₁ m₂ k hm₁ hm₂).model.law ∧
      ∀ t, (show ConfigurationSpace 2 1 from γ.history t) 1 -
        (show ConfigurationSpace 2 1 from γ.history t) 0 = r t) ↔
      1 / m₁ + 1 / m₂ = β / k := by
  -- The original physical sign assumptions are retained; the criterion uses the given ODE.
  have _ := hℓ
  have _ := hβ
  have hm₁₀ := ne_of_gt hm₁
  have hm₂₀ := ne_of_gt hm₂
  have hk₀ := ne_of_gt hk
  have hM : m₁ + m₂ ≠ 0 := ne_of_gt (add_pos hm₁ hm₂)
  let δ : ConfigurationSpace 2 1 →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Space 2 →L[ℝ] ℝ) -
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Space 2 →L[ℝ] ℝ)
  constructor
  · rintro ⟨γ, hγ, hsep⟩
    have heq : IntervalCoordinates.mapHistory δ γ.history = r := by
      apply ContMDiffMap.ext
      intro t
      exact hsep t
    have ha (t : I.Point) : IntervalCoordinates.acceleration r t =
        particleAcceleration γ 1 t - particleAcceleration γ 0 t := by
      rw [← heq, IntervalCoordinates.mapHistory_acceleration]
      rfl
    have he (t : I.Point) : historyExtension ℓ γ t = r t - ℓ := by
      change (show ConfigurationSpace 2 1 from γ.history t) 1 -
        (show ConfigurationSpace 2 1 from γ.history t) 0 - ℓ = r t - ℓ
      rw [hsep]
    obtain ⟨t₀, ht₀⟩ := hne
    have hnonzero : r t₀ - ℓ ≠ 0 := sub_ne_zero.mpr ht₀
    have h := (motion_iff ℓ m₁ m₂ k hm₁ hm₂ γ).mp hγ t₀
    rw [he] at h
    have h₀ : particleAcceleration γ 0 t₀ = (k / m₁) * (r t₀ - ℓ) := by
      field_simp [hm₁₀]
      nlinarith [h.1]
    have h₁ : particleAcceleration γ 1 t₀ = -(k / m₂) * (r t₀ - ℓ) := by
      field_simp [hm₂₀]
      nlinarith [h.2]
    have hacc := ha t₀
    rw [hODE, h₀, h₁] at hacc
    have hc : ((k / m₁ + k / m₂) - β) * (r t₀ - ℓ) = 0 := by nlinarith [hacc]
    have hcoeff : k / m₁ + k / m₂ = β :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hnonzero)
    calc
      1 / m₁ + 1 / m₂ = (k / m₁ + k / m₂) / k := by field_simp [hm₁₀, hm₂₀, hk₀]
      _ = β / k := by rw [hcoeff]
  · intro hμ
    have hrel : β * m₁ * m₂ = k * (m₁ + m₂) := by
      field_simp [hm₁₀, hm₂₀, hk₀] at hμ
      nlinarith [hμ]
    have hc₁ : m₁ * β * (m₂ / (m₁ + m₂)) = k := by
      calc
        _ = (β * m₁ * m₂) / (m₁ + m₂) := by ring
        _ = k := by rw [hrel, mul_div_cancel_right₀ k hM]
    have hc₂ : m₂ * β * (m₁ / (m₁ + m₂)) = k := by
      calc
        _ = (β * m₁ * m₂) / (m₁ + m₂) := by ring
        _ = k := by rw [hrel, mul_div_cancel_right₀ k hM]
    let u : ConfigurationSpace 2 1 :=
      WithLp.toLp 2 ![-m₂ / (m₁ + m₂), m₁ / (m₁ + m₂)]
    let L : ℝ →L[ℝ] ConfigurationSpace 2 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight u
    let ξ := IntervalCoordinates.mapHistory L r
    have hs (t : I.Point) : (ξ t) 1 - (ξ t) 0 = r t := by
      change r t * (m₁ / (m₁ + m₂)) - r t * (-m₂ / (m₁ + m₂)) = r t
      field_simp [hM]
      ring
    let γ : AdmissibleHistory domain I :=
      { history := ξ
        admissible := by
          intro t
          change ordered (ξ t)
          unfold ordered
          have h := hs t
          linarith [hr t] }
    have ha (t : I.Point) : IntervalCoordinates.acceleration γ.history t =
        IntervalCoordinates.acceleration r t • u := by
      exact IntervalCoordinates.mapHistory_acceleration L r t
    have he (t : I.Point) : historyExtension ℓ γ t = r t - ℓ := by
      change (ξ t) 1 - (ξ t) 0 - ℓ = r t - ℓ
      rw [hs]
    refine ⟨γ, ?_, hs⟩
    rw [motion_iff]
    intro t
    simp only [particleAcceleration, ha, hODE, he]
    change m₁ * ((-β * (r t - ℓ)) * (-m₂ / (m₁ + m₂))) = k * (r t - ℓ) ∧
      m₂ * ((-β * (r t - ℓ)) * (m₁ / (m₁ + m₂))) = -k * (r t - ℓ)
    constructor
    · calc
        _ = (m₁ * β * (m₂ / (m₁ + m₂))) * (r t - ℓ) := by ring
        _ = k * (r t - ℓ) := by rw [hc₁]
    · calc
        _ = -(m₂ * β * (m₁ / (m₁ + m₂))) * (r t - ℓ) := by ring
        _ = -k * (r t - ℓ) := by rw [hc₂]

end AOCM.Particles.Spring
