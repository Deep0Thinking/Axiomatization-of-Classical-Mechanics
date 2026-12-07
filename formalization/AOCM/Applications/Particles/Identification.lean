/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Identification

/-!
# Concrete particle identification, damping and moving-origin examples
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Particles.Examples
abbrev line (x : ℝ) : Space 1 := WithLp.toLp 2 ![x]

/-- The two-particle mass-ratio example includes the positive kernel and a reciprocal realization for every scale. -/
theorem two_particle_mass_ratio :
    ∃ γ : ConfigurationHistory (Configuration 2 1) TimeInterval.all,
      (∀ t, γ t = WithLp.toLp 2 ![t.val^2, -(t.val^2)/2]) ∧
      (∀ μ : Fin 2 → ℝ, ((∀ i, 0 < μ i) ∧ balanceOperator γ μ = 0) ↔
        ∃ c : ℝ, 0 < c ∧ μ = ![c, 2*c]) ∧
      (∀ c : ℝ, 0 < c → ∃ P : Model 2 1,
        P.domain.openSet = ⊤ ∧ P.mass = ![c, 2*c] ∧
        ∃ F : Interaction P, F.Reciprocal ∧ F.Central ∧
          (∀ i z, F.external i z = 0) ∧ (∀ z, F.pair 0 1 z = line (2*c)) ∧
          ∃ η : AdmissibleHistory P.domain TimeInterval.all,
            η.history = γ ∧ η.IsMotion P.model.law) := by
  let u : ConfigurationSpace 2 1 := WithLp.toLp 2 ![1, -(1 : ℝ) / 2]
  let γ : ConfigurationHistory (Configuration 2 1) TimeInterval.all :=
    IntervalCoordinates.quadraticHistory TimeInterval.all u
  have ha (t : TimeInterval.all.Point) : IntervalCoordinates.acceleration γ t =
      (WithLp.toLp 2 ![2, -1] : ConfigurationSpace 2 1) := by
    rw [IntervalCoordinates.quadraticHistory_acceleration]
    ext i
    fin_cases i <;> norm_num [u]
  have hk (μ : Fin 2 → ℝ) : balanceOperator γ μ = 0 ↔ μ 1 = 2 * μ 0 := by
    rw [balanceOperator_line_eq_zero_iff]
    simp_rw [ha]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (∀ _ : TimeInterval.all.Point, μ 0 * 2 + μ 1 * (-1) = 0) ↔ μ 1 = 2 * μ 0
    constructor
    · intro h
      have h₀ := h ⟨0, Set.mem_univ _⟩
      linarith
    · intro h t
      rw [h]
      ring
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro t
    change t.val ^ 2 • u = WithLp.toLp 2 ![t.val ^ 2, -(t.val ^ 2) / 2]
    ext i
    fin_cases i <;> simp [u]
    ring
  · intro μ
    rw [hk]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨μ 0, hp 0, ?_⟩
      funext i
      fin_cases i <;> simp [h]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, by simp⟩
      intro i
      fin_cases i <;> simp <;> positivity
  · intro c hc
    let P : Model 2 1 :=
      { positive_particles := by decide
        positive_dimension := by decide
        domain := AOCM.Examples.fullDomain (Configuration 2 1)
        mass := ![c, 2*c]
        mass_positive := by intro i; fin_cases i <;> simp <;> positivity
        force := fun i => ContMDiffMap.const (line (![2*c, -2*c] i)) }
    let F : Interaction P :=
      { external := fun _ => ContMDiffMap.const 0
        pair := fun i j => ContMDiffMap.const
          (line ((![![0, 2*c], ![-2*c, 0]] : Fin 2 → Fin 2 → ℝ) i j))
        diagonal_zero := by
          intro i z
          fin_cases i <;> ext k <;> fin_cases k <;> norm_num [ContMDiffMap.const]
        equation := by
          intro i z
          fin_cases i <;> ext k <;> fin_cases k <;>
            norm_num [P, Fin.sum_univ_succ, ContMDiffMap.const] }
    let η : AdmissibleHistory P.domain TimeInterval.all :=
      { history := γ
        admissible := fun _ => Set.mem_univ _ }
    refine ⟨P, rfl, rfl, F, ?_, fun _ _ _ => wedge_one _ _, fun _ _ => rfl,
      fun _ => rfl, η, rfl, ?_⟩
    · intro i j z
      fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
        norm_num [F, ContMDiffMap.const]
    · apply (P.newton_second_law η).mpr
      intro t i
      change (![c, 2*c] i) • component 2 1 i (IntervalCoordinates.acceleration γ t) =
        line (![2*c, -2*c] i)
      rw [ha]
      fin_cases i
      · ext k
        fin_cases k
        change c * 2 = 2 * c
        ring
      · ext k
        fin_cases k
        change (2 * c) * (-1) = -2 * c
        ring

/-- An unaccelerated third particle: the free third mass remains an independent positive parameter. -/
theorem third_mass_free :
    ∃ γ : ConfigurationHistory (Configuration 3 1) TimeInterval.all,
      (∀ t, γ t = WithLp.toLp 2 ![t.val^2, -(t.val^2), 0]) ∧
      (∀ μ : Fin 3 → ℝ, ((∀ i, 0 < μ i) ∧ balanceOperator γ μ = 0) ↔
        ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ μ = ![c, c, b]) ∧
      (∀ c b : ℝ, 0 < c → 0 < b → ∃ P : Model 3 1,
        P.domain.openSet = ⊤ ∧ P.mass = ![c, c, b] ∧
        ∃ F : Interaction P, F.Reciprocal ∧ F.Central ∧
          (∀ i z, F.external i z = 0) ∧ (∀ z, F.pair 0 1 z = line (2*c)) ∧
          (∀ i z, F.pair i 2 z = 0) ∧
          ∃ η : AdmissibleHistory P.domain TimeInterval.all,
            η.history = γ ∧ η.IsMotion P.model.law) := by
  let u : ConfigurationSpace 3 1 := WithLp.toLp 2 ![1, -1, 0]
  let γ : ConfigurationHistory (Configuration 3 1) TimeInterval.all :=
    IntervalCoordinates.quadraticHistory TimeInterval.all u
  have ha (t : TimeInterval.all.Point) : IntervalCoordinates.acceleration γ t =
      (WithLp.toLp 2 ![2, -2, 0] : ConfigurationSpace 3 1) := by
    rw [IntervalCoordinates.quadraticHistory_acceleration]
    ext i
    fin_cases i <;> norm_num [u]
  have hk (μ : Fin 3 → ℝ) : balanceOperator γ μ = 0 ↔ μ 1 = μ 0 := by
    rw [balanceOperator_line_eq_zero_iff]
    simp_rw [ha]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (∀ _ : TimeInterval.all.Point, μ 0 * 2 + (μ 1 * (-2) + μ 2 * 0) = 0) ↔ μ 1 = μ 0
    constructor
    · intro h
      have h₀ := h ⟨0, Set.mem_univ _⟩
      linarith
    · intro h t
      rw [h]
      ring
  refine ⟨γ, ?_, ?_, ?_⟩
  · intro t
    change t.val ^ 2 • u = WithLp.toLp 2 ![t.val ^ 2, -(t.val ^ 2), 0]
    ext i
    fin_cases i <;> simp [u]
  · intro μ
    rw [hk]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨μ 0, μ 2, hp 0, hp 2, ?_⟩
      funext i
      fin_cases i <;> simp [h]
    · rintro ⟨c, b, hc, hb, rfl⟩
      refine ⟨?_, by simp⟩
      intro i
      fin_cases i <;> simp <;> positivity
  · intro c b hc hb
    let P : Model 3 1 :=
      { positive_particles := by decide
        positive_dimension := by decide
        domain := AOCM.Examples.fullDomain (Configuration 3 1)
        mass := ![c, c, b]
        mass_positive := by intro i; fin_cases i <;> simp <;> positivity
        force := fun i => ContMDiffMap.const (line (![2*c, -2*c, 0] i)) }
    let F : Interaction P :=
      { external := fun _ => ContMDiffMap.const 0
        pair := fun i j => ContMDiffMap.const
          (line ((![![0, 2*c, 0], ![-2*c, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) i j))
        diagonal_zero := by
          intro i z
          fin_cases i <;> ext k <;> fin_cases k <;> norm_num [ContMDiffMap.const]
        equation := by
          intro i z
          fin_cases i <;> ext k <;> fin_cases k <;>
            norm_num [P, Fin.sum_univ_succ, ContMDiffMap.const] }
    let η : AdmissibleHistory P.domain TimeInterval.all :=
      { history := γ
        admissible := fun _ => Set.mem_univ _ }
    refine ⟨P, rfl, rfl, F, ?_, fun _ _ _ => wedge_one _ _, fun _ _ => rfl,
      fun _ => rfl, ?_, η, rfl, ?_⟩
    · intro i j z
      fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
        norm_num [F, ContMDiffMap.const]
    · intro i z
      fin_cases i <;> ext k <;> fin_cases k <;> rfl
    · apply (P.newton_second_law η).mpr
      intro t i
      change (![c, c, b] i) • component 3 1 i (IntervalCoordinates.acceleration γ t) =
        line (![2*c, -2*c, 0] i)
      rw [ha]
      fin_cases i
      · ext k
        fin_cases k
        change c * 2 = 2 * c
        ring
      · ext k
        fin_cases k
        change c * (-2) = -2 * c
        ring
      · ext k
        fin_cases k
        change b * 0 = 0
        ring

/-- The internal-damping example gives both actual dynamics and the precise dissipated internal power. -/
theorem internal_damping (m b : ℝ) (hm : 0 < m) (hb : 0 < b) :
    ∃ P : Model 2 1, P.domain.openSet = ⊤ ∧ (∀ i, P.mass i = m) ∧
      ∃ F : Interaction P, F.Reciprocal ∧ F.Central ∧
        (∀ i z, F.external i z = 0) ∧
        (∀ z, F.pair 0 1 z = (-b) • (P.velocity 0 z - P.velocity 1 z)) ∧
        (∀ (I : TimeInterval) (γ : AdmissibleHistory P.domain I), γ.IsMotion P.model.law →
          (∀ t, IntervalCoordinates.rate (P.linearMomentum ∘ γ.stateHistory) t = 0) ∧
          (∀ t, I.scalarDeriv (P.centerKineticEnergy ∘ γ.stateHistory) t = 0) ∧
          (∀ t, I.scalarDeriv (P.relativeKineticEnergy ∘ γ.stateHistory) t =
            -b * ((P.velocity 0 (γ.stateHistory t)) 0 - (P.velocity 1 (γ.stateHistory t)) 0)^2)) := by
  -- Positivity gives damping; the signed power identity itself holds for any coefficient.
  have _ := hb
  let D := AOCM.Examples.fullDomain (Configuration 2 1)
  let L (i : Fin 2) : ConfigurationSpace 2 1 →L[ℝ] Space 1 :=
    (if i = 0 then -b else b) • (component 2 1 0 - component 2 1 1)
  let P : Model 2 1 :=
    { positive_particles := by decide
      positive_dimension := by decide
      domain := D
      mass := fun _ => m
      mass_positive := fun _ => hm
      force := fun i => ⟨fun z => L i (D.velocity z),
        (L i).contMDiff.comp ((velocityProjection_smooth D).of_le (by simp))⟩ }
  let F : Interaction P :=
    { external := fun _ => ContMDiffMap.const 0
      pair := fun i j => if i = j then ContMDiffMap.const 0 else P.force i
      diagonal_zero := by intro i z; simp [ContMDiffMap.const]
      equation := by intro i z; fin_cases i <;> simp [Fin.sum_univ_succ, ContMDiffMap.const] }
  have hnet (z : P.domain.Point) : P.force 1 z = -P.force 0 z := by
    change L 1 (D.velocity z) = -L 0 (D.velocity z)
    simp [L]
  have hF : F.Reciprocal := by
    intro i j z
    fin_cases i <;> fin_cases j <;> simp [F, hnet, ContMDiffMap.const]
  have hresult (z : P.domain.Point) : F.resultant z = 0 := by simp [Interaction.resultant, F, ContMDiffMap.const]
  have hpair (z : P.domain.Point) : F.pair 0 1 z =
      (-b) • (P.velocity 0 z - P.velocity 1 z) := by
    change L 0 (D.velocity z) = (-b) • (component 2 1 0 (D.velocity z) -
      component 2 1 1 (D.velocity z))
    simp [L]
  refine ⟨P, rfl, fun _ => rfl, F, hF, fun _ _ _ => wedge_one _ _,
    fun _ _ => rfl, hpair, ?_⟩
  intro I γ hγ
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [P.linearMomentum_balance F hF γ hγ t, hresult]
  · intro t
    rw [P.centerKineticEnergy_balance F hF γ hγ t, hresult, inner_zero_left]
  · intro t
    rw [P.relativeKineticEnergy_balance F hF γ hγ t]
    have hp : (∑ i, inner ℝ (F.external i (γ.stateHistory t))
        (P.velocity i (γ.stateHistory t) - P.centerVelocity (γ.stateHistory t))) = 0 := by
      simp [F, ContMDiffMap.const]
    rw [hp, zero_add]
    norm_num [Fin.sum_univ_succ, Finset.sum_filter]
    rw [hpair, real_inner_smul_left]
    have hi (u : Space 1) : inner ℝ u u = (u 0) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, pow_two]
    rw [hi]
    simp only [PiLp.sub_apply, neg_mul]

def collinearConfiguration : ConfigurationSpace 3 2 :=
  assemble 3 2 ![WithLp.toLp 2 ![0,0], WithLp.toLp 2 ![1,0], WithLp.toLp 2 ![2,0]]

def balancedResultant : ConfigurationSpace 3 2 :=
  assemble 3 2 ![WithLp.toLp 2 ![0,1], WithLp.toLp 2 ![0,-2], WithLp.toLp 2 ![0,1]]

/-- The balanced-resultants example distinguishes total balance from central pair-force realizability. -/
theorem balanced_not_realizable :
    (∑ i : Fin 3, component 3 2 i balancedResultant) = 0 ∧
    (∑ i : Fin 3, wedge (component 3 2 i collinearConfiguration) (component 3 2 i balancedResultant)) = 0 ∧
    ¬ ∃ coeff : PairCoefficients (Finset.univ : Finset (Edge 3)),
      equilibriumOperator Finset.univ collinearConfiguration coeff = balancedResultant := by
  have hw0 (v : Space 2) : wedge (0 : Space 2) v = 0 := by
    change wedgeCLM 2 0 v = 0
    rw [map_zero]
    rfl
  have hq₂ : (WithLp.toLp 2 ![2, 0] : Space 2) = (2 : ℝ) • WithLp.toLp 2 ![1, 0] := by
    ext k
    fin_cases k <;> norm_num
  have hf₁ : (WithLp.toLp 2 ![0, -2] : Space 2) = (-2 : ℝ) • WithLp.toLp 2 ![0, 1] := by
    ext k
    fin_cases k <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext k
    fin_cases k <;> norm_num [balancedResultant, Fin.sum_univ_succ]
  · simp only [collinearConfiguration, balancedResultant, component_assemble,
      Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.sum_univ_zero, add_zero]
    rw [show (WithLp.toLp 2 ![0, 0] : Space 2) = 0 by ext k; fin_cases k <;> rfl,
      hw0, hq₂, hf₁, wedge_smul_left, wedge_smul_right]
    module
  · rintro ⟨coeff, hc⟩
    have hq (i : Fin 3) : (component 3 2 i collinearConfiguration) 1 = 0 := by
      fin_cases i <;> norm_num [collinearConfiguration]
    let obs : ConfigurationSpace 3 2 →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp (component 3 2 0)
    have hedge (e : Edge 3) : obs (edgeResultant collinearConfiguration e) = 0 := by
      change (component 3 2 0 (edgeResultant collinearConfiguration e)) 1 = 0
      rw [edgeResultant, component_assemble]
      split_ifs <;> simp [hq]
    have hresult : obs balancedResultant = 1 := by norm_num [obs, balancedResultant]
    have hzero : obs (equilibriumOperator Finset.univ collinearConfiguration coeff) = 0 := by
      change obs (∑ e : (Finset.univ : Finset (Edge 3)), coeff e •
        edgeResultant collinearConfiguration e.val) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro e _
      rw [map_smul, hedge, smul_zero]
    have h := congrArg obs hc
    rw [hzero, hresult] at h
    norm_num at h

/-- Three distinct collinear particles in a fixed order. -/
def orderedTripleDomain : EvolutionDomain (Configuration 3 1) where
  openSet := ⟨{z | (component 3 1 0 z.2.proj) 0 < (component 3 1 1 z.2.proj) 0 ∧
      (component 3 1 1 z.2.proj) 0 < (component 3 1 2 z.2.proj) 0}, by
    have hq : Continuous (fun z : (Configuration 3 1).EvolutionSpace => z.2.proj) :=
      (FiberBundle.continuous_proj (Configuration 3 1).ModelSpace
        (TangentSpace (Configuration 3 1).model)).comp continuous_snd
    have hp (i : Fin 3) : Continuous (fun z : (Configuration 3 1).EvolutionSpace =>
        (component 3 1 i z.2.proj) 0) :=
      (((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Space 1 →L[ℝ] ℝ)).continuous.comp
        (component 3 1 i).continuous).comp hq
    exact (isOpen_lt (hp 0) (hp 1)).inter (isOpen_lt (hp 1) (hp 2))⟩
  nonempty := ⟨(Configuration 3 1).state 0 (assemble 3 1 ![line 0, line 1, line 2]) 0, by
    norm_num [ConfigurationManifold.state]⟩

/-- A reciprocal three-edge cycle whose resultant vanishes at every particle. -/
def cyclePair (i j : Fin 3) : Space 1 :=
  line ((![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℝ) i j)

/-- The pair-force ambiguity example has one actual net-Newtonian model and two distinct pair decompositions. -/
theorem invisible_pair_forces (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ P : Model 3 1, P.mass = m ∧
      (∀ z : (Configuration 3 1).EvolutionSpace, z ∈ P.domain.openSet ↔
        (component 3 1 0 z.2.proj) 0 < (component 3 1 1 z.2.proj) 0 ∧
        (component 3 1 1 z.2.proj) 0 < (component 3 1 2 z.2.proj) 0) ∧
      (∀ i z, P.force i z = 0) ∧
      ∃ F₀ F₁ : Interaction P,
        F₀.Reciprocal ∧ F₀.Central ∧ F₁.Reciprocal ∧ F₁.Central ∧
        (∀ i z, F₀.external i z = 0 ∧ F₁.external i z = 0) ∧
        (∀ i j z, F₀.pair i j z = 0) ∧
        (∀ z, F₁.pair 0 1 z = line 1 ∧ F₁.pair 0 2 z = line (-1) ∧ F₁.pair 1 2 z = line 1) ∧
        (∀ z,
          F₁.pair 0 1 z = (1 / ((P.position 1 z) 0 - (P.position 0 z) 0)) • (P.position 1 z - P.position 0 z) ∧
          F₁.pair 0 2 z = (-1 / ((P.position 2 z) 0 - (P.position 0 z) 0)) • (P.position 2 z - P.position 0 z) ∧
          F₁.pair 1 2 z = (1 / ((P.position 2 z) 0 - (P.position 1 z) 0)) • (P.position 2 z - P.position 1 z)) ∧
        F₀.pair ≠ F₁.pair := by
  let P : Model 3 1 :=
    { positive_particles := by decide
      positive_dimension := by decide
      domain := orderedTripleDomain
      mass := m
      mass_positive := hm
      force := fun _ => ContMDiffMap.const 0 }
  let F₀ : Interaction P :=
    { external := fun _ => ContMDiffMap.const 0
      pair := fun _ _ => ContMDiffMap.const 0
      diagonal_zero := fun _ _ => rfl
      equation := by intro i z; change (0 : Space 1) = 0 + ∑ _ : Fin 3, 0; simp }
  let F₁ : Interaction P :=
    { external := fun _ => ContMDiffMap.const 0
      pair := fun i j => ContMDiffMap.const (cyclePair i j)
      diagonal_zero := by
        intro i z
        change cyclePair i i = 0
        fin_cases i <;> ext k <;> fin_cases k <;> norm_num [cyclePair]
      equation := by
        intro i z
        change (0 : Space 1) = 0 + ∑ j, cyclePair i j
        fin_cases i <;> ext k <;> fin_cases k <;> norm_num [cyclePair, Fin.sum_univ_succ] }
  refine ⟨P, rfl, fun _ => Iff.rfl, fun _ _ => rfl, F₀, F₁, ?_, ?_, ?_, ?_,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro i j z
    change (0 : Space 1) = -0
    simp
  · intro i j z
    exact wedge_one _ _
  · intro i j z
    change cyclePair i j = -cyclePair j i
    fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> norm_num [cyclePair]
  · intro i j z
    exact wedge_one _ _
  · intro z
    have h₀₁ : (P.position 0 z) 0 < (P.position 1 z) 0 := z.property.1
    have h₁₂ : (P.position 1 z) 0 < (P.position 2 z) 0 := z.property.2
    have h₀₂ := h₀₁.trans h₁₂
    have hscale (i j : Fin 3) (hij : (P.position i z) 0 < (P.position j z) 0) (c : ℝ) :
        line c = (c / ((P.position j z) 0 - (P.position i z) 0)) •
          (P.position j z - P.position i z) := by
      ext k
      fin_cases k
      change c = (c / ((P.position j z) 0 - (P.position i z) 0)) *
        ((P.position j z) 0 - (P.position i z) 0)
      exact (div_mul_cancel₀ c (ne_of_gt (sub_pos.mpr hij))).symm
    exact ⟨hscale 0 1 h₀₁ 1, hscale 0 2 h₀₂ (-1), hscale 1 2 h₁₂ 1⟩
  · intro he
    let z : P.domain.Point := ⟨_, orderedTripleDomain.nonempty.choose_spec⟩
    have h := congrArg (fun f => f (0 : Fin 3) (1 : Fin 3) z (0 : Fin 1)) he
    change (0 : ℝ) = 1 at h
    norm_num at h

/-- The moving-reference-point example uses the actual moving-origin angular momentum, with zero net force. -/
theorem moving_origin (m : ℝ) (hm : 0 < m) :
    ∃ P : Model 1 2, P.domain.openSet = ⊤ ∧ (∀ i, P.mass i = m) ∧
      (∀ i z, P.force i z = 0) ∧
      ∃ γ : AdmissibleHistory P.domain TimeInterval.all,
        γ.IsMotion P.model.law ∧ (∀ t, γ.history t = WithLp.toLp 2 ![t.val, 0]) ∧
        ∃ R : ReferencePointHistory TimeInterval.all 2,
          (∀ t, R t = WithLp.toLp 2 ![0,t.val]) ∧
          (∀ t, angularMomentumAbout P.mass γ.history R t =
            (m * t.val) • wedge (WithLp.toLp 2 ![1,0]) (WithLp.toLp 2 ![0,1])) ∧
          (∀ t, IntervalCoordinates.rate (angularMomentumAbout P.mass γ.history R) t =
            m • wedge (WithLp.toLp 2 ![1,0]) (WithLp.toLp 2 ![0,1])) ∧
          (∀ t, IntervalCoordinates.rate (angularMomentumAbout P.mass γ.history R) t ≠ 0) := by
  let e₁ : Space 2 := WithLp.toLp 2 ![1, 0]
  let e₂ : Space 2 := WithLp.toLp 2 ![0, 1]
  let P : Model 1 2 :=
    { positive_particles := by decide
      positive_dimension := by decide
      domain := AOCM.Examples.fullDomain (Configuration 1 2)
      mass := fun _ => m
      mass_positive := fun _ => hm
      force := fun _ => ContMDiffMap.const 0 }
  let γ : AdmissibleHistory P.domain TimeInterval.all :=
    { history := IntervalCoordinates.linearHistory TimeInterval.all e₁
      admissible := fun _ => Set.mem_univ _ }
  let R : ReferencePointHistory TimeInterval.all 2 :=
    ⟨IntervalCoordinates.linearHistory TimeInterval.all e₂,
      (IntervalCoordinates.linearHistory TimeInterval.all e₂).contMDiff.of_le (by norm_num)⟩
  have hcomponent (v : ConfigurationSpace 1 2) : component 1 2 0 v = v := by
    ext k
    fin_cases k <;> rfl
  have hγ : γ.IsMotion P.model.law := by
    apply (P.newton_second_law γ).mpr
    intro t i
    change m • component 1 2 i
      (IntervalCoordinates.acceleration (IntervalCoordinates.linearHistory TimeInterval.all e₁) t) = 0
    rw [IntervalCoordinates.linearHistory_acceleration, map_zero, smul_zero]
  have hangular (t : TimeInterval.all.Point) : angularMomentumAbout P.mass γ.history R t =
      (m * t.val) • wedge e₁ e₂ := by
    change (∑ i : Fin 1, wedge (component 1 2 i (t.val • e₁) - t.val • e₂)
      (m • component 1 2 i
        (IntervalCoordinates.velocity (IntervalCoordinates.linearHistory TimeInterval.all e₁) t))) = _
    rw [Fin.sum_univ_one, IntervalCoordinates.linearHistory_velocity,
      hcomponent, hcomponent, wedge_sub_left, wedge_smul_right,
      wedge_smul_left, wedge_self, smul_zero, smul_zero, zero_sub,
      wedge_smul_right, wedge_smul_left, wedge_swap e₂ e₁]
    module
  have hrate (t : TimeInterval.all.Point) :
      IntervalCoordinates.rate (angularMomentumAbout P.mass γ.history R) t = m • wedge e₁ e₂ := by
    have he : angularMomentumAbout P.mass γ.history R =
        (IntervalCoordinates.linearHistory TimeInterval.all (m • wedge e₁ e₂) :
          TimeInterval.all.Point → Bivector 2) := by
      funext s
      rw [hangular]
      change (m * s.val) • wedge e₁ e₂ = s.val • (m • wedge e₁ e₂)
      module
    rw [he]
    exact IntervalCoordinates.linearHistory_velocity (m • wedge e₁ e₂) t
  have hw : wedge e₁ e₂ ≠ 0 := by
    intro hw
    have he₁ : e₁ ≠ 0 := by
      intro h
      have h₀ := congrArg (fun v : Space 2 => v 0) h
      norm_num [e₁] at h₀
    have h := eq_smul_of_wedge_eq_zero he₁ hw
    have h₁ := congrArg (fun v : Space 2 => v 1) h
    norm_num [e₁, e₂] at h₁
  refine ⟨P, rfl, fun _ => rfl, fun _ _ => rfl, γ, hγ, ?_, R, ?_, hangular, hrate, ?_⟩
  · intro t
    change t.val • e₁ = WithLp.toLp 2 ![t.val, 0]
    ext k
    fin_cases k <;> simp [e₁]
  · intro t
    change t.val • e₂ = WithLp.toLp 2 ![0, t.val]
    ext k
    fin_cases k <;> simp [e₂]
  · intro t
    rw [hrate]
    exact smul_ne_zero (ne_of_gt hm) hw
end AOCM.Particles.Examples
