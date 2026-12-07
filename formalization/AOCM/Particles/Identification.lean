/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Particles.Balance
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Mass-ratio and central pair-force identification
-/


@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

variable {N d : ℕ} {I : TimeInterval}

def balanceValue (γ : ConfigurationHistory (Configuration N d) I) (μ : Fin N → ℝ) (t : I.Point) :
    Space d × Bivector d :=
  (∑ i, μ i • component N d i (IntervalCoordinates.acceleration γ t),
   ∑ i, μ i • wedge (component N d i (γ t)) (component N d i (IntervalCoordinates.acceleration γ t)))

theorem balanceValue_continuous (γ : ConfigurationHistory (Configuration N d) I) (μ : Fin N → ℝ) :
    Continuous (balanceValue γ μ) := by
  have ha : Continuous (IntervalCoordinates.acceleration (E := ConfigurationSpace N d) γ) :=
    IntervalCoordinates.acceleration_continuous γ
  have hq : Continuous (fun t : I.Point => (show ConfigurationSpace N d from γ t)) :=
    γ.contMDiff.continuous
  apply Continuous.prodMk
  · exact continuous_finsetSum _ fun i _ =>
      (continuous_const (y := μ i)).smul ((component N d i).continuous.comp ha)
  · apply continuous_finsetSum
    intro i _
    exact (continuous_const (y := μ i)).smul
      (((wedgeCLM d).continuous.comp ((component N d i).continuous.comp hq)).clm_apply
        ((component N d i).continuous.comp ha))

/-- The balance operator includes both resultant and torque balances, with a genuine continuous-function codomain. -/
def balanceOperator (γ : ConfigurationHistory (Configuration N d) I) :
    (Fin N → ℝ) →ₗ[ℝ] C(I.Point, Space d × Bivector d) where
  toFun := fun μ => ⟨balanceValue γ μ, balanceValue_continuous γ μ⟩
  map_add' := by
    intro μ ν
    apply ContinuousMap.ext
    intro t
    apply Prod.ext <;> simp [balanceValue, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c μ
    apply ContinuousMap.ext
    intro t
    apply Prod.ext <;> simp [balanceValue, mul_smul, Finset.smul_sum]

/-- In one spatial dimension the torque component vanishes; only scalar force balance remains. -/
theorem balanceOperator_line_eq_zero_iff
    (γ : ConfigurationHistory (Configuration N 1) I) (μ : Fin N → ℝ) :
    balanceOperator γ μ = 0 ↔
      ∀ t, ∑ i, μ i * (component N 1 i (IntervalCoordinates.acceleration γ t)) 0 = 0 := by
  constructor
  · intro h t
    have ht := congrArg (fun f : C(I.Point, Space 1 × Bivector 1) => (f t).1 0) h
    simpa [balanceOperator, balanceValue] using ht
  · intro h
    apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · ext k
      fin_cases k
      simpa [balanceOperator, balanceValue] using h t
    · simp [balanceOperator, balanceValue]

/-- Mass-ratio identification: positivity is essential to this kernel-ray criterion. -/
theorem positive_balance_kernel_iff (hN : 0 < N) (hd : 0 < d)
    (γ : ConfigurationHistory (Configuration N d) I) (m : Fin N → ℝ)
    (hm : ∀ i, 0 < m i) (hbalance : balanceOperator γ m = 0) :
    (∀ μ : Fin N → ℝ, ((∀ i, 0 < μ i) ∧ balanceOperator γ μ = 0) ↔
      ∃ c : ℝ, 0 < c ∧ μ = c • m) ↔ Module.finrank ℝ (LinearMap.ker (balanceOperator γ)) = 1 := by
  classical
  -- The paper retains positive spatial dimension; the kernel argument itself is algebraic.
  have _ := hd
  let i₀ : Fin N := ⟨0, hN⟩
  have hm0 : m ≠ 0 := by
    intro he
    have hp := hm i₀
    simp [he] at hp
  constructor
  · intro h
    have hk : LinearMap.ker (balanceOperator γ) = Submodule.span ℝ {m} := by
      apply le_antisymm
      · intro u hu
        have hnear : ∀ᶠ ε in nhds (0 : ℝ), ∀ i, 0 < m i + ε * u i := by
          rw [Filter.eventually_all]
          intro i
          have hc : ContinuousAt (fun ε : ℝ => m i + ε * u i) 0 :=
            continuousAt_const.add (continuousAt_id.mul continuousAt_const)
          exact hc.eventually (lt_mem_nhds (by simpa using hm i))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
        have hpos : ∀ i, 0 < (m + (δ / 2) • u) i := by
          apply hball
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
          linarith
        have hzero : balanceOperator γ (m + (δ / 2) • u) = 0 := by
          rw [map_add, map_smul, hbalance, show balanceOperator γ u = 0 from hu]
          rw [zero_add]
          apply ContinuousMap.ext
          intro t
          change (δ / 2) • (0 : Space d × Bivector d) = 0
          simp only [smul_zero]
        obtain ⟨c, _, hc⟩ := (h _).mp ⟨hpos, hzero⟩
        apply (Submodule.smul_mem_iff _ (ne_of_gt (half_pos hδ))).mp
        have he : (δ / 2) • u = (c - 1) • m := by
          calc
            _ = (m + (δ / 2) • u) - m := by abel
            _ = c • m - m := by rw [hc]
            _ = _ := by rw [sub_smul, one_smul]
        rw [he]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)
      · apply Submodule.span_le.mpr
        simpa using hbalance
    rw [hk]
    exact finrank_span_singleton hm0
  · intro hk μ
    constructor
    · rintro ⟨hμpos, hμ⟩
      have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hk
        (show m ∈ LinearMap.ker (balanceOperator γ) from hbalance) hm0
      have hmem : μ ∈ Submodule.span ℝ {m} := by
        rw [← hspan]
        exact hμ
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨c, ?_, hc.symm⟩
      have hp : 0 < c * m i₀ := by
        simpa only [← hc, Pi.smul_apply, smul_eq_mul] using hμpos i₀
      exact (mul_pos_iff_of_pos_right (hm i₀)).mp hp
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => mul_pos hc (hm i), ?_⟩
      rw [map_smul, hbalance]
      apply ContinuousMap.ext
      intro t
      change c • (0 : Space d × Bivector d) = 0
      simp only [smul_zero]

/-- The rank–nullity equivalence in the mass-ratio balance-kernel criterion. -/
theorem balance_kernel_rank_iff (hN : 0 < N) (γ : ConfigurationHistory (Configuration N d) I) :
    Module.finrank ℝ (LinearMap.ker (balanceOperator γ)) = 1 ↔
      Module.finrank ℝ (LinearMap.range (balanceOperator γ)) = N - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (balanceOperator γ)
  have hn : Module.finrank ℝ (Fin N → ℝ) = N := by simp
  rw [hn] at h
  omega

abbrev Edge (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}
abbrev PairCoefficients {N : ℕ} (G : Finset (Edge N)) := EuclideanSpace ℝ G

def edgeResultant (q : ConfigurationSpace N d) (e : Edge N) : ConfigurationSpace N d :=
  assemble N d (fun i => if i = e.val.1 then component N d e.val.2 q - component N d e.val.1 q
    else if i = e.val.2 then component N d e.val.1 q - component N d e.val.2 q else 0)

/-- The equilibrium operator, extended algebraically to coincident configurations as well. -/
def equilibriumLinear (G : Finset (Edge N)) (q : ConfigurationSpace N d) :
    PairCoefficients G →ₗ[ℝ] ConfigurationSpace N d where
  toFun := fun coeff => ∑ e : G, coeff e • edgeResultant q e.val
  map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c a; simp [mul_smul, Finset.smul_sum]

def equilibriumOperator (G : Finset (Edge N)) (q : ConfigurationSpace N d) :
    PairCoefficients G →L[ℝ] ConfigurationSpace N d := (equilibriumLinear G q).toContinuousLinearMap

/-- The edge resultant varies smoothly with the configuration, including coincident endpoints. -/
theorem edgeResultant_contDiff (e : Edge N) : ContDiff ℝ ∞ (fun q : ConfigurationSpace N d =>
    edgeResultant q e) := by
  change ContDiff ℝ ∞ (fun q => assembleCLM N d
    (fun i => if i = e.val.1 then component N d e.val.2 q - component N d e.val.1 q
      else if i = e.val.2 then component N d e.val.1 q - component N d e.val.2 q else 0))
  apply (assembleCLM N d).contDiff.comp
  apply contDiff_pi.mpr
  intro i
  by_cases h₁ : i = e.val.1
  · simp only [ite_eq_left h₁]
    exact (component N d e.val.2).contDiff.sub (component N d e.val.1).contDiff
  · simp only [ite_eq_right h₁]
    by_cases h₂ : i = e.val.2
    · simp only [ite_eq_left h₂]
      exact (component N d e.val.1).contDiff.sub (component N d e.val.2).contDiff
    · simp only [ite_eq_right h₂]
      exact contDiff_const

/-- The equilibrium operator is a smooth operator-valued function of the configuration. -/
theorem equilibriumOperator_contDiff (G : Finset (Edge N)) :
    ContDiff ℝ ∞ (equilibriumOperator (d := d) G) := by
  let ev (e : G) : PairCoefficients G →L[ℝ] ℝ := PiLp.proj 2 (fun _ : G => ℝ) e
  have he : equilibriumOperator (d := d) G = fun q =>
      ∑ e : G, ContinuousLinearMap.smulRightL ℝ (PairCoefficients G)
        (ConfigurationSpace N d) (ev e) (edgeResultant q e.val) := by
    funext q
    ext c
    simp [equilibriumOperator, equilibriumLinear, ev]
  rw [he]
  apply ContDiff.sum
  intro e _
  exact (ContinuousLinearMap.smulRightL ℝ (PairCoefficients G)
    (ConfigurationSpace N d) (ev e)).contDiff.comp (edgeResultant_contDiff e.val)

/-- Pointwise pair-force identification: image membership and the orthogonality condition. -/
theorem pointwise_pair_existence (G : Finset (Edge N)) (q h : ConfigurationSpace N d) :
    (∃ coeff, equilibriumOperator G q coeff = h) ↔
      ∀ y : ConfigurationSpace N d, (equilibriumOperator G q).adjoint y = 0 → inner ℝ h y = 0 := by
  let A := equilibriumOperator G q
  have he : A.range = A.adjoint.kerᗮ := by
    rw [← A.orthogonal_range, Submodule.orthogonal_orthogonal]
  change h ∈ A.range ↔ _
  rw [he, Submodule.mem_orthogonal']
  rfl

theorem pointwise_pair_range (G : Finset (Edge N)) (q h : ConfigurationSpace N d) :
    (∃ coeff, equilibriumOperator G q coeff = h) ↔ h ∈ LinearMap.range (equilibriumLinear G q) := Iff.rfl

/-- Every solution set is a translate of the actual kernel. -/
theorem pointwise_pair_fiber (G : Finset (Edge N)) (q h : ConfigurationSpace N d)
    (coeff₀ : PairCoefficients G) (hcoeff₀ : equilibriumOperator G q coeff₀ = h) (coeff : PairCoefficients G) :
    equilibriumOperator G q coeff = h ↔ coeff - coeff₀ ∈ LinearMap.ker (equilibriumLinear G q) := by
  change equilibriumOperator G q coeff = h ↔ equilibriumOperator G q (coeff - coeff₀) = 0
  rw [map_sub, hcoeff₀, sub_eq_zero]

theorem pointwise_pair_unique (G : Finset (Edge N)) (q h : ConfigurationSpace N d)
    (coeff₀ : PairCoefficients G) (hcoeff₀ : equilibriumOperator G q coeff₀ = h) :
    (∃! coeff, equilibriumOperator G q coeff = h) ↔ LinearMap.ker (equilibriumLinear G q) = ⊥ := by
  constructor
  · rintro ⟨a, ha, huniq⟩
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have he : equilibriumOperator G q (coeff₀ + v) = h := by
      rw [map_add, hcoeff₀, show equilibriumOperator G q v = 0 from hv, add_zero]
    have hv' : coeff₀ + v = coeff₀ := (huniq _ he).trans (huniq _ hcoeff₀).symm
    exact add_eq_left.mp hv'
  · intro hk
    refine ⟨coeff₀, hcoeff₀, fun coeff hc => ?_⟩
    exact (LinearMap.ker_eq_bot.mp hk) (hc.trans hcoeff₀.symm)

/-- Fixed data for a central pair-force realization; allowed pairs stay separated throughout the admitted domain. -/
structure PairProblem (P : Model N d) where
  at_least_two : 2 ≤ N
  edges : Finset (Edge N)
  edges_nonempty : edges.Nonempty
  separated : ∀ (z : P.domain.Point) (e : edges), P.position e.val.val.1 z ≠ P.position e.val.val.2 z
  external : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d)
    P.domain.Point (Space d) 1

namespace PairProblem

variable {P : Model N d} (B : PairProblem P)

abbrev CoefficientLaw := ContMDiffMap (Configuration N d).evolutionModel
  𝓘(ℝ, PairCoefficients B.edges) P.domain.Point (PairCoefficients B.edges) 1

def internalResultant (z : P.domain.Point) : ConfigurationSpace N d :=
  assemble N d (fun i => P.force i z - B.external i z)

/-- A C¹ coefficient law realizes the prescribed internal resultant at every admitted state. -/
def IsRealization (coeff : B.CoefficientLaw) : Prop := ∀ z : P.domain.Point,
  equilibriumOperator B.edges (P.domain.configuration z) (coeff z) = B.internalResultant z

abbrev Realization := {coeff : B.CoefficientLaw // B.IsRealization coeff}

def Allowed (i j : Fin N) : Prop := ∃ e ∈ B.edges,
  (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)

abbrev AllowedInteraction := {F : Interaction P // F.external = B.external ∧ F.Reciprocal ∧ F.Central ∧
  ∀ i j, ¬B.Allowed i j → ∀ z, F.pair i j z = 0}

def pairValue (coeff : B.CoefficientLaw) (i j : Fin N) (z : P.domain.Point) : Space d :=
  ∑ e : B.edges, if (e.val.val.1 = i ∧ e.val.val.2 = j) ∨ (e.val.val.1 = j ∧ e.val.val.2 = i)
    then (coeff z) e • (P.position j z - P.position i z) else 0

/-- The two orientations of an edge identify the same unordered pair. -/
theorem edge_match_iff (e f : B.edges) :
    ((e.val.val.1 = f.val.val.1 ∧ e.val.val.2 = f.val.val.2) ∨
      (e.val.val.1 = f.val.val.2 ∧ e.val.val.2 = f.val.val.1)) ↔ e = f := by
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ha hb
    · have he := e.val.property
      rw [ha, hb] at he
      exact False.elim ((not_lt_of_gt f.val.property) he)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- On an allowed edge, only its own coefficient contributes. -/
theorem pairValue_edge (coeff : B.CoefficientLaw) (e : B.edges) (z : P.domain.Point) :
    B.pairValue coeff e.val.val.1 e.val.val.2 z =
      (coeff z) e • (P.position e.val.val.2 z - P.position e.val.val.1 z) := by
  classical
  simp [pairValue, B.edge_match_iff]

theorem pairValue_regular (coeff : B.CoefficientLaw) (i j : Fin N) :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Space d) 1 (B.pairValue coeff i j) := by
  classical
  unfold pairValue
  apply ContMDiff.sum
  intro e _
  by_cases h : (e.val.val.1 = i ∧ e.val.val.2 = j) ∨ (e.val.val.1 = j ∧ e.val.val.2 = i)
  · simp only [ite_eq_left h]
    exact ((PiLp.proj 2 (fun _ : B.edges => ℝ) e).contMDiff.comp coeff.contMDiff).smul
      (((P.position_smooth j).of_le (by simp)).sub ((P.position_smooth i).of_le (by simp)))
  · simp only [ite_eq_right h]
    exact contMDiff_const

@[simp] theorem pairValue_diagonal (coeff : B.CoefficientLaw) (i : Fin N) (z : P.domain.Point) :
    B.pairValue coeff i i z = 0 := by simp [pairValue]

theorem pairValue_swap (coeff : B.CoefficientLaw) (i j : Fin N) (z : P.domain.Point) :
    B.pairValue coeff i j z = -B.pairValue coeff j i z := by
  classical
  simp only [pairValue, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (e.val.val.1 = i ∧ e.val.val.2 = j) ∨ (e.val.val.1 = j ∧ e.val.val.2 = i)
  · have hs := h.symm
    simp only [ite_eq_left h, ite_eq_left hs, ← smul_neg, neg_sub]
  · have hs : ¬((e.val.val.1 = j ∧ e.val.val.2 = i) ∨
        (e.val.val.1 = i ∧ e.val.val.2 = j)) := fun hh => h hh.symm
    simp only [ite_eq_right h, ite_eq_right hs, neg_zero]

theorem pairValue_central (coeff : B.CoefficientLaw) (i j : Fin N) (z : P.domain.Point) :
    wedge (P.position i z - P.position j z) (B.pairValue coeff i j z) = 0 := by
  classical
  rw [pairValue, wedge_sum_right]
  apply Finset.sum_eq_zero
  intro e _
  split_ifs
  · rw [wedge_smul_right, ← neg_sub (P.position i z) (P.position j z),
      wedge_neg_right, wedge_self, neg_zero, smul_zero]
  · exact wedge_zero_right _

theorem pairValue_of_not_allowed (coeff : B.CoefficientLaw) (i j : Fin N)
    (h : ¬B.Allowed i j) (z : P.domain.Point) : B.pairValue coeff i j z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro e _
  exact ite_eq_right (fun he => h ⟨e.val, e.property, he⟩)

/-- Summing the ordered pair forces gives the corresponding equilibrium component. -/
theorem sum_pairValue (coeff : B.CoefficientLaw) (i : Fin N) (z : P.domain.Point) :
    (∑ j, B.pairValue coeff i j z) =
      component N d i (equilibriumOperator B.edges (P.domain.configuration z) (coeff z)) := by
  classical
  change (∑ j, ∑ e : B.edges, _) = component N d i (∑ e : B.edges, _)
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_smul, edgeResultant, component_assemble]
  have hne : e.val.val.1 ≠ e.val.val.2 := ne_of_lt e.val.property
  by_cases h₁ : i = e.val.val.1
  · subst i
    simp [Ne.symm hne, Model.position]
  · by_cases h₂ : i = e.val.val.2
    · subst i
      simp [hne, Ne.symm hne, Model.position]
    · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

/-- Each coefficient realization produces its reciprocal central interaction. -/
def interactionOfCoefficients (coeff : B.Realization) : B.AllowedInteraction :=
  ⟨{ external := B.external
     pair := fun i j => ⟨B.pairValue coeff.val i j, B.pairValue_regular coeff.val i j⟩
     diagonal_zero := B.pairValue_diagonal coeff.val
     equation := by
       intro i z
       have he := congrArg (component N d i) (coeff.property z)
       rw [← B.sum_pairValue, internalResultant, component_assemble] at he
       change P.force i z = B.external i z + ∑ j, B.pairValue coeff.val i j z
       rw [he]
       abel },
    rfl, B.pairValue_swap coeff.val, B.pairValue_central coeff.val,
    B.pairValue_of_not_allowed coeff.val⟩

/-- The oriented separation for an allowed edge. -/
def separation (e : B.edges) (z : P.domain.Point) : Space d :=
  P.position e.val.val.2 z - P.position e.val.val.1 z

theorem separation_ne_zero (e : B.edges) (z : P.domain.Point) : B.separation e z ≠ 0 :=
  sub_ne_zero.mpr (B.separated z e).symm

theorem separation_smooth (e : B.edges) :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Space d) ∞ (B.separation e) :=
  (P.position_smooth e.val.val.2).sub (P.position_smooth e.val.val.1)

/-- Recover the scalar coefficient of a central force from its nonzero separation. -/
def edgeCoefficient (F : B.AllowedInteraction) (e : B.edges) (z : P.domain.Point) : ℝ :=
  inner ℝ (B.separation e z) (F.val.pair e.val.val.1 e.val.val.2 z) /
    inner ℝ (B.separation e z) (B.separation e z)

theorem edgeCoefficient_smul (F : B.AllowedInteraction) (e : B.edges) (z : P.domain.Point) :
    B.edgeCoefficient F e z • B.separation e z = F.val.pair e.val.val.1 e.val.val.2 z := by
  have hc := F.property.2.2.1 e.val.val.1 e.val.val.2 z
  rw [wedge_sub_left] at hc
  have hw : wedge (B.separation e z) (F.val.pair e.val.val.1 e.val.val.2 z) = 0 := by
    rw [separation, wedge_sub_left]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hc).symm
  exact (eq_smul_of_wedge_eq_zero (B.separation_ne_zero e z) hw).symm

theorem edgeCoefficient_regular (F : B.AllowedInteraction) (e : B.edges) :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, ℝ) 1 (B.edgeCoefficient F e) := by
  have hr := (B.separation_smooth e).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hn := ((innerSL ℝ).contMDiff.comp hr).clm_apply
    (F.val.pair e.val.val.1 e.val.val.2).contMDiff
  have hd := ((innerSL ℝ).contMDiff.comp hr).clm_apply hr
  intro z
  have hne : inner ℝ (B.separation e z) (B.separation e z) ≠ 0 :=
    (inner_self_ne_zero (𝕜 := ℝ)).mpr (B.separation_ne_zero e z)
  have hdiv : ContDiffAt ℝ 1 (fun x : ℝ × ℝ => x.1 / x.2)
      (inner ℝ (B.separation e z) (F.val.pair e.val.val.1 e.val.val.2 z),
        inner ℝ (B.separation e z) (B.separation e z)) :=
    contDiffAt_fst.div contDiffAt_snd hne
  exact hdiv.contMDiffAt.comp z ((hn z).prodMk_space (hd z))

/-- The recovered coefficients form one C¹ law on the entire admitted domain. -/
def coefficientsOfInteraction (F : B.AllowedInteraction) : B.CoefficientLaw :=
  ⟨fun z => WithLp.toLp 2 (fun e : B.edges => B.edgeCoefficient F e z),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : B.edges => ℝ)).symm.toContinuousLinearMap.contMDiff.comp
      (contMDiff_pi_module_iff.mpr (B.edgeCoefficient_regular F))⟩

@[simp] theorem coefficientsOfInteraction_apply (F : B.AllowedInteraction) (z : P.domain.Point)
    (e : B.edges) : B.coefficientsOfInteraction F z e = B.edgeCoefficient F e z := rfl

/-- Coefficient recovery reconstructs every ordered pair force. -/
theorem pairValue_coefficientsOfInteraction (F : B.AllowedInteraction) (i j : Fin N)
    (z : P.domain.Point) : B.pairValue (B.coefficientsOfInteraction F) i j z = F.val.pair i j z := by
  classical
  by_cases h : B.Allowed i j
  · obtain ⟨e, he, h⟩ := h
    let e' : B.edges := ⟨e, he⟩
    have hed : B.pairValue (B.coefficientsOfInteraction F) e.val.1 e.val.2 z =
        F.val.pair e.val.1 e.val.2 z := by
      rw [B.pairValue_edge _ e']
      exact B.edgeCoefficient_smul F e' z
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hed
    · rw [B.pairValue_swap, hed]
      exact (F.property.2.1 _ _ z).symm
  · rw [B.pairValue_of_not_allowed _ i j h z, F.property.2.2.2 i j h z]

/-- The recovered law solves the prescribed equilibrium equation. -/
theorem coefficientsOfInteraction_realizes (F : B.AllowedInteraction) :
    B.IsRealization (B.coefficientsOfInteraction F) := by
  intro z
  have hc (i : Fin N) :
      component N d i (equilibriumOperator B.edges (P.domain.configuration z)
        (B.coefficientsOfInteraction F z)) = component N d i (B.internalResultant z) := by
    rw [← B.sum_pairValue]
    simp_rw [B.pairValue_coefficientsOfInteraction]
    rw [internalResultant, component_assemble]
    have he := F.val.equation i z
    rw [F.property.1] at he
    rw [he]
    abel
  have h := congrArg (assemble N d) (funext hc)
  simpa only [assemble_component] using h

/-- Equal ordered forces imply equal coefficients because every allowed separation is nonzero. -/
theorem interactionOfCoefficients_injective : Function.Injective B.interactionOfCoefficients := by
  intro a b hab
  apply Subtype.ext
  apply ContMDiffMap.ext
  intro z
  ext e
  have he := congrArg (fun F : B.AllowedInteraction => F.val.pair e.val.val.1 e.val.val.2 z) hab
  change B.pairValue a.val e.val.val.1 e.val.val.2 z =
    B.pairValue b.val e.val.val.1 e.val.val.2 z at he
  rw [B.pairValue_edge, B.pairValue_edge] at he
  exact smul_left_injective ℝ (B.separation_ne_zero e z) he

/-- Every admitted central interaction is obtained from its recovered coefficient realization. -/
theorem interactionOfCoefficients_surjective : Function.Surjective B.interactionOfCoefficients := by
  intro F
  let coeff : B.Realization := ⟨B.coefficientsOfInteraction F, B.coefficientsOfInteraction_realizes F⟩
  refine ⟨coeff, ?_⟩
  apply Subtype.ext
  have he : (B.interactionOfCoefficients coeff).val.external = F.val.external := F.property.1.symm
  have hp : (B.interactionOfCoefficients coeff).val.pair = F.val.pair := by
    funext i j
    apply ContMDiffMap.ext
    intro z
    exact B.pairValue_coefficientsOfInteraction F i j z
  cases hf : (B.interactionOfCoefficients coeff).val
  cases hg : F.val
  simp only [hf, hg] at he hp
  cases he
  cases hp
  rfl

/-- Central pair-force correspondence: the assignment is specified by its actual ordered pair-force values. -/
theorem coefficient_correspondence :
    ∃ Φ : B.Realization → B.AllowedInteraction, Function.Bijective Φ ∧
      ∀ (coeff : B.Realization) i j z, (Φ coeff).val.pair i j z = B.pairValue coeff.val i j z := by
  exact ⟨B.interactionOfCoefficients,
    ⟨B.interactionOfCoefficients_injective, B.interactionOfCoefficients_surjective⟩,
    fun _ _ _ _ => rfl⟩

/-- The prescribed internal resultant is C¹ in the admitted state. -/
theorem internalResultant_regular : ContMDiff (Configuration N d).evolutionModel
    𝓘(ℝ, ConfigurationSpace N d) 1 B.internalResultant := by
  change ContMDiff _ _ _ (fun z => assembleCLM N d (fun i => P.force i z - B.external i z))
  exact (assembleCLM N d).contMDiff.comp
    (contMDiff_pi_module_iff.mpr (fun i => (P.force i).contMDiff.sub (B.external i).contMDiff))

/-- Injectivity makes the finite-dimensional Gram operator invertible. -/
theorem gram_invertible
    (hinj : ∀ z : P.domain.Point, LinearMap.ker (equilibriumLinear B.edges (P.domain.configuration z)) = ⊥)
    (z : P.domain.Point) :
    ((equilibriumOperator B.edges (P.domain.configuration z)).adjoint.comp
      (equilibriumOperator B.edges (P.domain.configuration z))).IsInvertible := by
  let A := equilibriumOperator B.edges (P.domain.configuration z)
  have hA : Function.Injective A := LinearMap.ker_eq_bot.mp (hinj z)
  have hG : Function.Injective (A.adjoint.comp A) := A.adjoint_comp_self_injective_iff.mpr hA
  have hb : Function.Bijective (A.adjoint.comp A) :=
    ⟨hG, LinearMap.injective_iff_surjective.mp hG⟩
  exact ⟨(LinearEquiv.ofBijective (A.adjoint.comp A).toLinearMap hb).toContinuousLinearEquiv, rfl⟩

/-- The inverse-Gram formula gives a C¹ coefficient law when every equilibrium map is injective. -/
def gramCoefficientLaw
    (hinj : ∀ z : P.domain.Point, LinearMap.ker (equilibriumLinear B.edges (P.domain.configuration z)) = ⊥) :
    B.CoefficientLaw := by
  let A (z : P.domain.Point) := equilibriumOperator B.edges (P.domain.configuration z)
  have hA : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, PairCoefficients B.edges →L[ℝ] ConfigurationSpace N d) 1 A :=
    ((equilibriumOperator_contDiff B.edges).of_le (by simp)).contMDiff.comp
      (P.domain.configuration_smooth.of_le (by simp))
  have hAdj : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] PairCoefficients B.edges) 1
      (fun z => (A z).adjoint) :=
    ((ContinuousLinearMap.adjoint :
      (PairCoefficients B.edges →L[ℝ] ConfigurationSpace N d) ≃ₗᵢ[ℝ]
        (ConfigurationSpace N d →L[ℝ] PairCoefficients B.edges)).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff).comp hA
  have hG := hAdj.clm_comp hA
  have hInv : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, PairCoefficients B.edges →L[ℝ] PairCoefficients B.edges) 1
      (fun z => ((A z).adjoint.comp (A z)).inverse) := by
    intro z
    exact ((B.gram_invertible hinj z).contDiffAt_map_inverse (n := 1)).contMDiffAt.comp z (hG z)
  exact ⟨fun z => ((A z).adjoint.comp (A z)).inverse ((A z).adjoint (B.internalResultant z)),
    hInv.clm_apply (hAdj.clm_apply B.internalResultant_regular)⟩

@[simp] theorem gramCoefficientLaw_apply
    (hinj : ∀ z : P.domain.Point, LinearMap.ker (equilibriumLinear B.edges (P.domain.configuration z)) = ⊥)
    (z : P.domain.Point) :
    B.gramCoefficientLaw hinj z =
      ((equilibriumOperator B.edges (P.domain.configuration z)).adjoint.comp
        (equilibriumOperator B.edges (P.domain.configuration z))).inverse
        ((equilibriumOperator B.edges (P.domain.configuration z)).adjoint (B.internalResultant z)) := rfl

/-- Regular pair-force identification, existence and uniqueness on the entire admitted domain. -/
theorem regular_pair_identification
    (hinj : ∀ z : P.domain.Point, LinearMap.ker (equilibriumLinear B.edges (P.domain.configuration z)) = ⊥) :
    (∃! coeff : B.CoefficientLaw, B.IsRealization coeff) ↔
      ∀ z : P.domain.Point, B.internalResultant z ∈
        LinearMap.range (equilibriumLinear B.edges (P.domain.configuration z)) := by
  constructor
  · rintro ⟨coeff, hc, _⟩ z
    exact ⟨coeff z, hc z⟩
  · intro hrange
    have hc : B.IsRealization (B.gramCoefficientLaw hinj) := by
      intro z
      let A := equilibriumOperator B.edges (P.domain.configuration z)
      obtain ⟨v, hv⟩ := hrange z
      have he : A v = B.internalResultant z := hv
      change A (B.gramCoefficientLaw hinj z) = B.internalResultant z
      rw [B.gramCoefficientLaw_apply]
      change A ((A.adjoint.comp A).inverse (A.adjoint (B.internalResultant z))) = _
      rw [← he]
      exact congrArg A ((B.gram_invertible hinj z).inverse_apply_self v)
    refine ⟨B.gramCoefficientLaw hinj, hc, ?_⟩
    intro coeff hcoeff
    apply ContMDiffMap.ext
    intro z
    exact (LinearMap.ker_eq_bot.mp (hinj z)) ((hcoeff z).trans (hc z).symm)

/-- The inverse-Gram formula for regular pair-force identification, with the Euclidean adjoint. -/
theorem regular_pair_formula
    (hinj : ∀ z : P.domain.Point, LinearMap.ker (equilibriumLinear B.edges (P.domain.configuration z)) = ⊥)
    (coeff : B.Realization) (z : P.domain.Point) :
    coeff.val z =
      ContinuousLinearMap.inverse
        ((equilibriumOperator B.edges (P.domain.configuration z)).adjoint.comp
          (equilibriumOperator B.edges (P.domain.configuration z)))
        ((equilibriumOperator B.edges (P.domain.configuration z)).adjoint (B.internalResultant z)) := by
  let A := equilibriumOperator B.edges (P.domain.configuration z)
  have hi : (A.adjoint.comp A).IsInvertible := B.gram_invertible hinj z
  have he : A (coeff.val z) = B.internalResultant z := coeff.property z
  change coeff.val z = (A.adjoint.comp A).inverse (A.adjoint (B.internalResultant z))
  rw [← he]
  exact (hi.inverse_apply_self (coeff.val z)).symm

end PairProblem

end AOCM.Particles
