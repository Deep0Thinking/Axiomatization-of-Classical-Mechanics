/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Natural
public import AOCM.Models.CartesianPhase
public import AOCM.Models.EuclideanMetric

/-!
# Proofs of the independent Euclidean natural-mechanics statements

The definitions below intentionally repeat the independently audited statement.
This module does not import `Palomar.Challenge`. The adapters identify its action,
Newton equation, and canonical Hamilton equations with the corresponding AOCM
constructions before applying the library's correspondence and reconstruction.
-/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace AOCM

namespace Palomar

/-- Euclidean configuration space of arbitrary finite dimension. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A C² configuration history on the specified open interval. -/
abbrev History (n : ℕ) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) I.Point (Space n) 2

/-- The derivative with respect to the inherited time coordinate. -/
def velocity {n : ℕ} {I : TimeInterval} (γ : History n I) (t : I.Point) : Space n :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) γ t (1 : ℝ)

/-- The second time derivative of a configuration history. -/
def acceleration {n : ℕ} {I : TimeInterval} (γ : History n I) (t : I.Point) : Space n :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) (velocity γ) t (1 : ℝ)

/-- Kinetic energy minus potential energy, with positive mass assumed in the results. -/
def lagrangian {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (t : ℝ) (q v : Space n) : ℝ :=
  (1 / 2 : ℝ) * (m * inner ℝ v v) - U (t, q)

/-- The action integral on a compact time segment. -/
def action {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (a b : ℝ) (q : ℝ → Space n) : ℝ :=
  ∫ t in a..b, lagrangian m U t (q t)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) q t (1 : ℝ))

/-- A fixed-endpoint C² variation on an open neighborhood of a parameter strip. -/
structure Variation {n : ℕ} {I : TimeInterval} (γ : History n I) (a b : ℝ) where
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  toFun : ℝ × ℝ → Space n
  neighborhood : Set (ℝ × ℝ)
  open_neighborhood : IsOpen neighborhood
  strip_subset : Set.Ioo (-epsilon) epsilon ×ˢ Set.Icc a b ⊆ neighborhood
  regular : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space n) 2 toFun neighborhood
  initial : ∀ t ∈ Set.Icc a b, toFun (0, t) = I.extend γ t
  endpoints : ∀ e ∈ Set.Ioo (-epsilon) epsilon,
    toFun (e, a) = I.extend γ a ∧ toFun (e, b) = I.extend γ b

/-- Every fixed-endpoint variation on every compact subinterval has zero first variation. -/
def IsStationary {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (γ : History n I) : Prop :=
  ∀ a b : ℝ, a < b → Set.Icc a b ⊆ I.openSet →
    ∀ V : Variation γ a b,
      deriv (fun e => action m U a b (fun t => V.toFun (e, t))) 0 = 0

/-- Newton's equation in covector form, tested against every displacement vector. -/
def IsNewtonian {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (γ : History n I) : Prop :=
  ∀ t : I.Point, ∀ u : Space n,
    m * inner ℝ (acceleration γ t) u =
      -fderiv ℝ (fun q => U (t.val, q)) (γ t) u

/-- The actual cotangent bundle, with its base point and covector retained. -/
abbrev PhaseSpace (n : ℕ) :=
  Bundle.TotalSpace (Space n →L[ℝ] ℝ)
    (fun q : Space n => TangentSpace 𝓘(ℝ, Space n) q →L[ℝ] ℝ)

/-- A C¹ cotangent history; no C² regularity of its base is assumed. -/
abbrev PhaseHistory (n : ℕ) (I : TimeInterval) :=
  ContMDiffMap 𝓘(ℝ, ℝ) (𝓘(ℝ, Space n).prod 𝓘(ℝ, Space n →L[ℝ] ℝ))
    I.Point (PhaseSpace n) 1

/-- Kinetic energy in momentum coordinates plus the prescribed potential. -/
def hamiltonian {n : ℕ} (m : ℝ) (U : ℝ × Space n → ℝ)
    (z : ℝ × (Space n × (Space n →L[ℝ] ℝ))) : ℝ :=
  (1 / 2 : ℝ) * z.2.2 (m⁻¹ • (InnerProductSpace.toDual ℝ (Space n)).symm z.2.2)
    + U (z.1, z.2.1)

/-- Both canonical Hamilton equations, with the partial derivatives written explicitly. -/
def IsHamiltonian {n : ℕ} {I : TimeInterval} (m : ℝ) (U : ℝ × Space n → ℝ)
    (σ : PhaseHistory n I) : Prop :=
  ∀ t : I.Point,
    let y : Space n × (Space n →L[ℝ] ℝ) := ((σ t).proj, (σ t).snd)
    let dy := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n × (Space n →L[ℝ] ℝ))
      (fun s => ((σ s).proj, (show Space n →L[ℝ] ℝ from (σ s).snd))) t (1 : ℝ)
    (∀ p : Space n →L[ℝ] ℝ,
      p dy.1 = fderiv ℝ (hamiltonian m U) (t.val, y) (0, (0, p))) ∧
    (∀ u : Space n,
      dy.2 u = -fderiv ℝ (hamiltonian m U) (t.val, y) (0, (u, 0)))

namespace Proof

variable {n : ℕ} (m : ℝ) (hm : 0 < m) (U : ℝ × Space n → ℝ)
  (hU : ContDiff ℝ ∞ U)

/-- The supplied potential is the same smooth function in the Cartesian manifold model. -/
def potential : SmoothPotential (Cartesian.configuration n) :=
  ⟨U, by
    convert! hU.contMDiff using 1
    · exact (modelWithCornersSelf_prod (𝕜 := ℝ) (E := ℝ) (F := Space n)).symm
    · exact chartedSpaceSelf_prod⟩

abbrev metric := Cartesian.scalarMassMetric n m hm
abbrev nativeLagrangian := (metric m hm).naturalLagrangian (potential U hU) (Cartesian.domain n)
abbrev nativeHamiltonian := (metric m hm).naturalHamiltonian (potential U hU)

variable {I : TimeInterval}

/-- The independent and library histories have identical values and regularity. -/
def admitted (γ : History n I) : AdmissibleHistory (Cartesian.domain n) I :=
  ⟨γ, fun _ => Set.mem_univ _⟩

theorem acceleration_eq (γ : History n I) (t : I.Point) :
    IntervalCoordinates.acceleration γ t = acceleration γ t := rfl

theorem velocity_eq (γ : History n I) (t : I.Point) :
    ConfigurationHistory.velocity (Q := Cartesian.configuration n) γ t = velocity γ t := rfl

theorem flat_formula (q v : Space n) :
    (metric m hm).flat q v = m • innerSL ℝ v := by
  ext u
  exact Cartesian.scalarMassMetric_apply n m hm q v u

theorem sharp_formula (q : Space n) (p : Space n →L[ℝ] ℝ) :
    (metric m hm).sharp q p =
      m⁻¹ • (InnerProductSpace.toDual ℝ (Space n)).symm p := by
  have hp : innerSL ℝ ((InnerProductSpace.toDual ℝ (Space n)).symm p) = p := by
    ext u
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Space n) (x := u) (y := p)
  calc
    _ = (metric m hm).sharp q
        (innerSL ℝ ((InnerProductSpace.toDual ℝ (Space n)).symm p)) :=
      congrArg ((metric m hm).sharp q) hp.symm
    _ = _ := Cartesian.scalarMassMetric_sharp_inner n m hm q _

theorem lagrangian_extend (t : ℝ) (q v : Space n) :
    (nativeLagrangian m hm U hU).extend
      ((Cartesian.configuration n).state t q v) = lagrangian m U t q v := by
  unfold Lagrangian.extend
  rw [dite_eq_left (show (Cartesian.configuration n).state t q v ∈
    (Cartesian.domain n).openSet from Set.mem_univ _)]
  change (1 / 2 : ℝ) * (metric m hm).form q v v - U (t, q) = _
  rw [Cartesian.scalarMassMetric_apply]
  rfl

theorem action_eq (a b : ℝ) (q : ℝ → Space n) :
    (nativeLagrangian m hm U hU).action a b q = action m U a b q := by
  unfold Lagrangian.action action
  congr 1
  funext t
  exact lagrangian_extend m hm U hU t _ _

/-- Every independent variation is an admitted library variation on the full domain. -/
def toVariation {γ : History n I} {a b : ℝ} (V : Variation γ a b) :
    Lagrangian.Variation (admitted γ) a b where
  epsilon := V.epsilon
  epsilon_positive := V.epsilon_positive
  toFun := V.toFun
  neighborhood := V.neighborhood
  open_neighborhood := V.open_neighborhood
  strip_subset := V.strip_subset
  regular := V.regular
  initial := V.initial
  endpoints := V.endpoints
  admitted := fun _ _ _ _ => Set.mem_univ _

/-- Forgetting the vacuous full-domain admission witness gives the inverse variation. -/
def fromVariation {γ : History n I} {a b : ℝ}
    (V : Lagrangian.Variation (admitted γ) a b) : Variation γ a b where
  epsilon := V.epsilon
  epsilon_positive := V.epsilon_positive
  toFun := V.toFun
  neighborhood := V.neighborhood
  open_neighborhood := V.open_neighborhood
  strip_subset := V.strip_subset
  regular := V.regular
  initial := V.initial
  endpoints := V.endpoints

theorem stationary_iff (γ : History n I) :
    (nativeLagrangian m hm U hU).IsStationary (admitted γ) ↔
      IsStationary m U γ := by
  constructor
  · intro h a b hab hI V
    have hv := h a b hab hI (toVariation V)
    simpa only [action_eq, toVariation] using hv
  · intro h a b hab hI V
    have hv := h a b hab hI (fromVariation V)
    simpa only [← action_eq m hm U hU, fromVariation] using hv

theorem potential_differential (t : ℝ) (q : Space n) :
    (potential U hU).toPotential.configurationDifferential t q =
      fderiv ℝ (fun r => U (t, r)) q := by
  rw [SmoothPotential.configurationDifferential_eq_mfderiv, mfderiv_eq_fderiv]
  rfl

theorem newton_iff (γ : History n I) :
    (admitted γ).IsMotion
      ((metric m hm).lawOfForce (metric m hm).leviCivita
        ((potential U hU).conservativeForce (Cartesian.domain n))) ↔
      IsNewtonian m U γ := by
  rw [MassMetric.isMotion_iff_Newton]
  change (∀ t : I.Point,
    (metric m hm).flat (γ t) ((metric m hm).leviCivita.acceleration γ t) =
      -(potential U hU).toPotential.configurationDifferential t.val (γ t)) ↔ _
  simp_rw [Cartesian.scalarMassMetric_acceleration, potential_differential]
  constructor
  · intro h t u
    have he := congrArg (fun p : Space n →L[ℝ] ℝ => p u) (h t)
    rw [flat_formula] at he
    change m * inner ℝ (IntervalCoordinates.acceleration γ t) u =
      -fderiv ℝ (fun q => U (t.val, q)) (γ t) u at he
    rw [acceleration_eq] at he
    exact he
  · intro h t
    ext u
    rw [flat_formula]
    change m * inner ℝ (IntervalCoordinates.acceleration γ t) u =
      -fderiv ℝ (fun q => U (t.val, q)) (γ t) u
    rw [acceleration_eq]
    exact h t u

theorem hamiltonian_inChart :
    (nativeHamiltonian m hm U hU).inChart (Cartesian.chart n) = hamiltonian m U := by
  funext z
  unfold Hamiltonian.inChart Hamiltonian.extend
  rw [dite_eq_left (show (z.1, (Cartesian.chart n).cotangentChart.symm z.2) ∈
    (PhaseDomain.full (Cartesian.configuration n)).openSet from Set.mem_univ _)]
  rw [Cartesian.cotangentChart_symm_apply]
  change (1 / 2 : ℝ) * z.2.2 ((metric m hm).sharp z.2.1 z.2.2) +
    U (z.1, z.2.1) = _
  rw [sharp_formula]
  rfl

theorem hamiltonian_iff (σ : PhaseHistory n I) :
    (nativeHamiltonian m hm U hU).IsMotion σ ↔ IsHamiltonian m U σ := by
  have hchart : (fun s : I.Point => (Cartesian.chart n).cotangentChart (σ s)) =
      (fun s => ((σ s).proj, (show Space n →L[ℝ] ℝ from (σ s).snd))) := by
    funext s
    exact Cartesian.cotangentChart_apply n (σ s)
  rw [Hamiltonian.motion_iff_coordinates_chart _ σ
    (fun _ => Set.mem_univ _) (Cartesian.chart n) (fun _ => Set.mem_univ _)]
  simp_rw [Cartesian.cotangentChart_apply, hamiltonian_inChart]
  erw [hchart]
  rfl

end Proof

/-- Newtonian histories are exactly stationary histories, which lift to Hamiltonian motions
by the physical momentum map `p = m ⟪q', ·⟫`. -/
theorem natural_correspondence (n : ℕ) (m : ℝ) (hm : 0 < m)
    (U : ℝ × Space n → ℝ) (hU : ContDiff ℝ ∞ U)
    (I : TimeInterval) (γ : History n I) :
    (IsNewtonian m U γ ↔ IsStationary m U γ) ∧
    (IsStationary m U γ ↔ ∃ σ : PhaseHistory n I,
      (∀ t, σ t = ⟨γ t, m • innerSL ℝ (velocity γ t)⟩) ∧ IsHamiltonian m U σ) := by
  have h := (Proof.metric m hm).three_formulations (Proof.potential U hU) (Proof.admitted γ)
  refine ⟨(Proof.newton_iff m hm U hU γ).symm.trans
    (h.1.trans (Proof.stationary_iff m hm U hU γ)), ?_⟩
  rw [← Proof.stationary_iff m hm U hU γ, h.2.1]
  apply exists_congr
  intro σ
  simp_rw [Proof.flat_formula]
  exact and_congr Iff.rfl (Proof.hamiltonian_iff m hm U hU σ)

/-- Every C¹ Hamiltonian motion has exactly one C² configuration history under the inverse
momentum lift. That history satisfies both Newton's equation and stationary action. -/
theorem natural_reconstruction (n : ℕ) (m : ℝ) (hm : 0 < m)
    (U : ℝ × Space n → ℝ) (hU : ContDiff ℝ ∞ U)
    (I : TimeInterval) (σ : PhaseHistory n I) (hσ : IsHamiltonian m U σ) :
    ∃! γ : History n I, IsNewtonian m U γ ∧ IsStationary m U γ ∧
      ∀ t, σ t = ⟨γ t, m • innerSL ℝ (velocity γ t)⟩ := by
  obtain ⟨γ, hγ, _⟩ := (Proof.metric m hm).natural_reconstruct (Proof.potential U hU) σ
    ((Proof.hamiltonian_iff m hm U hU σ).mpr hσ)
  have hadm : Proof.admitted γ.history = γ := by cases γ; rfl
  have hn := (Proof.newton_iff m hm U hU γ.history).mp (by simpa only [hadm] using hγ.1)
  have hs := (Proof.stationary_iff m hm U hU γ.history).mp (by simpa only [hadm] using hγ.2.1)
  have hl : ∀ t, σ t = ⟨γ.history t, m • innerSL ℝ (velocity γ.history t)⟩ := by
    intro t
    have h := hγ.2.2 t
    rw [Proof.flat_formula, Proof.velocity_eq] at h
    convert! h using 1
  refine ⟨γ.history, ⟨hn, hs, hl⟩, ?_⟩
  intro δ hδ
  apply ContMDiffMap.ext
  intro t
  exact congrArg Bundle.TotalSpace.proj ((hδ.2.2 t).symm.trans (hl t))

end Palomar
end AOCM

