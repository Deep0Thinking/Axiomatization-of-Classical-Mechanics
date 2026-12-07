/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Holonomic
public import AOCM.Coordinates.StateCurve
public import AOCM.Dynamics.Continuation
public import AOCM.Kinematics.FullDomain
public import AOCM.Models.Cartesian
public import AOCM.Models.Circle
public import AOCM.Models.CircleKinematics
public import AOCM.Models.SphereEmbedding
public import AOCM.Particles.Basic
public import AOCM.Reference.AccelerationComparison
public import AOCM.Reference.MetricScaling
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The circle, its tangent states and the simple pendulum
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.Pendulum
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev UnitCircle := Metric.sphere (0 : Plane) 1

def configuration : ConfigurationManifold where
  dim := 1
  Carrier := UnitCircle
  topology := inferInstance
  chartedSpace := inferInstance
  smooth := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  nonempty := ⟨⟨EuclideanSpace.single (0 : Fin 2) 1, by simp⟩⟩

abbrev domain := Examples.fullDomain configuration

def position (q : configuration.Carrier) : Plane := q.val

theorem inclusion_embedding :
    Manifold.IsSmoothEmbedding configuration.model (Cartesian.configuration 2).model ∞
      (show configuration.Carrier → (Cartesian.configuration 2).Carrier from position) := by
  exact SphereGeometry.unit_sphere_inclusion_embedding 1

def inclusion : HolonomicConstraint configuration (Cartesian.configuration 2) := ⟨position, inclusion_embedding⟩

def ambientVelocity (q : configuration.Carrier) (v : configuration.Velocity q) : Plane :=
  inclusion.differential q v

/-- Circle tangent representation: actual tangent vectors are represented exactly by perpendicular ambient vectors. -/
theorem tangent_representation (q : configuration.Carrier) (w : Plane) :
    (∃ v : configuration.Velocity q, ambientVelocity q v = w) ↔ inner ℝ (position q) w = 0 := by
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  change w ∈ (mvfderiv (𝓡 1) (Subtype.val : UnitCircle → Plane) q).range ↔ _
  rw [range_mvfderiv_subtypeVal]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right

theorem tangent_representation_injective (q : configuration.Carrier) :
    Function.Injective (ambientVelocity q) := by
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp [Plane]⟩
  convert! injective_mvfderiv_subtypeVal_sphere (n := 1) q

/-- Circle state representation: the full tangent bundle corresponds to tagged pairs with the two constraints. -/
theorem state_representation :
    ∃ e : configuration.KinematicState ≃
        {z : Plane × Plane // ‖z.1‖ = 1 ∧ inner ℝ z.1 z.2 = 0},
      ∀ s, (e s).val = (position s.proj, ambientVelocity s.proj s.snd) := by
  classical
  let f : configuration.KinematicState →
      {z : Plane × Plane // ‖z.1‖ = 1 ∧ inner ℝ z.1 z.2 = 0} := fun s =>
    ⟨(position s.proj, ambientVelocity s.proj s.snd),
      (by simpa only [Metric.mem_sphere, dist_zero_right, position] using s.proj.property),
      (tangent_representation s.proj _).mp ⟨s.snd, rfl⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨q, v⟩ ⟨r, w⟩ he
    have hq : q = r := Subtype.ext (congrArg (fun z => z.val.1) he)
    subst r
    have hv : v = w := tangent_representation_injective q
      (congrArg (fun z => z.val.2) he)
    subst w
    rfl
  have hsurj : Function.Surjective f := by
    intro z
    let q : configuration.Carrier := ⟨z.val.1, by simpa using z.property.1⟩
    have hw : inner ℝ (position q) z.val.2 = 0 := z.property.2
    obtain ⟨v, hv⟩ := (tangent_representation q z.val.2).mpr hw
    refine ⟨⟨q, v⟩, Subtype.ext ?_⟩
    exact Prod.ext rfl hv
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

def ambientProjection (q : configuration.Carrier) (w : Plane) : Plane :=
  w - inner ℝ (position q) w • position q

theorem projection_existsUnique (q : configuration.Carrier) (w : Plane) :
    ∃! v : configuration.Velocity q, ambientVelocity q v = ambientProjection q w := by
  have hq : ‖position q‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right, position] using q.property
  have hw : inner ℝ (position q) (ambientProjection q w) = 0 := by
    simp [ambientProjection, inner_sub_right, inner_smul_right, hq]
  obtain ⟨v, hv⟩ := (tangent_representation q _).mpr hw
  refine ⟨v, hv, ?_⟩
  intro u hu
  exact tangent_representation_injective q (hu.trans hv.symm)

/-- Tangent projection on the circle: the projected ambient vector, transported into the actual tangent fiber. -/
def projection (q : configuration.Carrier) (w : Plane) : configuration.Velocity q :=
  (projection_existsUnique q w).choose

theorem projection_apply (q : configuration.Carrier) (w : Plane) :
    ambientVelocity q (projection q w) = w - inner ℝ (position q) w • position q :=
  (projection_existsUnique q w).choose_spec.1

def planeMetric : MassMetric (Cartesian.configuration 2) :=
  Particles.massMetric 1 2 (fun _ => 1) (by intro i; norm_num)

def circleMetric : MassMetric configuration := inclusion.inducedMetric planeMetric

/-- The one-particle unit mass metric is the ambient Euclidean inner product. -/
theorem planeMetric_apply (q : Plane) (u v : (Cartesian.configuration 2).Velocity q) :
    planeMetric.form q u v = inner ℝ (show Plane from u) (show Plane from v) := by
  rw [planeMetric, Particles.massMetric_apply]
  have hc (w : Plane) : Particles.component 1 2 0 w = w := by
    ext j
    change w (finProdFinEquiv ((0 : Fin 1), j)) = w j
    have hj : finProdFinEquiv ((0 : Fin 1), j) = j := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [hj]
  simp only [Fin.sum_univ_one, one_mul, hc]

/-- The induced circle metric pairs actual ambient tangent representatives. -/
theorem circleMetric_apply (q : configuration.Carrier) (u v : configuration.Velocity q) :
    circleMetric.form q u v = inner ℝ (ambientVelocity q u) (ambientVelocity q v) := by
  rw [circleMetric, inclusion.inducedMetric_apply, planeMetric_apply]
  rfl

/-- Orthogonal projection preserves pairing against every tangent vector. -/
theorem projection_pairing (q : configuration.Carrier) (w : Plane) (v : configuration.Velocity q) :
    circleMetric.form q (projection q w) v = inner ℝ w (ambientVelocity q v) := by
  have hv := (tangent_representation q (ambientVelocity q v)).mp ⟨v, rfl⟩
  rw [circleMetric_apply, projection_apply, inner_sub_left, inner_smul_left, hv]
  simp

/-- The plane metric has the actual Cartesian second derivative as its acceleration. -/
theorem planeMetric_acceleration {I : TimeInterval}
    (γ : ConfigurationHistory (Cartesian.configuration 2) I) (t : I.Point) :
    planeMetric.leviCivita.acceleration γ t = IntervalCoordinates.acceleration γ t := by
  have hc := Particles.massMetric_compatible 1 2 (fun _ => (1 : ℝ)) (by intro i; norm_num)
  have he := planeMetric.leviCivita_unique (Cartesian.flatConnection 2) hc
  rw [planeMetric.leviCivita.acceleration_eq_of_difference_eq_zero (Cartesian.flatConnection 2)
    γ t (he (γ t) (Set.mem_univ _)), Cartesian.flatConnection_acceleration]

/-- Differentiating the inclusion gives the ambient representative of history velocity. -/
theorem ambient_history_velocity {I : TimeInterval}
    (γ : ConfigurationHistory configuration I) (t : I.Point) :
    IntervalCoordinates.velocity (inclusion.mapHistory γ) t = ambientVelocity (γ t) (γ.velocity t) := by
  exact inclusion.mapHistory_velocity γ t

/-- Differentiating tangency yields the inward normal acceleration on the unit circle. -/
theorem normal_acceleration {I : TimeInterval}
    (γ : ConfigurationHistory configuration I) (t : I.Point) :
    inner ℝ (position (γ t)) (IntervalCoordinates.acceleration (inclusion.mapHistory γ) t) =
      -‖ambientVelocity (γ t) (γ.velocity t)‖ ^ 2 := by
  let ξ : IntervalCoordinates.History I Plane := inclusion.mapHistory γ
  have hz : (fun s => inner ℝ (ξ s) (IntervalCoordinates.velocity ξ s)) = fun _ => 0 := by
    funext s
    change inner ℝ (position (γ s)) (IntervalCoordinates.velocity (inclusion.mapHistory γ) s) = 0
    rw [ambient_history_velocity]
    exact (tangent_representation _ _).mp ⟨γ.velocity s, rfl⟩
  have hd := IntervalCoordinates.rate_bilinear (innerSL ℝ) ξ (IntervalCoordinates.velocity ξ)
    (ξ.contMDiff.of_le (by norm_num)) (IntervalCoordinates.velocity_contMDiff ξ) t
  change IntervalCoordinates.rate (fun s => inner ℝ (ξ s) (IntervalCoordinates.velocity ξ s)) t =
    inner ℝ (IntervalCoordinates.velocity ξ t) (IntervalCoordinates.velocity ξ t) +
      inner ℝ (ξ t) (IntervalCoordinates.acceleration ξ t) at hd
  rw [hz] at hd
  simp only [IntervalCoordinates.rate, mfderiv_const, zero_apply] at hd
  rw [real_inner_self_eq_norm_sq, ambient_history_velocity] at hd
  exact eq_neg_of_add_eq_zero_right hd.symm

/-- Ambient acceleration splits into intrinsic tangential and inward normal terms. -/
theorem ambient_acceleration {I : TimeInterval}
    (γ : ConfigurationHistory configuration I) (t : I.Point) :
    IntervalCoordinates.acceleration (inclusion.mapHistory γ) t =
      ambientVelocity (γ t) (circleMetric.leviCivita.acceleration γ t) -
        ‖ambientVelocity (γ t) (γ.velocity t)‖ ^ 2 • position (γ t) := by
  have hp : projection (γ t) (IntervalCoordinates.acceleration (inclusion.mapHistory γ) t) =
      circleMetric.leviCivita.acceleration γ t := by
    apply circleMetric.flat_injective (γ t)
    ext w
    rw [MassMetric.flat_apply, MassMetric.flat_apply, projection_pairing]
    have h := inclusion.induced_acceleration planeMetric γ t w
    rw [planeMetric_acceleration, planeMetric_apply] at h
    exact h
  have he := projection_apply (γ t) (IntervalCoordinates.acceleration (inclusion.mapHistory γ) t)
  rw [hp, normal_acceleration] at he
  linear_combination (norm := module) -he

/-- The actual inclusion differential respects scalar multiplication. -/
theorem ambientVelocity_smul (q : configuration.Carrier) (c : ℝ) (v : configuration.Velocity q) :
    ambientVelocity q (c • v) = c • ambientVelocity q v :=
  map_smul (inclusion.differential q) c v

/-- Orthogonal tangent projection is metric index raising of the ambient pairing covector. -/
theorem projection_eq_sharp (q : configuration.Carrier) (w : Plane) :
    projection q w = circleMetric.sharp q ((innerSL ℝ w).comp (inclusion.differential q)) := by
  apply circleMetric.flat_injective q
  ext v
  rw [circleMetric.flat_sharp]
  exact projection_pairing q w v

/-- Ambient pairing gives a smooth cotangent section jointly in configuration and ambient vector. -/
theorem ambient_covector_smooth :
    ContMDiff (configuration.model.prod 𝓘(ℝ, Plane)) configuration.cotangentModel ∞
      (fun p : configuration.Carrier × Plane =>
        (⟨p.1, (innerSL ℝ p.2).comp (inclusion.differential p.1)⟩ : configuration.CotangentBundle)) := by
  let U (p : configuration.Carrier × Plane) (q : configuration.Carrier) : ℝ := inner ℝ p.2 (position q)
  have hd (p : configuration.Carrier × Plane) (q : configuration.Carrier) :
      mfderiv configuration.model 𝓘(ℝ, ℝ) (U p) q =
        (innerSL ℝ p.2).comp (inclusion.differential q) := by
    have h := mfderiv_comp q
      ((innerSL ℝ p.2).mdifferentiableAt)
      (inclusion.embedding.contMDiff.mdifferentiable (by simp) q)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  have hf : ContMDiff ((configuration.model.prod 𝓘(ℝ, Plane)).prod configuration.model) 𝓘(ℝ, ℝ) ∞
      (fun p : (configuration.Carrier × Plane) × configuration.Carrier => U p.1 p.2) :=
    ((innerSL ℝ).contMDiff.comp (contMDiff_snd.comp contMDiff_fst)).clm_apply
      (inclusion.embedding.contMDiff.comp contMDiff_snd)
  intro p
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_fst, ?_⟩
  have h := (hf (p, p.1)).mfderiv U Prod.fst contMDiffAt_fst (m := ∞) (by simp)
  convert! h using 1
  funext y
  simp only [hd]
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have hr (r₀ r : ℝ) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).continuousLinearMapAt ℝ r =
        ContinuousLinearMap.id ℝ ℝ := by
    rw [(tangentBundleCore 𝓘(ℝ, ℝ) ℝ).trivializationAt_continuousLinearMapAt (by simp)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  rw [hr]
  change (Bundle.Trivial.trivialization configuration.Carrier ℝ).continuousLinearMapAt ℝ y.1 ∘L _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]

/-- The original choice-defined tangent projection is smooth as a map into the actual tangent bundle. -/
theorem projection_smooth :
    ContMDiff (configuration.model.prod 𝓘(ℝ, Plane)) configuration.model.tangent ∞
      (fun p : configuration.Carrier × Plane =>
        (⟨p.1, projection p.1 p.2⟩ : configuration.KinematicState)) := by
  simp_rw [projection_eq_sharp]
  exact (circleMetric.sharp_smooth.comp contMDiff_fst).clm_bundle_apply ambient_covector_smooth

/-- Projecting an actual tangent representative returns its original intrinsic vector. -/
theorem projection_ambientVelocity (q : configuration.Carrier) (v : configuration.Velocity q) :
    projection q (ambientVelocity q v) = v := by
  apply tangent_representation_injective q
  rw [projection_apply, (tangent_representation q _).mp ⟨v, rfl⟩, zero_smul, sub_zero]

/-- A bounded time window and ambient speed bound lie in a compact set of full admitted states. -/
theorem compact_state_container (a b R : ℝ) :
    ∃ K : Set domain.Point, IsCompact K ∧ ∀ z : domain.Point,
      a ≤ domain.time z → domain.time z ≤ b →
      ‖ambientVelocity (domain.configuration z) (domain.velocity z)‖ ≤ R → z ∈ K := by
  let : CompactSpace configuration.Carrier :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane) 1)
  let f : ℝ × (configuration.Carrier × Plane) → domain.Point :=
    fun p => ⟨(p.1, ⟨p.2.1, projection p.2.1 p.2.2⟩), Set.mem_univ _⟩
  have hf : Continuous f :=
    (continuous_fst.prodMk (projection_smooth.continuous.comp continuous_snd)).subtype_mk _
  let S : Set (ℝ × (configuration.Carrier × Plane)) :=
    Set.Icc a b ×ˢ (Set.univ ×ˢ Metric.closedBall (0 : Plane) R)
  have hS : IsCompact S :=
    isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall (0 : Plane) R))
  refine ⟨f '' S, hS.image hf, ?_⟩
  intro z ha hb hv
  refine ⟨(domain.time z, (domain.configuration z,
    ambientVelocity (domain.configuration z) (domain.velocity z))), ?_, ?_⟩
  · exact ⟨⟨ha, hb⟩, Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  · apply Subtype.ext
    change (domain.time z, (⟨domain.configuration z,
      projection (domain.configuration z) (ambientVelocity (domain.configuration z) (domain.velocity z))⟩ :
      configuration.KinematicState)) = z.val
    rw [projection_ambientVelocity]
    rfl

structure Parameters where
  mass : ℝ
  length : ℝ
  gravity : ℝ
  mass_positive : 0 < mass
  length_positive : 0 < length
  gravity_positive : 0 < gravity

namespace Parameters
variable (P : Parameters)

def metric : MassMetric configuration :=
  circleMetric.scaled (P.mass * P.length ^ 2) (mul_pos P.mass_positive (sq_pos_of_pos P.length_positive))

def potential : SmoothPotential configuration := by
  have hq := inclusion.embedding.contMDiff.comp
    (contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod configuration.model) configuration.model ∞
      (fun x : ℝ × configuration.Carrier => x.2))
  have hy := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : Plane →L[ℝ] ℝ).contMDiff (n := ∞)).comp hq
  exact ⟨fun tq => P.mass * P.gravity * P.length * position tq.2 1, contMDiff_const.mul hy⟩

def mechanicalModel : NewtonianModel :=
  ⟨configuration, domain, P.metric, circleMetric.leviCivita, P.potential.conservativeForce domain⟩

abbrev model := P.mechanicalModel.model

def e₂ : Plane := EuclideanSpace.single 1 1

/-- The actual configuration differential of the pendulum potential. -/
theorem potential_configurationDifferential (t : ℝ) (q : configuration.Carrier)
    (v : configuration.Velocity q) :
    P.potential.toPotential.configurationDifferential t q v =
      (P.mass * P.gravity * P.length) * ambientVelocity q v 1 := by
  rw [SmoothPotential.configurationDifferential_eq_mfderiv]
  let l : Plane →L[ℝ] ℝ :=
    (P.mass * P.gravity * P.length) • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have hi := inclusion.embedding.contMDiff.mdifferentiable (by simp) q
  have hl := (l.contMDiff (n := ∞)).mdifferentiable (by simp) (position q)
  have he := mfderiv_comp_apply q hl hi v
  rw [mfderiv_eq_fderiv, l.fderiv] at he
  exact he

/-- The conservative force is the metric covector of projected downward acceleration. -/
theorem force_flat_projection (z : domain.Point) :
    (P.potential.conservativeForce domain).toFun z =
      P.metric.flat (domain.configuration z)
        ((-(P.gravity / P.length)) • projection (domain.configuration z) e₂) := by
  ext v
  change -P.potential.toPotential.configurationDifferential (domain.time z)
      (domain.configuration z) v = _
  rw [P.potential_configurationDifferential]
  change -((P.mass * P.gravity * P.length) * ambientVelocity (domain.configuration z) v 1) =
    (P.mass * P.length ^ 2) * circleMetric.form (domain.configuration z)
      ((-(P.gravity / P.length)) • projection (domain.configuration z) e₂) v
  rw [map_smul, smul_apply, smul_eq_mul, projection_pairing]
  rw [show inner ℝ e₂ (ambientVelocity (domain.configuration z) v) =
    ambientVelocity (domain.configuration z) v 1 by simp [e₂, EuclideanSpace.inner_single_left]]
  field_simp [ne_of_gt P.length_positive]

/-- The intrinsic pendulum equation in the actual tangent fiber. -/
theorem intrinsic_equation {I : TimeInterval} (γ : AdmissibleHistory domain I) :
    γ.IsMotion P.model.law ↔ ∀ t,
      circleMetric.leviCivita.acceleration γ.history t =
        (-(P.gravity / P.length)) • projection (γ.history t) e₂ := by
  rw [P.mechanicalModel.isMotion_iff_Newton γ]
  apply forall_congr'
  intro t
  change P.metric.flat (γ.history t) (circleMetric.leviCivita.acceleration γ.history t) =
    (P.potential.conservativeForce domain).toFun (γ.stateHistory t) ↔ _
  rw [P.force_flat_projection]
  exact P.metric.flat_injective (γ.history t) |>.eq_iff

/-- The original intrinsic motion equation is equivalent to the full ambient equation along a history. -/
theorem isMotion_iff_ambient_history {I : TimeInterval} (γ : AdmissibleHistory domain I) :
    γ.IsMotion P.model.law ↔ ∀ t,
      IntervalCoordinates.acceleration (inclusion.mapHistory γ.history) t =
        -‖ambientVelocity (γ.history t) (γ.history.velocity t)‖ ^ 2 • position (γ.history t) -
          (P.gravity / P.length) • ambientProjection (γ.history t) e₂ := by
  rw [P.intrinsic_equation]
  apply forall_congr'
  intro t
  have he := ambient_acceleration γ.history t
  have hp : ambientVelocity (γ.history t)
      ((-(P.gravity / P.length)) • projection (γ.history t) e₂) =
      (-(P.gravity / P.length)) • ambientProjection (γ.history t) e₂ := by
    rw [ambientVelocity_smul, projection_apply]
    rfl
  constructor
  · intro h
    rw [he, h, hp]
    module
  · intro h
    apply tangent_representation_injective (γ.history t)
    rw [hp]
    rw [h] at he
    linear_combination (norm := module) -he

/-- The ambient pendulum equation retains a merely C¹ normalized state curve on the left. -/
theorem ambient_equation {I : TimeInterval}
    (η : ContMDiffMap 𝓘(ℝ, ℝ) configuration.evolutionModel I.Point domain.Point 1)
    (hclock : ∀ t, domain.time (η t) = t.val) :
    (∃ γ : AdmissibleHistory domain I, γ.IsMotion P.model.law ∧ ∀ t, γ.stateHistory t = η t) ↔
      ∀ t,
        IntervalCoordinates.rate (fun s => position (domain.configuration (η s))) t =
          ambientVelocity (domain.configuration (η t)) (domain.velocity (η t)) ∧
        IntervalCoordinates.rate
          (fun s => ambientVelocity (domain.configuration (η s)) (domain.velocity (η s))) t =
          -‖ambientVelocity (domain.configuration (η t)) (domain.velocity (η t))‖ ^ 2 •
            position (domain.configuration (η t)) -
          (P.gravity / P.length) • ambientProjection (domain.configuration (η t)) e₂ := by
  have hγeq (γ : AdmissibleHistory domain I) (he : ∀ t, γ.stateHistory t = η t) :
      (∀ t,
        IntervalCoordinates.rate (fun s => position (domain.configuration (η s))) t =
          ambientVelocity (domain.configuration (η t)) (domain.velocity (η t)) ∧
        IntervalCoordinates.rate
          (fun s => ambientVelocity (domain.configuration (η s)) (domain.velocity (η s))) t =
          -‖ambientVelocity (domain.configuration (η t)) (domain.velocity (η t))‖ ^ 2 •
            position (domain.configuration (η t)) -
          (P.gravity / P.length) • ambientProjection (domain.configuration (η t)) e₂) ↔
      γ.IsMotion P.model.law := by
    have hη : η = (⟨γ.stateHistory, γ.stateHistory_contMDiff⟩ :
        ContMDiffMap 𝓘(ℝ, ℝ) configuration.evolutionModel I.Point domain.Point 1) := by
      apply DFunLike.ext
      intro t
      exact (he t).symm
    subst η
    have hv : (fun s => ambientVelocity (γ.history s) (γ.history.velocity s)) =
        IntervalCoordinates.velocity (inclusion.mapHistory γ.history) :=
      (funext (ambient_history_velocity γ.history)).symm
    change (∀ t,
      IntervalCoordinates.velocity (inclusion.mapHistory γ.history) t =
        ambientVelocity (γ.history t) (γ.history.velocity t) ∧
      IntervalCoordinates.rate (fun s => ambientVelocity (γ.history s) (γ.history.velocity s)) t = _) ↔ _
    simp only [ambient_history_velocity, true_and]
    rw [hv]
    exact (P.isMotion_iff_ambient_history γ).symm
  constructor
  · rintro ⟨γ, hγ, he⟩
    exact (hγeq γ he).mpr hγ
  · intro h
    have hq : ContMDiff 𝓘(ℝ, ℝ) configuration.model 1
        (fun t => domain.configuration (η t)) :=
      (domain.configuration_smooth.of_le (by simp)).comp η.contMDiff
    have hv (t : I.Point) : mfderiv 𝓘(ℝ, ℝ) configuration.model
        (fun s => domain.configuration (η s)) t (1 : ℝ) = domain.velocity (η t) := by
      apply tangent_representation_injective (domain.configuration (η t))
      have hd := mfderiv_comp_apply t
        (inclusion.embedding.contMDiff.mdifferentiable (by simp) _)
        (hq.mdifferentiable (by norm_num) t) (1 : ℝ)
      exact hd.symm.trans (h t).1
    have hc (φ : ConfigurationChart configuration) (t : I.Point)
        (ht : domain.configuration (η t) ∈ φ.chart.source) :
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, configuration.ModelSpace)
          (fun s => φ.chart (domain.configuration (η s))) t (1 : ℝ) =
          (φ.stateChart domain (η t)).2.2 := by
      have hd := mfderiv_comp_apply t
        (((φ.smooth _ ht).contMDiffAt (φ.chart.open_source.mem_nhds ht)).mdifferentiableAt (by simp))
        (hq.mdifferentiable (by norm_num) t) (1 : ℝ)
      rw [hv] at hd
      exact hd
    obtain ⟨γ, he⟩ := exists_admissibleHistory_of_stateCurve η η.contMDiff hclock hc
    exact ⟨γ, (hγeq γ he).mp h, he⟩

/-- The angular pendulum equation, valid for any C² angular lift, hence for every angle-chart history. -/
theorem angular_equation {I : TimeInterval} (γ : AdmissibleHistory domain I)
    (θ : IntervalCoordinates.History I ℝ)
    (hθ : ∀ t, position (γ.history t) = WithLp.toLp 2 ![Real.sin (θ t), -Real.cos (θ t)]) :
    γ.IsMotion P.model.law ↔ ∀ t,
      IntervalCoordinates.acceleration θ t = -(P.gravity / P.length) * Real.sin (θ t) := by
  have hp (t : I.Point) : position (γ.history t) = CircleKinematics.position (θ t) :=
    (hθ t).trans (CircleKinematics.position_eq (θ t)).symm
  have he : (inclusion.mapHistory γ.history : IntervalCoordinates.History I Plane) =
      CircleKinematics.history θ := by
    apply DFunLike.ext
    exact hp
  have hv (t : I.Point) : ambientVelocity (γ.history t) (γ.history.velocity t) =
      IntervalCoordinates.velocity θ t • CircleKinematics.tangent (θ t) := by
    rw [← ambient_history_velocity, he, CircleKinematics.history_velocity]
  have hproj (t : I.Point) : ambientProjection (γ.history t) e₂ =
      Real.sin (θ t) • CircleKinematics.tangent (θ t) := by
    change e₂ - inner ℝ (position (γ.history t)) e₂ • position (γ.history t) = _
    rw [hp]
    exact CircleKinematics.projected_vertical (θ t)
  rw [P.isMotion_iff_ambient_history γ]
  apply forall_congr'
  intro t
  rw [he, CircleKinematics.history_acceleration, hv, norm_smul, mul_pow,
    CircleKinematics.tangent_norm_sq, mul_one, Real.norm_eq_abs, sq_abs, hp, hproj]
  constructor
  · intro h
    apply smul_left_injective ℝ (CircleKinematics.tangent_ne_zero (θ t))
    linear_combination (norm := module) h
  · intro h
    rw [h]
    module

def energy (z : domain.Point) : ℝ :=
  (1 / 2 : ℝ) * P.mass * P.length ^ 2 * ‖ambientVelocity (domain.configuration z) (domain.velocity z)‖ ^ 2 +
    P.mass * P.gravity * P.length * position (domain.configuration z) 1

/-- The prescribed pendulum potential has no explicit time dependence. -/
theorem potential_timeDerivative (t : ℝ) (q : configuration.Carrier) :
    P.potential.toPotential.timeDerivative t q = 0 := by
  have hU := P.potential.contMDiff.mdifferentiable (by simp) (t, q)
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod configuration.model)
      (fun r : ℝ => (r, q)) t
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] configuration.Velocity q)) :=
    (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const q t)
  have h := mfderiv_comp_apply t hU hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv] at h
  change (show ℝ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun _ : ℝ => P.mass * P.gravity * P.length * position q 1) t (1 : ℝ)) =
    P.potential.toPotential.timeDerivative t q at h
  simpa only [mfderiv_const, zero_apply] using h.symm

theorem energy_conserved : P.model.law.IsFirstIntegral P.energy := by
  let V : PotentialDecomposition (P.potential.conservativeForce domain) :=
    { potential := P.potential.toPotential
      residual := GeneralizedForceLaw.zero domain
      equation := by intro z; exact (add_zero _).symm }
  have hc : circleMetric.leviCivita.IsMetricCompatible P.metric :=
    circleMetric.leviCivita_compatible.scaled (P.mass * P.length ^ 2)
      (mul_pos P.mass_positive (sq_pos_of_pos P.length_positive))
  have he : V.mechanicalEnergy P.metric = P.energy := by
    funext z
    change (1 / 2 : ℝ) * ((P.mass * P.length ^ 2) *
      circleMetric.form (domain.configuration z) (domain.velocity z) (domain.velocity z)) +
      P.mass * P.gravity * P.length * position (domain.configuration z) 1 = _
    rw [circleMetric_apply, real_inner_self_eq_norm_sq]
    dsimp only [energy]
    ring_nf
  change (P.metric.lawOfForce circleMetric.leviCivita (P.potential.conservativeForce domain)).IsFirstIntegral _
  rw [← he]
  exact V.mechanicalEnergy_conserved P.metric circleMetric.leviCivita hc
    P.potential_timeDerivative rfl

/-- Every energy surface of the original pendulum has a uniform ambient speed bound. -/
theorem energy_surface_bounded (c : ℝ) :
    ∃ R : ℝ, ∀ z : domain.Point, P.energy z = c →
      ‖ambientVelocity (domain.configuration z) (domain.velocity z)‖ ≤ R := by
  let A : ℝ := (1 / 2 : ℝ) * P.mass * P.length ^ 2
  let B : ℝ := P.mass * P.gravity * P.length
  have hA : 0 < A := mul_pos (mul_pos (by norm_num) P.mass_positive)
    (sq_pos_of_pos P.length_positive)
  have hB : 0 < B := mul_pos (mul_pos P.mass_positive P.gravity_positive) P.length_positive
  refine ⟨max 1 ((|c| + B) / A), ?_⟩
  intro z he
  let v : ℝ := ‖ambientVelocity (domain.configuration z) (domain.velocity z)‖
  have hq : ‖position (domain.configuration z)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, position] using (domain.configuration z).property
  have hy : |position (domain.configuration z) 1| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hq] using PiLp.norm_apply_le (position (domain.configuration z)) 1
  have hy' := (abs_le.mp hy).1
  change A * v ^ 2 + B * position (domain.configuration z) 1 = c at he
  have hv : A * v ^ 2 ≤ |c| + B := by
    nlinarith [le_abs_self c, mul_nonneg (le_of_lt hB) (show 0 ≤ position (domain.configuration z) 1 + 1 by linarith)]
  have hv' : v ^ 2 ≤ (|c| + B) / A := (le_div_iff₀ hA).mpr (by nlinarith [hv])
  let R : ℝ := max 1 ((|c| + B) / A)
  have hR : 1 ≤ R := le_max_left _ _
  have hvR : v ^ 2 ≤ R := hv'.trans (le_max_right _ _)
  have hRR : R ≤ R ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ R)).mp (hvR.trans hRR)

/-- Energy and compact-state continuation exclude finite endpoints of any maximal pendulum motion. -/
theorem maximal_interval_eq_top {I : TimeInterval} (γ : Motion P.model I) (hmax : γ.IsMaximal) :
    I.openSet = ⊤ := by
  let t₀ : I.Point := Classical.choice inferInstance
  obtain ⟨R, hR⟩ := P.energy_surface_bounded (P.energy (γ.admissibleHistory.stateHistory t₀))
  have he := (P.model.law.firstIntegral_iff_constant_on_motions P.energy P.energy_conserved.1).mp
    P.energy_conserved I γ.admissibleHistory γ.equation
  have hv (t : I.Point) :
      ‖ambientVelocity (domain.configuration (γ.admissibleHistory.stateHistory t))
        (domain.velocity (γ.admissibleHistory.stateHistory t))‖ ≤ R := hR _ (he t t₀)
  have hu : ¬ BddAbove (I.openSet : Set ℝ) := by
    intro hI
    obtain ⟨K, hK, hstay⟩ := compact_state_container (sSup (I.openSet : Set ℝ) - 1)
      (sSup (I.openSet : Set ℝ)) R
    apply γ.not_remain_compact_near_sup hmax hI hK
    refine ⟨sSup (I.openSet : Set ℝ) - 1, by linarith, ?_⟩
    intro t ht
    exact hstay _ ht.le (le_csSup hI t.property) (hv t)
  have hl : ¬ BddBelow (I.openSet : Set ℝ) := by
    intro hI
    obtain ⟨K, hK, hstay⟩ := compact_state_container (sInf (I.openSet : Set ℝ))
      (sInf (I.openSet : Set ℝ) + 1) R
    apply γ.not_remain_compact_near_inf hmax hI hK
    refine ⟨sInf (I.openSet : Set ℝ) + 1, by linarith, ?_⟩
    intro t ht
    exact hstay _ (csInf_le hI t.property) ht.le (hv t)
  apply top_unique
  intro t _
  obtain ⟨a, ha, hat⟩ := not_bddBelow_iff.mp hl t
  obtain ⟨b, hb, htb⟩ := not_bddAbove_iff.mp hu t
  exact I.ordConnected.out ha hb ⟨hat.le, htb.le⟩

theorem complete : P.model.IsComplete := by
  intro z₀
  exact P.maximal_interval_eq_top (MaximalMotion.motion P.model z₀) (MaximalMotion.isMaximal P.model z₀)
end Parameters
end AOCM.Pendulum
