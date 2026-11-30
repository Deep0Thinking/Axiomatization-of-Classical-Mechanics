module

public import AOCM.Constraints.Multipliers
public import AOCM.Models.ConstrainedPendulum
public import AOCM.Models.Pendulum
public import AOCM.Models.SphericalConstraint

/-!
# Spherical reactions and constrained pendulum equilibria
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM.HolonomicExamples
variable {Q M : ConfigurationManifold}

/-- A full-domain ideal system with identically zero applied force. -/
def unforced (h : MassMetric M) (i : HolonomicConstraint Q M) : HolonomicNewtonianModel where
  ambient := M
  ambientMetric := h
  configuration := Q
  constraint := i
  domain := Examples.fullDomain Q
  applied := fun _ => 0
  regular := (Bundle.contMDiff_zeroSection ℝ (F := M.CotangentModelSpace) M.Covector).comp
    (i.embedding.contMDiff.comp (Examples.fullDomain Q).configuration_smooth)

/-- An ideal holonomic motion with zero applied force is a free history for the induced metric. -/
theorem unforced_ideal_iff_free (h : MassMetric M) (i : HolonomicConstraint Q M)
    {I : TimeInterval} (γ : AdmissibleHistory (unforced h i).domain I) :
    (unforced h i).IsIdealMotion γ ↔ (unforced h i).metric.leviCivita.IsFreeHistory γ.history := by
  rw [((unforced h i).ideal_iff_intrinsic γ).2,
    (unforced h i).newtonianModel.isMotion_iff_Newton]
  apply forall_congr'
  intro t
  change (unforced h i).metric.flat (γ.history t)
    ((unforced h i).metric.leviCivita.acceleration γ.history t) = 0 ↔ _
  exact (map_eq_zero_iff _ ((unforced h i).metric.flat_injective (γ.history t)))

def appliedPotential (i : HolonomicConstraint Q M) (V : SmoothScalar M)
    (z : (Examples.fullDomain Q).Point) : M.Covector (i.toFun z.val.2.proj) :=
  -mfderiv M.model 𝓘(ℝ, ℝ) V (i.toFun z.val.2.proj)

theorem appliedPotential_regular (i : HolonomicConstraint Q M) (V : SmoothScalar M) :
    ContMDiff Q.evolutionModel M.cotangentModel ∞
      (fun z : (Examples.fullDomain Q).Point =>
        (⟨i.toFun z.val.2.proj, appliedPotential i V z⟩ : M.CotangentBundle)) := by
  have hd : ContMDiff M.model M.cotangentModel ∞
      (fun x => (⟨x, mfderiv M.model 𝓘(ℝ, ℝ) V x⟩ : M.CotangentBundle)) :=
    fun x => scalarDifferential_contMDiffAt (V.contMDiff x)
  exact hd.neg_section.comp
    (i.embedding.contMDiff.comp (Examples.fullDomain Q).configuration_smooth)

def potentialModel (h : MassMetric M) (i : HolonomicConstraint Q M) (V : SmoothScalar M) :
    HolonomicNewtonianModel :=
  ⟨M, h, Q, i, Examples.fullDomain Q, appliedPotential i V, appliedPotential_regular i V⟩

end AOCM.HolonomicExamples

namespace AOCM.ConstrainedPendulum
open Cartesian HolonomicExamples
variable {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration 2)}

/-- A nonzero point on the vertical axis is a constrained equilibrium of the vertical potential. -/
theorem vertical_equilibrium (h : MassMetric (configuration 2))
    (f : ConstraintEquations i 1) (r : ℝ) (hf : f.function = SphericalConstraint.function 2 r)
    (m g : ℝ) (q : Q.Carrier) (y : ℝ) (hy : y ≠ 0)
    (hq : i.toFun q = WithLp.toLp 2 ![0,y]) :
    (potentialModel h i (potential m g)).IsEquilibrium q := by
  let C := potentialModel h i (potential m g)
  apply (C.equilibrium_iff_critical rfl (potential m g) (fun _ => rfl) q).mpr
  rw [C.pullScalar_differential]
  change (mfderiv (configuration 2).model 𝓘(ℝ, ℝ) (potential m g) (i.toFun q)).comp
    (i.differential q) = 0
  rw [potential_differential]
  apply ContinuousLinearMap.ext
  intro v
  let u : Plane := i.differential q v
  have hz := f.tangent_le_kernel q ⟨v, rfl⟩
  have hp : f.differential 0 (i.toFun q) (i.differential q v) = 0 := by
    rw [f.differential_apply]
    exact congrArg (fun a : Space 1 => a 0) hz
  rw [SphericalConstraint.differential_eq f hf] at hp
  change inner ℝ (show Plane from i.toFun q) u = 0 at hp
  rw [hq, vertical_position] at hp
  have he : y * u 1 = 0 := by simpa [EuclideanSpace.inner_single_left] using hp
  have hu : u 1 = 0 := (mul_eq_zero.mp he).resolve_left hy
  change m*g*u 1 = 0
  rw [hu, mul_zero]

end AOCM.ConstrainedPendulum

namespace AOCM.SphericalConstraint
open Cartesian HolonomicExamples
variable {d : ℕ} {Q : ConfigurationManifold} {i : HolonomicConstraint Q (configuration d)}
  (f : ConstraintEquations i 1) {r : ℝ} (hf : f.function = function d r)
include hf

/-- With no applied force, the sphere multiplier equation has squared ambient speed on its right-hand side. -/
theorem unforced_rhs (m : ℝ) (hm : 0 < m)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) :
    (unforced (scalarMassMetric d m hm) i).multiplierRHS f z 0 =
      ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 := by
  change (scalarMassMetric d m hm).hessian (f.component 0) _ _ _ + f.differential 0 _
    ((scalarMassMetric d m hm).sharp _ 0) = _
  rw [map_zero, map_zero, add_zero, component_eq f hf, scalar_hessian,
    real_inner_self_eq_norm_sq]
  rfl

/-- The original inverse-Gram formula gives the negative mass times squared speed divided by squared radius. -/
theorem unforced_multiplier (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) :
    (unforced (scalarMassMetric d m hm) i).multipliers f z 0 =
      -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2 := by
  unfold HolonomicNewtonianModel.multipliers
  simp only [Pi.neg_apply, Matrix.inv_subsingleton, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
  change -((f.gram (scalarMassMetric d m hm) z.val.2.proj 0 0)⁻¹ *
    (unforced (scalarMassMetric d m hm) i).multiplierRHS f z 0) = _
  rw [gram_eq f hf m hm hr, unforced_rhs f hf]
  field_simp

/-- The reconstructed sphere reaction is the inward radial covector with the exact multiplier. -/
theorem unforced_reaction (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point) (w : Space d) :
    (unforced (scalarMassMetric d m hm) i).reactionState f z w =
      (-m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2) *
        inner ℝ (show Space d from i.toFun z.val.2.proj) w := by
  simp only [HolonomicNewtonianModel.reactionState, Fin.sum_univ_one,
    smul_apply, smul_eq_mul]
  rw [unforced_multiplier f hf m hm hr, differential_eq f hf]
  rfl

/-- At every state with nonzero velocity, the reconstructed sphere reaction is nonzero. -/
theorem unforced_reaction_ne_zero (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    (z : (unforced (scalarMassMetric d m hm) i).domain.Point)
    (hu : (show Space d from i.differential z.val.2.proj z.val.2.snd) ≠ 0) :
    (unforced (scalarMassMetric d m hm) i).reactionState f z ≠ 0 := by
  intro hzero
  have he := congrArg (fun α => α (i.toFun z.val.2.proj)) hzero
  rw [unforced_reaction f hf m hm hr, real_inner_self_eq_norm_sq,
    norm_position f hf hr] at he
  have hn : 0 < ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hcancel : (-m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 / r ^ 2) * r ^ 2 =
      -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 := by
    field_simp
  rw [hcancel] at he
  change -m * ‖(show Space d from i.differential z.val.2.proj z.val.2.snd)‖ ^ 2 = 0 at he
  nlinarith

/-- The reconstructed ideal-motion equation is exactly the ambient centripetal-acceleration equation. -/
theorem unforced_ideal_iff_ambient (m : ℝ) (hm : 0 < m) (hr : 0 < r)
    {I : TimeInterval} (γ : AdmissibleHistory (unforced (scalarMassMetric d m hm) i).domain I) :
    (unforced (scalarMassMetric d m hm) i).IsIdealMotion γ ↔ ∀ t,
      IntervalCoordinates.acceleration (i.mapHistory γ.history) t =
        (-‖(show Space d from (i.mapHistory γ.history).velocity t)‖ ^ 2 / r ^ 2) •
          (show Space d from i.toFun (γ.history t)) := by
  let h := scalarMassMetric d m hm
  let C := unforced h i
  rw [(C.multiplier_reconstruction f γ).1]
  apply forall_congr'
  intro t
  let b := -‖(show Space d from (i.mapHistory γ.history).velocity t)‖ ^ 2 / r ^ 2
  have hρ : C.reactionStateAlong f γ t = h.flat (i.toFun (γ.history t))
      (b • (show Space d from i.toFun (γ.history t))) := by
    apply ContinuousLinearMap.ext
    intro w
    change C.reactionState f (γ.stateHistory t) w = h.form _ _ w
    rw [unforced_reaction f hf m hm hr, scalarMassMetric_apply, real_inner_smul_left]
    dsimp [b]
    rw [i.mapHistory_velocity]
    change (-m * ‖(show Space d from i.differential (γ.history t) (γ.history.velocity t))‖ ^ 2 / r ^ 2) *
      inner ℝ (show Space d from i.toFun (γ.history t)) (show Space d from w) =
      m * ((-‖(show Space d from i.differential (γ.history t) (γ.history.velocity t))‖ ^ 2 / r ^ 2) *
        inner ℝ (show Space d from i.toFun (γ.history t)) (show Space d from w))
    ring
  have hzero : C.appliedAlong γ t = 0 := rfl
  rw [hzero, zero_add, hρ]
  change h.flat _ (h.leviCivita.acceleration (i.mapHistory γ.history) t) = h.flat _ (b • _) ↔ _
  rw [scalarMassMetric_acceleration]
  exact (h.flat_injective _).eq_iff

end AOCM.SphericalConstraint

namespace AOCM.HolonomicExamples

/-- Particle on a sphere: the constraint equation, Gram matrix and reconstructed ideal reaction. -/
theorem sphere_reaction (d : ℕ) (hd : 2 ≤ d) (m r : ℝ) (hm : 0 < m) (hr : 0 < r) :
    ∃ (h : MassMetric (Cartesian.configuration d)) (Q : ConfigurationManifold)
      (i : HolonomicConstraint Q (Cartesian.configuration d)) (f : ConstraintEquations i 1),
      (∀ (x u v : Cartesian.Space d), h.form x u v = m * inner ℝ u v) ∧
      Q.dim = d-1 ∧ Set.range i.toFun = {x : Cartesian.Space d | ‖x‖ = r} ∧
      (∀ x : Cartesian.Space d, f.function x = WithLp.toLp 2 ![(‖x‖^2-r^2)/2]) ∧
      let C := unforced h i
      (∀ q, f.gram h q 0 0 = r^2/m) ∧
      (∀ z : C.domain.Point,
        let u : Cartesian.Space d := i.differential z.val.2.proj z.val.2.snd
        C.multiplierRHS f z 0 = ‖u‖^2 ∧ C.multipliers f z 0 = -m * ‖u‖^2/r^2 ∧
        (∀ w : Cartesian.Space d, C.reactionState f z w =
          (-m * ‖u‖^2/r^2) * inner ℝ (show Cartesian.Space d from i.toFun z.val.2.proj) w) ∧
        i.IsIdealReaction z.val.2.proj (C.reactionState f z) ∧
        (u ≠ 0 → C.reactionState f z ≠ 0)) ∧
      (∀ (I : TimeInterval) (γ : AdmissibleHistory C.domain I),
        (C.IsIdealMotion γ ↔ ∀ t,
          IntervalCoordinates.acceleration (i.mapHistory γ.history) t =
            (-‖(show Cartesian.Space d from (i.mapHistory γ.history).velocity t)‖^2/r^2) •
              (show Cartesian.Space d from i.toFun (γ.history t))) ∧
        (C.IsIdealMotion γ ↔ C.metric.leviCivita.IsFreeHistory γ.history)) := by
  obtain ⟨Q, i, f, hdim, him, hf⟩ := SphericalConstraint.exists_constraint d (by omega) r hr
  let h := Cartesian.scalarMassMetric d m hm
  refine ⟨h, Q, i, f, Cartesian.scalarMassMetric_apply d m hm, hdim, him, ?_, ?_⟩
  · intro x
    rw [hf]
    exact SphericalConstraint.function_apply d r x
  · refine ⟨SphericalConstraint.gram_eq f hf m hm hr, ?_, ?_⟩
    · intro z
      exact ⟨SphericalConstraint.unforced_rhs f hf m hm z,
        SphericalConstraint.unforced_multiplier f hf m hm hr z,
        SphericalConstraint.unforced_reaction f hf m hm hr z,
        (unforced h i).reactionState_ideal f z,
        SphericalConstraint.unforced_reaction_ne_zero f hf m hm hr z⟩
    · intro I γ
      exact ⟨SphericalConstraint.unforced_ideal_iff_ambient f hf m hm hr γ,
        unforced_ideal_iff_free h i γ⟩

/-- An arbitrary-radius circle has two vertical equilibria, strict potential extrema, and no ambient potential critical point. -/
theorem pendulum_equilibria (m r g : ℝ) (hm : 0 < m) (hr : 0 < r) (hg : 0 < g) :
    ∃ (h : MassMetric (Cartesian.configuration 2)) (Q : ConfigurationManifold)
      (i : HolonomicConstraint Q (Cartesian.configuration 2))
      (V : SmoothScalar (Cartesian.configuration 2)),
      (∀ (x u v : Cartesian.Space 2), h.form x u v = m * inner ℝ u v) ∧
      Q.dim = 1 ∧ Set.range i.toFun = {x : Cartesian.Space 2 | ‖x‖ = r} ∧
      (∀ x : Cartesian.Space 2, V x = m*g*x 1) ∧
      (∀ x : Cartesian.Space 2,
        (show ℝ from mfderiv (Cartesian.configuration 2).model 𝓘(ℝ, ℝ) V x
          (EuclideanSpace.single (1 : Fin 2) 1)) = m*g) ∧
      let C := potentialModel h i V
      ∃ bottom top : Q.Carrier,
        i.toFun bottom = WithLp.toLp 2 ![0,-r] ∧ i.toFun top = WithLp.toLp 2 ![0,r] ∧
        C.IsEquilibrium bottom ∧ C.IsEquilibrium top ∧
        (∀ q, q ≠ bottom → V (i.toFun bottom) < V (i.toFun q)) ∧
        (∀ q, q ≠ top → V (i.toFun q) < V (i.toFun top)) ∧
        ∃ s : ContMDiffMap 𝓘(ℝ, ℝ) Q.model ℝ Q.Carrier ∞,
          (∀ θ, i.toFun (s θ) = WithLp.toLp 2 ![r*Real.sin θ, -r*Real.cos θ]) ∧
          (∀ θ, V (i.toFun (s θ)) = -m*g*r*Real.cos θ) ∧
          (∀ θ, deriv (fun a => V (i.toFun (s a))) θ = m*g*r*Real.sin θ) ∧
          (∀ θ, deriv (deriv (fun a => V (i.toFun (s a)))) θ = m*g*r*Real.cos θ) := by
  obtain ⟨Q, i, f, hdim, him, hf⟩ := SphericalConstraint.exists_constraint 2 (by norm_num) r hr
  let h := Cartesian.scalarMassMetric 2 m hm
  let V := ConstrainedPendulum.potential m g
  refine ⟨h, Q, i, V, Cartesian.scalarMassMetric_apply 2 m hm, hdim, him,
    ConstrainedPendulum.potential_apply m g, ConstrainedPendulum.potential_vertical_derivative m g, ?_⟩
  have hbottom : (WithLp.toLp 2 ![0,-r] : Cartesian.Space 2) ∈ Set.range i.toFun := by
    rw [him]
    change ‖(WithLp.toLp 2 ![0,-r] : Cartesian.Space 2)‖ = r
    rw [ConstrainedPendulum.vertical_position_norm]
    simp [abs_of_pos hr]
  have htop : (WithLp.toLp 2 ![0,r] : Cartesian.Space 2) ∈ Set.range i.toFun := by
    rw [him]
    change ‖(WithLp.toLp 2 ![0,r] : Cartesian.Space 2)‖ = r
    rw [ConstrainedPendulum.vertical_position_norm, abs_of_pos hr]
  obtain ⟨bottom, hb⟩ := hbottom
  obtain ⟨top, ht⟩ := htop
  refine ⟨bottom, top, hb, ht,
    ConstrainedPendulum.vertical_equilibrium h f r hf m g bottom (-r) (neg_ne_zero.mpr (ne_of_gt hr)) hb,
    ConstrainedPendulum.vertical_equilibrium h f r hf m g top r (ne_of_gt hr) ht, ?_, ?_, ?_⟩
  · intro q hq
    have hn := SphericalConstraint.norm_position f hf hr q
    have he : (show Cartesian.Space 2 from i.toFun q) ≠ WithLp.toLp 2 ![0,-r] := by
      intro hq'
      exact hq (i.embedding.isEmbedding.injective (hq'.trans hb.symm))
    have hs := (ConstrainedPendulum.strict_vertical_bounds r hr _ hn).1 he
    change ConstrainedPendulum.potential m g (i.toFun bottom) < ConstrainedPendulum.potential m g (i.toFun q)
    rw [hb, ConstrainedPendulum.potential_apply, ConstrainedPendulum.potential_apply]
    exact mul_lt_mul_of_pos_left hs (mul_pos hm hg)
  · intro q hq
    have hn := SphericalConstraint.norm_position f hf hr q
    have he : (show Cartesian.Space 2 from i.toFun q) ≠ WithLp.toLp 2 ![0,r] := by
      intro hq'
      exact hq (i.embedding.isEmbedding.injective (hq'.trans ht.symm))
    have hs := (ConstrainedPendulum.strict_vertical_bounds r hr _ hn).2 he
    change ConstrainedPendulum.potential m g (i.toFun q) < ConstrainedPendulum.potential m g (i.toFun top)
    rw [ht, ConstrainedPendulum.potential_apply, ConstrainedPendulum.potential_apply]
    exact mul_lt_mul_of_pos_left hs (mul_pos hm hg)
  · obtain ⟨s, hs⟩ := ConstrainedPendulum.exists_angular_parameterization r hr him
    exact ⟨s, hs, ConstrainedPendulum.angular_potential m g r s hs⟩
end AOCM.HolonomicExamples

namespace AOCM.Pendulum

/-- The lower vertical configuration of the unit-circle pendulum. -/
def bottom : configuration.Carrier :=
  ⟨EuclideanSpace.single (1 : Fin 2) (-1), by simp⟩

/-- The upper vertical configuration of the unit-circle pendulum. -/
def top : configuration.Carrier :=
  ⟨EuclideanSpace.single (1 : Fin 2) 1, by simp⟩

namespace Parameters
variable (P : Parameters)

/-- Both vertical configurations are rest motions of the original pendulum model. -/
theorem vertical_rest_motion (I : TimeInterval) (q : configuration.Carrier)
    (hq : q = bottom ∨ q = top) :
    (Examples.stationaryHistory configuration I q).IsMotion P.model.law := by
  apply (P.intrinsic_equation _).mpr
  intro t
  rw [circleMetric.leviCivita.acceleration_eq_zero_of_constant _ q (fun _ => rfl) t]
  have hp : projection q e₂ = 0 := by
    apply tangent_representation_injective q
    rw [projection_apply]
    rw [show ambientVelocity q 0 = 0 by exact map_zero (inclusion.differential q)]
    change ambientProjection q e₂ = 0
    rcases hq with rfl | rfl
    · simp [ambientProjection, position, bottom, e₂,
        EuclideanSpace.inner_single_left]
      ext j
      fin_cases j <;> simp
    · simp [ambientProjection, position, top, e₂]
  change 0 = (-(P.gravity / P.length)) • projection q e₂
  rw [hp, smul_zero]

/-- The lower and upper configurations are the strict global potential extrema. -/
theorem potential_strict_extrema (t : ℝ) :
    (∀ q : configuration.Carrier, q ≠ bottom →
      P.potential (t, bottom) < P.potential (t, q)) ∧
    (∀ q : configuration.Carrier, q ≠ top →
      P.potential (t, q) < P.potential (t, top)) := by
  have hc : 0 < P.mass * P.gravity * P.length :=
    mul_pos (mul_pos P.mass_positive P.gravity_positive) P.length_positive
  have hn (q : configuration.Carrier) : ‖position q‖ = 1 := by
    simp [position]
  constructor
  · intro q hq
    have hne : position q ≠ WithLp.toLp 2 ![0, -(1 : ℝ)] := by
      intro h
      apply hq
      apply Subtype.ext
      exact h.trans (ConstrainedPendulum.vertical_position (-1))
    have hs := (ConstrainedPendulum.strict_vertical_bounds 1 (by norm_num) _ (hn q)).1 hne
    change (P.mass * P.gravity * P.length) * (-1) <
      (P.mass * P.gravity * P.length) * position q 1
    exact mul_lt_mul_of_pos_left hs hc
  · intro q hq
    have hne : position q ≠ WithLp.toLp 2 ![0, (1 : ℝ)] := by
      intro h
      apply hq
      apply Subtype.ext
      exact h.trans (ConstrainedPendulum.vertical_position 1)
    have hs := (ConstrainedPendulum.strict_vertical_bounds 1 (by norm_num) _ (hn q)).2 hne
    change (P.mass * P.gravity * P.length) * position q 1 <
      (P.mass * P.gravity * P.length) * 1
    exact mul_lt_mul_of_pos_left hs hc

end Parameters
end AOCM.Pendulum
