/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Balance
public import AOCM.Models.CartesianReference
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Cartesian particle configurations and genuine exterior-square values

The Cartesian product is represented by a flattened Euclidean coordinate space;
component/assembly maps are inverse. Bivectors use mathlib's exterior power,
with its finite-dimensional topology supplied by its standard exterior basis.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.Particles

abbrev Space (d : ℕ) := Cartesian.Space d
abbrev Configuration (N d : ℕ) := Cartesian.configuration (N * d)
abbrev ConfigurationSpace (N d : ℕ) := Cartesian.Space (N * d)

def componentLinear (N d : ℕ) (i : Fin N) : ConfigurationSpace N d →ₗ[ℝ] Space d where
  toFun := fun q => WithLp.toLp 2 (fun j => q (finProdFinEquiv (i, j)))
  map_add' := by intro x y; ext j; rfl
  map_smul' := by intro c x; ext j; rfl

def component (N d : ℕ) (i : Fin N) : ConfigurationSpace N d →L[ℝ] Space d :=
  (componentLinear N d i).toContinuousLinearMap

def assemble (N d : ℕ) (q : Fin N → Space d) : ConfigurationSpace N d :=
  WithLp.toLp 2 (fun k => q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Assembly is the constant linear identification of particle vectors with flattened coordinates. -/
def assembleCLM (N d : ℕ) : (Fin N → Space d) →L[ℝ] ConfigurationSpace N d :=
  (show (Fin N → Space d) →ₗ[ℝ] ConfigurationSpace N d from
    { toFun := assemble N d
      map_add' := by intro q r; ext k; rfl
      map_smul' := by intro c q; ext k; rfl }).toContinuousLinearMap

@[simp] theorem assembleCLM_apply (N d : ℕ) (q : Fin N → Space d) :
    assembleCLM N d q = assemble N d q := rfl

@[simp] theorem component_assemble (N d : ℕ) (q : Fin N → Space d) (i : Fin N) :
    component N d i (assemble N d q) = q i := by
  ext j
  change q (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = q i j
  rw [Equiv.symm_apply_apply]

@[simp] theorem assemble_component (N d : ℕ) (q : ConfigurationSpace N d) :
    assemble N d (fun i => component N d i q) = q := by
  ext k
  change q (finProdFinEquiv (finProdFinEquiv.symm k)) = q k
  rw [Equiv.apply_symm_apply]

/-- On a Cartesian configuration space the recorded velocity is a smooth vector-valued map. -/
theorem velocityProjection_smooth {N d : ℕ} (D : EvolutionDomain (Configuration N d)) :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, ConfigurationSpace N d) ∞
      (fun z : D.Point => (show ConfigurationSpace N d from D.velocity z)) := by
  let : ChartedSpace (ModelProd ℝ (ModelProd (ConfigurationSpace N d)
      (ConfigurationSpace N d))) D.Point :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ (ModelProd (Configuration N d).ModelSpace
      (Configuration N d).ModelSpace)) D.Point)
  change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ConfigurationSpace N d).tangent)
    𝓘(ℝ, ConfigurationSpace N d) ∞ _
  exact (contMDiff_snd_tangentBundle_modelSpace (ConfigurationSpace N d)
    𝓘(ℝ, ConfigurationSpace N d)).comp (contMDiff_snd.comp contMDiff_subtype_val)

abbrev Bivector (d : ℕ) := ⋀[ℝ]^2 (Space d)

def bivectorBasis (d : ℕ) : Module.Basis (Set.powersetCard (Fin d) 2) ℝ (Bivector d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.exteriorPower 2

instance bivectorNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Bivector d) :=
  NormedAddCommGroup.induced (Bivector d) (Set.powersetCard (Fin d) 2 → ℝ)
    (bivectorBasis d).equivFun (bivectorBasis d).equivFun.injective

instance bivectorNormedSpace (d : ℕ) : NormedSpace ℝ (Bivector d) :=
  NormedSpace.induced ℝ (Bivector d) (Set.powersetCard (Fin d) 2 → ℝ) (bivectorBasis d).equivFun

/-- The actual exterior product, not a three-dimensional cross-product substitute. -/
def wedge {d : ℕ} (v w : Space d) : Bivector d := exteriorPower.ιMulti ℝ 2 ![v, w]


/-- The exterior product is additive in its first argument. -/
theorem wedge_add_left {d : ℕ} (u v w : Space d) :
    wedge (u + v) w = wedge u w + wedge v w :=
  (exteriorPower.ιMulti ℝ 2).map_vecCons_add ![w] u v

/-- The exterior product is homogeneous in its first argument. -/
theorem wedge_smul_left {d : ℕ} (c : ℝ) (v w : Space d) :
    wedge (c • v) w = c • wedge v w :=
  (exteriorPower.ιMulti ℝ 2).map_vecCons_smul ![w] c v

/-- The exterior product is additive in its second argument. -/
theorem wedge_add_right {d : ℕ} (u v w : Space d) :
    wedge u (v + w) = wedge u v + wedge u w := by
  have hu (x : Space d) : Function.update ![u, v] 1 x = ![u, x] := by
    ext i
    fin_cases i <;> rfl
  simpa only [wedge, hu] using! (exteriorPower.ιMulti ℝ 2).map_update_add ![u, v] 1 v w

/-- The exterior product is homogeneous in its second argument. -/
theorem wedge_smul_right {d : ℕ} (c : ℝ) (v w : Space d) :
    wedge v (c • w) = c • wedge v w := by
  have hu (x : Space d) : Function.update ![v, w] 1 x = ![v, x] := by
    ext i
    fin_cases i <;> rfl
  simpa only [wedge, hu] using! (exteriorPower.ιMulti ℝ 2).map_update_smul ![v, w] 1 c w

@[simp] theorem wedge_self {d : ℕ} (v : Space d) : wedge v v = 0 :=
  (exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq ![v, v]
    (i := 0) (j := 1) rfl (by decide)

theorem wedge_swap {d : ℕ} (v w : Space d) : wedge v w = -wedge w v := by
  have h := wedge_self (v + w)
  rw [wedge_add_left, wedge_add_right, wedge_add_right, wedge_self, wedge_self,
    zero_add, add_zero] at h
  exact eq_neg_iff_add_eq_zero.mpr h

/-- The exterior product as a bilinear map. -/
def wedgeLinear (d : ℕ) : Space d →ₗ[ℝ] Space d →ₗ[ℝ] Bivector d :=
  LinearMap.mk₂ ℝ wedge wedge_add_left wedge_smul_left wedge_add_right
    (fun c v w => wedge_smul_right c v w)

/-- Finite-dimensional continuity of the actual exterior product. -/
def wedgeCLM (d : ℕ) : Space d →L[ℝ] Space d →L[ℝ] Bivector d :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (wedgeLinear d)).toContinuousLinearMap

@[simp] theorem wedgeCLM_apply {d : ℕ} (v w : Space d) : wedgeCLM d v w = wedge v w := rfl

theorem wedge_sub_left {d : ℕ} (u v w : Space d) :
    wedge (u - v) w = wedge u w - wedge v w := by
  exact congrArg (fun L : Space d →L[ℝ] Bivector d => L w) ((wedgeCLM d).map_sub u v)

theorem wedge_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (v : Space d) (w : ι → Space d) :
    wedge v (∑ i ∈ s, w i) = ∑ i ∈ s, wedge v (w i) :=
  map_sum (wedgeCLM d v) _ _

theorem wedge_neg_right {d : ℕ} (v w : Space d) :
    wedge v (-w) = -wedge v w := (wedgeCLM d v).map_neg w

@[simp] theorem wedge_zero_right {d : ℕ} (v : Space d) : wedge v 0 = 0 := (wedgeCLM d v).map_zero


/-- Contract a bivector with a fixed vector using the Euclidean inner product. -/
def wedgeContraction {d : ℕ} (r : Space d) : Bivector d →ₗ[ℝ] Space d :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => inner ℝ r (v 0) • v 1 - inner ℝ r (v 1) • v 0
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [Function.update, inner_add_right, add_smul, smul_add] <;> module
      map_update_smul' := by
        intro _ v i c x
        fin_cases i <;> simp [Function.update, real_inner_smul_right, smul_smul, smul_sub] <;> module
      map_eq_zero_of_eq' := by
        intro v i j h hij
        fin_cases i <;> fin_cases j <;> simp_all }

@[simp] theorem wedgeContraction_apply {d : ℕ} (r v w : Space d) :
    wedgeContraction r (wedge v w) = inner ℝ r v • w - inner ℝ r w • v := by
  simp [wedgeContraction, wedge]

/-- A zero exterior product with a nonzero vector determines its scalar coefficient. -/
theorem eq_smul_of_wedge_eq_zero {d : ℕ} {v w : Space d} (hv : v ≠ 0)
    (h : wedge v w = 0) : w = (inner ℝ v w / inner ℝ v v) • v := by
  have he := congrArg (wedgeContraction v) h
  rw [wedgeContraction_apply, map_zero, sub_eq_zero] at he
  have hvv : inner ℝ v v ≠ 0 := (inner_self_ne_zero (𝕜 := ℝ)).mpr hv
  calc
    w = (inner ℝ v v)⁻¹ • (inner ℝ v v • w) := by
      rw [smul_smul, inv_mul_cancel₀ hvv, one_smul]
    _ = (inner ℝ v v)⁻¹ • (inner ℝ v w • v) := by rw [he]
    _ = _ := by rw [smul_smul, div_eq_mul_inv, mul_comm]


/-- Every pair of vectors on a line has zero exterior product. -/
@[simp] theorem wedge_one (v w : Space 1) : wedge v w = 0 := by
  have he (u : Space 1) : u = u 0 • WithLp.toLp 2 ![(1 : ℝ)] := by
    ext i
    fin_cases i
    simp
  rw [he v, he w, wedge_smul_left, wedge_smul_right, wedge_self, smul_zero, smul_zero]


def forceCovector {N d : ℕ} (f : Fin N → Space d) :
    ConfigurationSpace N d →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (f i)).comp (component N d i)

@[simp] theorem forceCovector_apply {N d : ℕ} (f : Fin N → Space d)
    (w : ConfigurationSpace N d) : forceCovector f w = ∑ i, inner ℝ (f i) (component N d i w) := by
  simp [forceCovector]

/-- A particle force family is determined by its assembled generalized-force covector. -/
theorem forceCovector_injective (N d : ℕ) :
    Function.Injective (forceCovector (N := N) (d := d)) := by
  classical
  intro f g h
  funext i
  apply ext_inner_right ℝ
  intro w
  have he := congrArg (fun L : ConfigurationSpace N d →L[ℝ] ℝ =>
    L (assemble N d (fun j => if j = i then w else 0))) h
  simpa [forceCovector_apply, component_assemble, apply_ite] using he

/-- The constant mass-weighted bilinear form in Cartesian representatives. -/
def massForm (N d : ℕ) (m : Fin N → ℝ) :
    ConfigurationSpace N d →L[ℝ] ConfigurationSpace N d →L[ℝ] ℝ :=
  ∑ i, m i • (innerSL ℝ).bilinearComp (component N d i) (component N d i)

@[simp] theorem massForm_apply (N d : ℕ) (m : Fin N → ℝ)
    (v w : ConfigurationSpace N d) :
    massForm N d m v w = ∑ i, m i * inner ℝ (component N d i v) (component N d i w) := by
  simp [massForm]

/-- The mass form is symmetric, independently of the signs of its weights. -/
theorem massForm_symmetric (N d : ℕ) (m : Fin N → ℝ) (v w : ConfigurationSpace N d) :
    massForm N d m v w = massForm N d m w v := by
  simp only [massForm_apply, real_inner_comm]

/-- Positive particle masses give a positive-definite form, including empty products. -/
theorem massForm_positive (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (v : ConfigurationSpace N d) (hv : v ≠ 0) : 0 < massForm N d m v v := by
  classical
  have he : ∃ i, component N d i v ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    rw [← assemble_component N d v]
    simp only [h]
    ext k
    rfl
  rw [massForm_apply]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hm i)) (real_inner_self_nonneg))
  obtain ⟨i, hi⟩ := he
  exact ⟨i, Finset.mem_univ i, mul_pos (hm i) (real_inner_self_pos.mpr hi)⟩

/-- The mass-weighted product metric is smooth and compatible with the flat connection. -/
theorem exists_massMetric (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ g : MassMetric (Configuration N d),
      (∀ (q : ConfigurationSpace N d) (v w : (Configuration N d).Velocity q),
        g.form q v w = ∑ i, m i * inner ℝ (component N d i v) (component N d i w)) ∧
      (Cartesian.flatConnection (N * d)).IsMetricCompatible g := by
  let B := massForm N d m
  let g : MassMetric (Configuration N d) :=
    { form := fun _ => B
      symmetric := fun _ v w => massForm_symmetric N d m v w
      positive := fun _ v hv => massForm_positive N d m hm v hv
      regular := by
        intro q
        rw [Bundle.contMDiffAt_section]
        convert! contMDiffAt_const (c := B) using 1
        ext v w
        simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
        rfl }
  refine ⟨g, fun _ _ _ => massForm_apply N d m _ _, ?_⟩
  intro Y Z q hY hZ v
  have hd {X : VectorField (Configuration N d)}
      (hX : MDifferentiableAt (Configuration N d).model (Configuration N d).model.tangent
        (fun r => (⟨r, X r⟩ : (Configuration N d).KinematicState)) q) :
      DifferentiableAt ℝ (fun r : ConfigurationSpace N d => (show ConfigurationSpace N d from X r))
        (show ConfigurationSpace N d from q) :=
    ((contMDiff_snd_tangentBundle_modelSpace (ConfigurationSpace N d)
      𝓘(ℝ, ConfigurationSpace N d) (n := 1)).mdifferentiable (by norm_num) _
      |>.comp q hX).differentiableAt
  change (mfderiv 𝓘(ℝ, ConfigurationSpace N d) 𝓘(ℝ, ℝ)
    (fun r : ConfigurationSpace N d => B (Y r) (Z r))
    (show ConfigurationSpace N d from q) v) = _
  rw [mfderiv_eq_fderiv, B.fderiv_of_bilinear (hd hY) (hd hZ)]
  change B (Y q) (fderiv ℝ (fun r : ConfigurationSpace N d => Z r) q v) +
    B (fderiv ℝ (fun r : ConfigurationSpace N d => Y r) q v) (Z q) = _
  rw [Cartesian.flatConnection_cov, Cartesian.flatConnection_cov]
  exact add_comm _ _

def massMetric (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) : MassMetric (Configuration N d) :=
  Classical.choose (exists_massMetric N d m hm)

theorem massMetric_apply (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (q : ConfigurationSpace N d) (v w : (Configuration N d).Velocity q) :
    (massMetric N d m hm).form q v w =
      ∑ i, m i * inner ℝ (component N d i v) (component N d i w) :=
  (Classical.choose_spec (exists_massMetric N d m hm)).1 q v w

theorem massMetric_compatible (N d : ℕ) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) :
    (Cartesian.flatConnection (N * d)).IsMetricCompatible (massMetric N d m hm) :=
  (Classical.choose_spec (exists_massMetric N d m hm)).2

/-- The finite Cartesian force covector is C¹ in the actual cotangent bundle. -/
theorem forceCovector_regular {N d : ℕ} (D : EvolutionDomain (Configuration N d))
    (f : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d) D.Point (Space d) 1) :
    ContMDiff (Configuration N d).evolutionModel (Configuration N d).cotangentModel 1
      (fun z => (⟨D.configuration z, forceCovector (fun i => f i z)⟩ :
        (Configuration N d).CotangentBundle)) := by
  have hf : ContMDiff (Configuration N d).evolutionModel
      𝓘(ℝ, ConfigurationSpace N d →L[ℝ] ℝ) 1 (fun z => forceCovector (fun i => f i z)) := by
    apply ContMDiff.sum
    intro i _
    exact ((innerSL ℝ).contMDiff.comp (f i).contMDiff).clm_comp contMDiff_const
  intro z
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(D.configuration_smooth.of_le (by simp)) z, ?_⟩
  convert! hf z using 1
  ext w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rfl

def forceLaw {N d : ℕ} (D : EvolutionDomain (Configuration N d))
    (f : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d) D.Point (Space d) 1) :
    GeneralizedForceLaw D := ⟨fun z => forceCovector (fun i => f i z), forceCovector_regular D f⟩

/-- Newtonian particle model: finite positive constant masses and C¹ net particle forces on an open domain. -/
structure Model (N d : ℕ) where
  positive_particles : 0 < N
  positive_dimension : 0 < d
  domain : EvolutionDomain (Configuration N d)
  mass : Fin N → ℝ
  mass_positive : ∀ i, 0 < mass i
  force : Fin N → ContMDiffMap (Configuration N d).evolutionModel 𝓘(ℝ, Space d)
    domain.Point (Space d) 1

namespace Model

variable {N d : ℕ} (P : Model N d)

def newtonianModel : NewtonianModel where
  configuration := Configuration N d
  domain := P.domain
  massMetric := massMetric N d P.mass P.mass_positive
  connection := Cartesian.flatConnection (N * d)
  force := forceLaw P.domain P.force

abbrev model : MechanicalModel := P.newtonianModel.model

def position (i : Fin N) (z : P.domain.Point) : Space d := component N d i (P.domain.configuration z)
def velocity (i : Fin N) (z : P.domain.Point) : Space d := component N d i (P.domain.velocity z)

theorem position_smooth (i : Fin N) :
    ContMDiff (Configuration N d).evolutionModel 𝓘(ℝ, Space d) ∞ (P.position i) :=
  (component N d i).contMDiff.comp P.domain.configuration_smooth

/-- Newton’s second law: the original motion predicate, with actual second derivatives. -/
theorem newton_second_law {I : TimeInterval} (γ : AdmissibleHistory P.domain I) :
    γ.IsMotion P.model.law ↔ ∀ (t : I.Point) (i : Fin N),
      P.mass i • component N d i (IntervalCoordinates.acceleration γ.history t) =
        P.force i (γ.stateHistory t) := by
  rw [P.newtonianModel.isMotion_iff_Newton γ]
  apply forall_congr'
  intro t
  have he : P.newtonianModel.massMetric.flat (γ.history t)
      (P.newtonianModel.connection.acceleration γ.history t) =
      forceCovector (fun i => P.mass i • component N d i
        (IntervalCoordinates.acceleration γ.history t)) := by
    ext w
    change (massMetric N d P.mass P.mass_positive).form (γ.history t)
      ((Cartesian.flatConnection (N * d)).acceleration γ.history t) w = _
    rw [Cartesian.flatConnection_acceleration, massMetric_apply]
    erw [forceCovector_apply]
    simp only [real_inner_smul_left]
  erw [he]
  change forceCovector _ = forceCovector (fun i => P.force i (γ.stateHistory t)) ↔ _
  exact (forceCovector_injective N d).eq_iff.trans funext_iff

end Model

end AOCM.Particles
