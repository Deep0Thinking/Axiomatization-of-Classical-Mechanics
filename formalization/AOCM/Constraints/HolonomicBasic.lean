/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.NaturalBasic
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Holonomic embeddings and induced mechanical data

A genuine smooth embedding induces an injective tangent map and a smooth positive
mass metric. Applied virtual work retains the supplied force regularity. These
constructions precede the acceleration projection and ideal-motion theorems.

## Usage and hypotheses

`HolonomicNewtonianModel n` separates force regularity from smooth constraint
geometry. The order `n : ℕ∞` defaults to `⊤`; `n = 1` permits C¹ forces.
Evolution construction requires `Fact (1 ≤ n)`. Continuous force data alone
do not provide this constructor's local uniqueness.

`C.ofLE h` forgets surplus regularity without changing the force, metric,
embedding or domain. `C.ofLE_model_eq h` identifies the resulting
second-order models when both orders are at least one.

| Interface | Requirement |
| --- | --- |
| `inducedForce_regular` | Cⁿ applied force and smooth embedding; also valid for n = 0. |
| `inducedForce`, `newtonianModel`, `ideal_iff_intrinsic` | At least C¹ force. |
| `reaction_unique` | Force values and ambient balance along the history. |
| `multipliers_regular`, `reactionState_regular` | Cⁿ force, independent smooth constraints and invertible Gram matrix. |
| `constraint_acceleration`, `reactionState_ideal` | Differentiated constraints; no force derivative. |

These are sufficient hypotheses, not optimality claims.
`AOCM.Applications.Pendulum.QuadraticDrag` uses
`f_c(ω) = −cω|ω|`, which is C¹ but not C² for nonzero `c`.
Its circle model needs no global angle coordinate and has
`dE/dt = −c|ω|³`. A quadratic Rayleigh potential instead gives linear drag.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

/-- An actual smooth embedding, not merely an injective map. -/
structure HolonomicConstraint (Q M : ConfigurationManifold) where
  toFun : Q.Carrier → M.Carrier
  embedding : Manifold.IsSmoothEmbedding Q.model M.model ∞ toFun

namespace HolonomicConstraint
variable {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)

def differential (q : Q.Carrier) : Q.Velocity q →L[ℝ] M.Velocity (i.toFun q) :=
  mfderiv Q.model M.model i.toFun q

/-- The embedding induces a time-preserving map on position–velocity states. -/
def stateMap (z : Q.EvolutionSpace) : M.EvolutionSpace :=
  M.state z.1 (i.toFun z.2.proj) (i.differential z.2.proj z.2.snd)

/-- A virtual displacement is a tangent vector to the constraint manifold. Its ambient representative is obtained by `i.differential`. -/
abbrev VirtualDisplacement (q : Q.Carrier) := Q.Velocity q

/-- Virtual work is the applied covector pulled back to the allowed tangent space. -/
def virtualWork (q : Q.Carrier) (α : M.Covector (i.toFun q)) : Q.Covector q :=
  α.comp (i.differential q)

/-- The reaction annihilates every allowed displacement. -/
def IsIdealReaction (q : Q.Carrier) (ρ : M.Covector (i.toFun q)) : Prop := i.virtualWork q ρ = 0

def reactionSpace (q : Q.Carrier) : Submodule ℝ (M.Covector (i.toFun q)) where
  carrier := {ρ | i.IsIdealReaction q ρ}
  zero_mem' := by ext w; rfl
  add_mem' := by
    intro a b ha hb
    change a.comp (i.differential q) + b.comp (i.differential q) = 0
    change a.comp (i.differential q) = 0 at ha
    change b.comp (i.differential q) = 0 at hb
    rw [ha, hb, add_zero]
  smul_mem' := by
    intro c a ha
    change c • a.comp (i.differential q) = 0
    change a.comp (i.differential q) = 0 at ha
    rw [ha, smul_zero]

def mapHistory {I : TimeInterval} (γ : ConfigurationHistory Q I) : ConfigurationHistory M I :=
  ⟨i.toFun ∘ γ, (i.embedding.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp γ.contMDiff⟩

/-- The original smooth-embedding hypothesis makes the actual differential injective. -/
theorem differential_injective (q : Q.Carrier) : Function.Injective (i.differential q) := by
  let h := i.embedding.isImmersion.isImmersionAt q
  let φ := h.domChart
  let ψ := h.codChart
  let C : Q.ModelSpace →L[ℝ] M.ModelSpace :=
    h.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Q.ModelSpace h.complement)
  have hφ : φ.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have hψ := (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source).mdifferentiableAt (by simp)
  have hi := i.embedding.contMDiff.mdifferentiable (by simp) q
  have he : (ψ ∘ i.toFun) =ᶠ[𝓝 q] C ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds h.mem_domChart_source] with r hr
    have hn := h.writtenInCharts ((h.domChart.extend Q.model).map_source (show r ∈ (h.domChart.extend Q.model).source by
        simpa only [OpenPartialHomeomorph.extend_source] using hr))
    simpa only [C, φ, ψ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inl_apply, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv hr] using hn
  have hd := he.mfderiv_eq (I := Q.model) (I' := 𝓘(ℝ, M.ModelSpace))
  rw [mfderiv_comp q hψ hi,
    mfderiv_comp q C.mdifferentiableAt (hφ.mdifferentiableAt h.mem_domChart_source),
    mfderiv_eq_fderiv, C.fderiv] at hd
  intro u v huv
  apply hφ.mfderiv_injective h.mem_domChart_source
  have hc : C (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ q u) =
      C (mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ q v) := by
    calc
      _ = mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ (i.toFun q) (i.differential q u) :=
        (congrArg (fun A => A u) hd).symm
      _ = mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ (i.toFun q) (i.differential q v) :=
        congrArg (fun z => mfderiv M.model 𝓘(ℝ, M.ModelSpace) ψ (i.toFun q) z) huv
      _ = _ := congrArg (fun A => A v) hd
  exact congrArg Prod.fst (h.equiv.injective hc)

/-- Smooth tangent fields push forward to smooth fields along the embedding. -/
theorem differential_field_contMDiffAt {q : Q.Carrier} {X : VectorField Q}
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model M.model.tangent ∞
      (fun r => (⟨i.toFun r, i.differential r (X r)⟩ : M.KinematicState)) q :=
  ((i.embedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)) _).comp q hX

/-- The actual pullback of the ambient bilinear form. -/
def pullbackForm (h : MassMetric M) (q : Q.Carrier) : Q.Velocity q →L[ℝ] Q.Covector q :=
  ({ toFun := fun u => (h.form (i.toFun q) (i.differential q u)).comp (i.differential q)
     map_add' := by intro u v; ext w; simp
     map_smul' := by intro c u; ext w; simp } : Q.Velocity q →ₗ[ℝ] Q.Covector q).toContinuousLinearMap

theorem pullbackForm_regular (h : MassMetric M) :
    ContMDiff Q.model (Q.model.prod 𝓘(ℝ, Q.ModelSpace →L[ℝ] Q.CotangentModelSpace)) ∞
      (fun q => (⟨q, i.pullbackForm h q⟩ : Bundle.TotalSpace
        (Q.ModelSpace →L[ℝ] Q.CotangentModelSpace) (fun q => Q.Velocity q →L[ℝ] Q.Covector q))) := by
  intro q
  apply bilinear_contMDiffAt_of_pairings
  intro X Y hX hY
  have h1 := (h.regular (i.toFun q)).comp q (i.embedding.contMDiff q)
  have h2 := (h1.clm_bundle_apply (i.differential_field_contMDiffAt hX)).clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M.Carrier ℝ)
    (i.differential_field_contMDiffAt hY)
  exact (Bundle.contMDiffAt_totalSpace.mp h2).2

/-- A smooth embedding pulls a positive ambient mass metric back to a mass metric. -/
def pullbackMetric (h : MassMetric M) : MassMetric Q where
  form := i.pullbackForm h
  symmetric := fun q u v => h.symmetric (i.toFun q) (i.differential q u) (i.differential q v)
  positive := by
    intro q v hv
    apply h.positive
    intro hd
    apply hv
    exact i.differential_injective q (hd.trans (map_zero (i.differential q)).symm)
  regular := i.pullbackForm_regular h

/-- Constructing the pullback metric includes positivity from immersion. -/
theorem exists_inducedMetric (h : MassMetric M) :
    ∃ g : MassMetric Q, ∀ q u v,
      g.form q u v = h.form (i.toFun q) (i.differential q u) (i.differential q v) := by
  exact ⟨i.pullbackMetric h, fun _ _ _ => rfl⟩

def inducedMetric (h : MassMetric M) : MassMetric Q := (i.exists_inducedMetric h).choose

theorem inducedMetric_apply (h : MassMetric M) (q : Q.Carrier) (u v : Q.Velocity q) :
    (i.inducedMetric h).form q u v = h.form (i.toFun q) (i.differential q u) (i.differential q v) :=
  (i.exists_inducedMetric h).choose_spec q u v

end HolonomicConstraint

/-- Newton's second law with an ideal holonomic reaction. The applied covectors
are given; the continuous reaction history is required to exist, not supplied as data. -/
def HolonomicNewtonianPrinciple {Q M : ConfigurationManifold}
    (i : HolonomicConstraint Q M) (g : MassMetric M) {D : EvolutionDomain Q}
    (F : (z : D.Point) → M.Covector (i.toFun (D.configuration z)))
    {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∃ ρ : ForceHistory (i.mapHistory γ.history), ∀ t : I.Point,
    i.IsIdealReaction (γ.history t) (ρ.toFun t) ∧
      g.flat ((i.mapHistory γ.history) t)
        (g.leviCivita.acceleration (i.mapHistory γ.history) t) =
          (show M.Covector ((i.mapHistory γ.history) t) from F (γ.stateHistory t)) +
            ρ.toFun t

/-- A holonomic Newtonian model with Cⁿ applied force and smooth constraint geometry.
The specialization `n = 1` implements the paper’s C¹ force threshold; the default
`n = ⊤` retains the smooth specialization. Dynamics requires `1 ≤ n`,
separately from the geometric assumptions. -/
structure HolonomicNewtonianModel (n : ℕ∞ := ⊤) where
  ambient : ConfigurationManifold
  ambientMetric : MassMetric ambient
  configuration : ConfigurationManifold
  constraint : HolonomicConstraint configuration ambient
  domain : EvolutionDomain configuration
  applied : (z : domain.Point) → ambient.Covector (constraint.toFun (domain.configuration z))
  regular : ContMDiff configuration.evolutionModel ambient.cotangentModel n
    (fun z => (⟨constraint.toFun (domain.configuration z), applied z⟩ : ambient.CotangentBundle))

namespace HolonomicNewtonianModel

/-- The C¹ specialization meets the regularity threshold for dynamics. -/
instance oneRegularity : Fact (1 ≤ (1 : ℕ∞)) := ⟨le_rfl⟩

/-- The default smooth specialization meets the regularity threshold for dynamics. -/
instance smoothRegularity : Fact (1 ≤ (⊤ : ℕ∞)) := ⟨le_top⟩

variable {n : ℕ∞} (C : HolonomicNewtonianModel n)

/-- Forget surplus force regularity without changing the physical data. -/
def ofLE {m : ℕ∞} (h : m ≤ n) : HolonomicNewtonianModel m where
  ambient := C.ambient
  ambientMetric := C.ambientMetric
  configuration := C.configuration
  constraint := C.constraint
  domain := C.domain
  applied := C.applied
  regular := C.regular.of_le (WithTop.coe_le_coe.mpr h)

/-- The given force regularity never exceeds the smooth geometric regularity. -/
theorem regularity_le_smooth (_C : HolonomicNewtonianModel n) :
    (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

abbrev metric := C.constraint.inducedMetric C.ambientMetric

/-- The applied ambient force pulled back to the constraint tangent space. -/
def inducedForceValue (z : C.domain.Point) : C.configuration.Covector (C.domain.configuration z) :=
  C.constraint.virtualWork (C.domain.configuration z) (C.applied z)

theorem inducedForce_regular : ContMDiff C.configuration.evolutionModel C.configuration.cotangentModel n
    (fun z => (⟨C.domain.configuration z, C.inducedForceValue z⟩ : C.configuration.CotangentBundle)) := by
  intro z
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨C.domain.configuration_smooth.of_le C.regularity_le_smooth z, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro u
  let e := trivializationAt C.configuration.ModelSpace (TangentSpace C.configuration.model)
    (C.domain.configuration z)
  have he := trivializedField_contMDiffAt e (mem_baseSet_trivializationAt _ _ _) u
  have hi := (C.constraint.differential_field_contMDiffAt he).comp z (C.domain.configuration_smooth z)
  have hf := (Bundle.contMDiffAt_totalSpace.mp ((C.regular z).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Bundle.Trivial C.ambient.Carrier ℝ)
    (hi.of_le C.regularity_le_smooth))).2
  convert! hf using 1
  funext w
  unfold ContinuousLinearMap.inCoordinates
  change (Bundle.Trivial.trivialization C.configuration.Carrier ℝ).continuousLinearMapAt ℝ
    (C.domain.configuration w) _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

variable [Fact (1 ≤ n)]

/-- The C¹ force law induced by virtual work on the constrained tangent space. -/
def inducedForce : GeneralizedForceLaw C.domain :=
  ⟨C.inducedForceValue,
    C.inducedForce_regular.of_le (WithTop.coe_le_coe.mpr Fact.out)⟩

def newtonianModel : NewtonianModel :=
  ⟨C.configuration, C.domain, C.metric, C.metric.leviCivita, C.inducedForce⟩

abbrev model := C.newtonianModel.model

/-- Forgetting surplus regularity leaves the constructed mechanical model unchanged. -/
theorem ofLE_model_eq {m : ℕ∞} [Fact (1 ≤ m)] (h : m ≤ n) :
    (C.ofLE h).model = C.model := rfl

end HolonomicNewtonianModel
end AOCM

namespace AOCM.HolonomicNewtonianModel

/- The protected baseline includes these three compiler-generated smooth-specialization
proofs. Keep their exact propositions explicitly after generalizing the structure;
new clients should use the ordinary instance and regularity APIs above. The
auxiliary-name linter is disabled only in this compatibility namespace because
these exact old names, and not new references to compiler helpers, are intentional. -/
set_option linter.auxLemma false

/-- Compatibility for the previous real scalar-action continuity witness. -/
theorem inducedForce._proof_5 (C : HolonomicNewtonianModel) (_x : C.configuration.Carrier) :
    ContinuousSMul ℝ ℝ := inferInstance

/-- Compatibility for the previous smooth model's C¹ induced-force witness. -/
theorem inducedForce._proof_6 (C : HolonomicNewtonianModel) :
    ContMDiff C.configuration.evolutionModel C.configuration.cotangentModel 1
      (fun z => (⟨C.domain.configuration z, C.inducedForceValue z⟩ :
        C.configuration.CotangentBundle)) := C.inducedForce.regular

/-- Compatibility for the previous configuration's C¹ manifold witness. -/
theorem inducedForceValue._proof_1 (C : HolonomicNewtonianModel) :
    IsManifold C.configuration.model 1 C.configuration.Carrier := inferInstance

end AOCM.HolonomicNewtonianModel
