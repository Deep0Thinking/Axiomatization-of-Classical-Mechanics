/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Forced

/-!
# Virtual work along admitted variations

The Lagrange–d'Alembert principle balances the first variation of the original
action with external virtual work. The work uses the variation vector, not the
velocity and not an additional potential. Extensions outside the admitted
domain are solely total representatives for differentiation and integration.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology Interval
-- Actual tangent and cotangent fibers are definitionally aligned during elaboration.
set_option backward.isDefEq.respectTransparency false

namespace AOCM.GeneralizedForceLaw
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (F : GeneralizedForceLaw D)

/-- A total representative agreeing with the force on its admitted domain. -/
def extend (z : Q.EvolutionSpace) : Q.Covector z.2.proj := by
  classical
  exact if h : z ∈ D.openSet then F.toFun ⟨z, h⟩ else 0

@[simp] theorem extend_at (z : D.Point) : F.extend z.val = F.toFun z := by
  simp only [extend, dite_eq_left z.property]

/-- The extended cotangent section is C¹ at every admitted state. -/
theorem extend_contMDiffAt (z : D.Point) :
    ContMDiffAt Q.evolutionModel Q.cotangentModel 1
      (fun y => (⟨y.2.proj, F.extend y⟩ : Q.CotangentBundle)) z.val := by
  apply contMDiffAt_subtype_iff.mp
  convert! F.regular z using 1
  funext y
  simp only [F.extend_at]
  rfl

end AOCM.GeneralizedForceLaw

namespace AOCM.Lagrangian.Variation
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  {I : TimeInterval} {γ : AdmissibleHistory D I} {a b : ℝ}
  (V : Variation γ a b) (F : GeneralizedForceLaw D)

/-- The supplied force evaluated on the actual parameter-variation vector. -/
def externalWork (p : ℝ × ℝ) : ℝ :=
  F.extend (V.stateMap p) (V.parameterVector p)

/-- External virtual work is C¹ throughout the admitted variation strip. -/
theorem externalWork_contDiffAt {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (-V.epsilon) V.epsilon ×ˢ Set.Icc a b) :
    ContDiffAt ℝ 1 (V.externalWork F) p := by
  have hstate := (V.stateMap_contMDiffOn p (V.strip_subset hp)).contMDiffAt
    (V.open_neighborhood.mem_nhds (V.strip_subset hp))
  have hF := (F.extend_contMDiffAt ⟨V.stateMap p, V.stateMap_admitted hp⟩).comp p hstate
  have hV := (directionalLift_contMDiffOn V.regular V.open_neighborhood (1, 0)
    p (V.strip_subset hp)).contMDiffAt
      (V.open_neighborhood.mem_nhds (V.strip_subset hp))
  have hF' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) Q.cotangentModel 1
      (fun y => (⟨V.toFun y, F.extend (V.stateMap y)⟩ : Q.CotangentBundle)) p := by
    convert! hF using 1
  have h : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (Q.model.prod 𝓘(ℝ, ℝ)) 1
      (fun y => (⟨V.toFun y, V.externalWork F y⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial Q.Carrier ℝ))) p := hF'.clm_bundle_apply hV
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (V.externalWork F) p := by
    convert! (Bundle.contMDiffAt_totalSpace.mp h).2 using 1
  exact hs.contDiffAt

/-- In a chart, virtual work is the force covector on the coordinate variation. -/
theorem externalWork_inChart (φ : ConfigurationChart Q) {p : ℝ × ℝ}
    (hp : p ∈ V.neighborhood) (hD : V.stateMap p ∈ D.openSet)
    (hφ : V.toFun p ∈ φ.chart.source) :
    V.externalWork F p = F.inChart φ ⟨V.stateMap p, hD⟩
      (V.coordinateParameterMap φ p) := by
  have hd : φ.chart.MDifferentiable Q.model 𝓘(ℝ, Q.ModelSpace) :=
    ⟨φ.smooth.mdifferentiableOn (by simp), φ.smooth_symm.mdifferentiableOn (by simp)⟩
  have hi := congrArg (fun A => A (V.parameterVector p)) (hd.symm_comp_deriv hφ)
  have hv := V.coordinateMap_fderiv φ hp hφ (1, 0)
  unfold externalWork
  rw [F.extend_at ⟨V.stateMap p, hD⟩]
  change F.toFun ⟨V.stateMap p, hD⟩ (V.parameterVector p) =
    F.toFun ⟨V.stateMap p, hD⟩
      (mfderiv 𝓘(ℝ, Q.ModelSpace) Q.model φ.chart.symm (φ.chart (V.toFun p))
        (fderiv ℝ (V.coordinateMap φ) p (1, 0)))
  rw [hv]
  exact congrArg (F.toFun ⟨V.stateMap p, hD⟩) hi.symm

end AOCM.Lagrangian.Variation

namespace AOCM.Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}
  (L : Lagrangian D) (F : GeneralizedForceLaw D)

/-- The Lagrange–d'Alembert principle balances actual action variation and
external virtual work for every admitted fixed-endpoint C² variation. -/
def SatisfiesLagrangeDAlembert {I : TimeInterval} (γ : AdmissibleHistory D I) : Prop :=
  ∀ (a b : ℝ), a < b → Set.Icc a b ⊆ I.openSet → ∀ V : Variation γ a b,
    deriv (fun e => L.action a b (fun t => V.toFun (e, t))) 0 +
      (∫ t in a..b, V.externalWork F (0, t)) = 0

/-- With zero applied force this is the original stationary-action principle. -/
@[simp] theorem lagrangeDAlembert_zero {I : TimeInterval} (γ : AdmissibleHistory D I) :
    L.SatisfiesLagrangeDAlembert (GeneralizedForceLaw.zero D) γ ↔ L.IsStationary γ := by
  have hzero (z : Q.EvolutionSpace) : (GeneralizedForceLaw.zero D).extend z = 0 := by
    unfold GeneralizedForceLaw.extend
    split <;> rfl
  simp only [SatisfiesLagrangeDAlembert, IsStationary, Variation.externalWork,
    hzero, zero_apply, intervalIntegral.integral_zero, add_zero]

end AOCM.Lagrangian
