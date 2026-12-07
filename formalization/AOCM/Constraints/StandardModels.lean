/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.Multipliers
public import AOCM.Kinematics.FullDomain

/-!
# Full-domain ideal and potential holonomic models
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
