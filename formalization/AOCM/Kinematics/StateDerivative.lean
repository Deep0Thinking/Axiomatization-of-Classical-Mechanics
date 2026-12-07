/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Kinematics.History
public import AOCM.Kinematics.TimeInterval

/-!
# Tangent vectors of state histories

Differentiating a lifted history gives its time and configuration components.
These identities precede any choice of force, metric or connection.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace AdmissibleHistory

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}

def stateTangent (γ : AdmissibleHistory D I) (t : I.Point) :
    TangentSpace Q.evolutionModel (γ.stateHistory t) :=
  mfderiv 𝓘(ℝ, ℝ) Q.evolutionModel γ.stateHistory t (1 : ℝ)

theorem stateTangent_time (γ : AdmissibleHistory D I) (t : I.Point) :
    mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time (γ.stateHistory t) (γ.stateTangent t) = (1 : ℝ) := by
  have h := mfderiv_comp_apply t (D.time_smooth.mdifferentiable (by simp) (γ.stateHistory t))
    (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : I.Point → ℝ) t (1 : ℝ) = _ at h
  rw [(I.hasMFDerivAt_val t).mfderiv] at h
  exact h.symm

theorem stateTangent_configuration (γ : AdmissibleHistory D I) (t : I.Point) :
    mfderiv Q.evolutionModel Q.model D.configuration (γ.stateHistory t) (γ.stateTangent t) =
      D.velocity (γ.stateHistory t) :=
  (mfderiv_comp_apply t (D.configuration_smooth.mdifferentiable (by simp) (γ.stateHistory t))
    (γ.stateHistory_contMDiff.mdifferentiable (by norm_num) t) (1 : ℝ)).symm

end AdmissibleHistory

end AOCM
