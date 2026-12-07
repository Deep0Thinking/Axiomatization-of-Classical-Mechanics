/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Basic
public import AOCM.Geometry.MetricDuality
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth index raising

The inverse of the mass metric is already constructed fiberwise. Local Hom
coordinates identify it with inversion of an invertible linear map, proving
smoothness rather than adding it to the metric data.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM.MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- A C¹ prescribed force gives a C¹ tangent acceleration family after index raising. -/
theorem sharp_force_contMDiff {D : EvolutionDomain Q} (F : GeneralizedForceLaw D) :
    ContMDiff Q.evolutionModel Q.model.tangent 1
      (fun z => (⟨D.configuration z, g.sharp (D.configuration z) (F.toFun z)⟩ : Q.KinematicState)) :=
  ((g.sharp_smooth.of_le (by simp)).comp (D.configuration_smooth.of_le (by simp))).clm_bundle_apply F.regular

end AOCM.MassMetric
