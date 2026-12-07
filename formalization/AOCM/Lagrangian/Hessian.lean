/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Lagrangian.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of the velocity Hessian
-/


@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- The velocity Hessian is symmetric by equality of mixed derivatives. -/
theorem Lagrangian.velocityHessian_symmetric {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) (z : D.Point) (u v : Q.Velocity (D.configuration z)) :
    L.velocityHessian z u v = L.velocityHessian z v u := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  exact ((L.fiberFunction_contDiffAt z).isSymmSndFDerivAt (by norm_num)).eq u v

end AOCM
