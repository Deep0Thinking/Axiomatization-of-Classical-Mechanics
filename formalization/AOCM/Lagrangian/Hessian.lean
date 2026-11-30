import AOCM.Lagrangian.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of the velocity Hessian
-/


noncomputable section

open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- The velocity Hessian is symmetric by equality of mixed derivatives. -/
theorem Lagrangian.velocityHessian_symmetric {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (L : Lagrangian D) (z : D.Point) (u v : Q.Velocity (D.configuration z)) :
    L.velocityHessian z u v = L.velocityHessian z v u := by
  letI : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  letI : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  exact ((L.fiberFunction_contDiffAt z).isSymmSndFDerivAt (by
    norm_num
    exact WithTop.coe_le_coe.mpr le_top)).eq u v

end AOCM
