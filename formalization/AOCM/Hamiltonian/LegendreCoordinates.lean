/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.LocalDiffeomorph
public import AOCM.Hamiltonian.Basic
public import AOCM.Lagrangian.Coordinates

/-!
# The coordinate derivative of the Legendre map

The derivative is triangular. Its vertical block is the actual velocity
Hessian transported through the chart and its dual coordinate basis.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

namespace ConfigurationChart
variable {Q : ConfigurationManifold} (φ : ConfigurationChart Q)

/-- The induced cotangent chart with physical time retained. -/
def extendedCotangentChart : OpenPartialHomeomorph Q.ExtendedPhaseSpace (ℝ × Q.PhaseModelSpace) :=
  (OpenPartialHomeomorph.refl ℝ).prod φ.cotangentChart

/-- Extended cotangent coordinates are smooth on their source. -/
theorem extendedCotangentChart_smooth :
    ContMDiffOn Q.extendedPhaseModel 𝓘(ℝ, ℝ × Q.PhaseModelSpace) ∞
      φ.extendedCotangentChart φ.extendedCotangentChart.source := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_id.contMDiffOn.prodMap φ.cotangentChart_spec.2.2.2.1

/-- The inverse extended cotangent coordinates are smooth on their target. -/
theorem extendedCotangentChart_symm_smooth :
    ContMDiffOn 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.extendedPhaseModel ∞
      φ.extendedCotangentChart.symm φ.extendedCotangentChart.target := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact contMDiff_id.contMDiffOn.prodMap φ.cotangentChart_spec.2.2.2.2
end ConfigurationChart


namespace Lagrangian
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} (L : Lagrangian D)

/-- The coordinate Legendre map retains time and configuration and replaces velocity by momentum. -/
def legendreCoordinates (φ : ConfigurationChart Q) (y : Coordinates.State Q.ModelSpace) :
    ℝ × Q.PhaseModelSpace := (y.1, (y.2.1, L.coordinateMomentum φ y))

/-- The coordinate Legendre map is smooth on the admitted chart target. -/
theorem legendreCoordinates_contDiffAt (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target) :
    ContDiffAt ℝ ∞ (L.legendreCoordinates φ) y :=
  contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (L.coordinateMomentum_contDiffAt φ hy))

/-- The derivative of the coordinate Legendre map has two identity components. -/
theorem legendreCoordinates_fderiv (φ : ConfigurationChart Q)
    {y : Coordinates.State Q.ModelSpace} (hy : y ∈ (φ.stateChart D).target)
    (u : Coordinates.State Q.ModelSpace) :
    fderiv ℝ (L.legendreCoordinates φ) y u =
      (u.1, (u.2.1, fderiv ℝ (L.coordinateMomentum φ) y u)) := by
  have hp := ((L.coordinateMomentum_contDiffAt φ hy).differentiableAt (by simp)).hasFDerivAt
  have hc := ((hasFDerivAt_fst (p := y)).prodMk ((hasFDerivAt_fst (p := y.2)).comp y (hasFDerivAt_snd (p := y)) |>.prodMk hp)).fderiv
  exact congrArg (fun A => A u) hc

/-- The triangular derivative of the Legendre map is invertible exactly when the velocity Hessian is. -/
theorem legendreCoordinates_bijective_iff (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    Function.Bijective (fderiv ℝ (L.legendreCoordinates φ) (φ.stateChart D z)) ↔
      Function.Bijective (L.velocityHessian z) := by
  have hy := (φ.stateChart D).map_source ((φ.mem_stateChart_source D z).mpr hz)
  rw [← L.coordinateVelocityHessian_bijective_iff φ z hz]
  exact triangular_bijective_iff _ _
    (fun u => congrArg Prod.fst (L.legendreCoordinates_fderiv φ hy u))
    (fun u => congrArg (fun w => w.2.1) (L.legendreCoordinates_fderiv φ hy u))
    (fun u => congrArg (fun w => w.2.2) (L.legendreCoordinates_fderiv φ hy (0, (0, u))))


end Lagrangian
end AOCM
