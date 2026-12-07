/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.IntervalHistory
public import AOCM.Kinematics.History

/-!
# Configuration histories in coordinates

Transport a manifold history through a smooth chart and identify its coordinate
velocity and state lift. `StateChart`, `Dynamics` and `Motion` in `AOCM.Coordinates`
use these results to complete the coordinate-field and coordinate-motion
correspondences (`prop:coordinate-law`, `prop:coordinate-motion`).
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.ConfigurationHistory

variable {Q : ConfigurationManifold} {I : TimeInterval}

/-- The paper's ξ=φ∘γ, with C² regularity inherited on the original time interval. -/
def inCoordinates (γ : ConfigurationHistory Q I)
    (φ : OpenPartialHomeomorph Q.Carrier Q.ModelSpace)
    (hφ : ContMDiffOn Q.model 𝓘(ℝ, Q.ModelSpace) 2 φ φ.source)
    (hγ : ∀ t : I.Point, γ t ∈ φ.source) : IntervalCoordinates.History I Q.ModelSpace :=
  ⟨fun t => φ (γ t), fun t =>
    ((hφ (γ t) (hγ t)).contMDiffAt (φ.open_source.mem_nhds (hγ t))).comp t (γ.contMDiff t)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate velocity is the derivative of the chart applied to the actual tangent velocity. -/
theorem inCoordinates_velocity (γ : ConfigurationHistory Q I)
    (φ : OpenPartialHomeomorph Q.Carrier Q.ModelSpace)
    (hφ : ContMDiffOn Q.model 𝓘(ℝ, Q.ModelSpace) 2 φ φ.source)
    (hγ : ∀ t : I.Point, γ t ∈ φ.source) (t : I.Point) :
    IntervalCoordinates.velocity (γ.inCoordinates φ hφ hγ) t =
      mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ (γ t) (γ.velocity t) := by
  have hdφ := ((hφ (γ t) (hγ t)).contMDiffAt
    (φ.open_source.mem_nhds (hγ t))).mdifferentiableAt (by norm_num)
  have hdγ := (γ.contMDiff t).mdifferentiableAt (by norm_num)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Q.ModelSpace) (φ ∘ γ) t (1 : ℝ) = _
  rw [mfderiv_comp t hdφ hdγ]
  rfl

/-- The induced state-coordinate formula, evaluated on the lifted history. -/
theorem inCoordinates_state (γ : ConfigurationHistory Q I)
    (φ : OpenPartialHomeomorph Q.Carrier Q.ModelSpace)
    (hφ : ContMDiffOn Q.model 𝓘(ℝ, Q.ModelSpace) 2 φ φ.source)
    (hγ : ∀ t : I.Point, γ t ∈ φ.source) (t : I.Point) :
    IntervalCoordinates.stateHistory (γ.inCoordinates φ hφ hγ) t =
      (t.val, (φ (γ t), mfderiv Q.model 𝓘(ℝ, Q.ModelSpace) φ (γ t) (γ.velocity t))) := by
  unfold IntervalCoordinates.stateHistory
  rw [γ.inCoordinates_velocity]
  rfl

end AOCM.ConfigurationHistory
