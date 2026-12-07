/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Coordinates.Construction
public import AOCM.Kinematics.FullDomain
public import AOCM.Models.Euclidean

/-!
# Cartesian mechanical models

Euclidean configuration spaces are a special case of the manifold foundation.
Every C¹ coordinate acceleration on the full state space supplies a bundled
mechanical model, with the expected configuration equation.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM.Cartesian

variable (n : ℕ)

abbrev Space := EuclideanSpace ℝ (Fin n)
abbrev configuration := Examples.cartesian n
abbrev domain := Examples.fullDomain (configuration n)

/-- The identity configuration chart on Euclidean space. -/
def chart : ConfigurationChart (configuration n) where
  chart := OpenPartialHomeomorph.refl (Space n)
  smooth := contMDiff_id.contMDiffOn
  smooth_symm := contMDiff_id.contMDiffOn

theorem chart_covers (z : (domain n).Point) :
    (domain n).configuration z ∈ (chart n).chart.source := Set.mem_univ _

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem stateChart_apply (z : (domain n).Point) :
    (chart n).stateChart (domain n) z =
      ((domain n).time z, ((domain n).configuration z, (domain n).velocity z)) := by
  rw [ConfigurationChart.stateChart_apply]
  change (z.val.1, (z.val.2.proj,
    mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (id : Space n → Space n)
      z.val.2.proj z.val.2.snd)) = _
  rw [mfderiv_id]
  rfl

/-- A prescribed C¹ Cartesian acceleration determines an intrinsic law. -/
def law (a : Coordinates.State (Space n) → Space n) (ha : ContDiff ℝ 1 a) :
    SecondOrderField (domain n) := (chart n).lawFromAcceleration (chart_covers n) a ha

/-- Compatibility packaging of full-domain Cartesian evolution and its second-order property. -/
def model (a : Coordinates.State (Space n) → Space n) (ha : ContDiff ℝ 1 a) : MechanicalModel :=
  MechanicalModel.mk (configuration n) (domain n) (law n a ha)

/-- Every C² Euclidean history is admissible in the full state domain. -/
def admissible {I : TimeInterval} (ξ : IntervalCoordinates.History I (Space n)) :
    AdmissibleHistory (domain n) I := ⟨ξ, fun _ => Set.mem_univ _⟩

/-- The intrinsic motion equation reduces to the prescribed Cartesian ODE. -/
theorem isMotion_iff {I : TimeInterval} (ξ : IntervalCoordinates.History I (Space n))
    (a : Coordinates.State (Space n) → Space n) (ha : ContDiff ℝ 1 a) :
    (admissible n ξ).IsMotion (law n a ha) ↔
      ∀ t, IntervalCoordinates.acceleration ξ t = a (IntervalCoordinates.stateHistory ξ t) := by
  have hξ : ∀ t, (admissible n ξ).history t ∈ (chart n).chart.source := fun _ => Set.mem_univ _
  rw [(chart n).isMotion_iff_coordinate_equation (law n a ha) (admissible n ξ) hξ]
  apply forall_congr'
  intro t
  have he : (chart n).coordinateHistory (admissible n ξ) hξ = ξ := by
    ext s : 1
    rfl
  rw [he]
  have hc := (chart n).lawFromAcceleration_coordinates (chart_covers n) a ha
    ((admissible n ξ).stateHistory t)
  rw [stateChart_apply] at hc
  exact iff_of_eq (congrArg (fun v => IntervalCoordinates.acceleration ξ t = v) hc)

/-- A C² history solving the prescribed equation is an actual model motion. -/
def motion {I : TimeInterval} (ξ : IntervalCoordinates.History I (Space n))
    (a : Coordinates.State (Space n) → Space n) (ha : ContDiff ℝ 1 a)
    (hξ : ∀ t, IntervalCoordinates.acceleration ξ t = a (IntervalCoordinates.stateHistory ξ t)) :
    Motion (model n a ha) I := ⟨admissible n ξ, (isMotion_iff n ξ a ha).mpr hξ⟩

end AOCM.Cartesian
