/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Applications.CartChain.Domain
public import AOCM.Models.InteractionPotential

/-!
# The cart–pendulum potential on its collision-free domain

The potential contains uniform gravity, two ground springs, a finite-rest-length
coupling spring, and all ten Newtonian particle pairs. No smooth extension
through collision is assumed. All derivatives are actual Fréchet derivatives.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
-- The ambient manifold is the packaged fifteen-dimensional Cartesian space.
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.CartChainBenchmark

local instance : ChartedSpace E Ambient.Carrier :=
  inferInstanceAs (ChartedSpace Ambient.ModelSpace Ambient.Carrier)

local instance : ChartedSpace Ambient.ModelSpace E :=
  inferInstanceAs (ChartedSpace E E)

/-- Each unordered pair occurs once, in increasing index order. -/
def pairs : Finset (Fin 5 × Fin 5) := Particles.pairs 5

/-- Inclusion of the two cart labels in the five-particle family. -/
def cart (i : Fin 2) : Fin 5 := i.castLE (by decide)

/-- The derivative of the length of a nonzero linear displacement. -/
theorem norm_hasFDerivAt (A : E →L[ℝ] V) {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (fun y => ‖A y‖)
      (‖A x‖⁻¹ • (innerSL ℝ (A x)).comp A) x :=
  Interaction.norm_hasFDerivAt A hx

/-- The inverse-distance differential has the Newtonian inverse-square force coefficient. -/
theorem inverseDistance_hasFDerivAt (A : E →L[ℝ] V) (κ : ℝ)
    {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (fun y => -κ / ‖A y‖)
      ((κ / ‖A x‖ ^ 3) • (innerSL ℝ (A x)).comp A) x :=
  Interaction.inverseDistance_hasFDerivAt A κ hx

/-- The spring differential for a scalar linear displacement. -/
theorem quadratic_hasFDerivAt (A : E →L[ℝ] ℝ) (k a : ℝ) (x : E) :
    HasFDerivAt (fun y => k / 2 * (A y - a) ^ 2) ((k * (A x - a)) • A) x :=
  Interaction.quadratic_hasFDerivAt A k a x

/-- The differential of a finite-rest-length central spring. -/
theorem centralSpring_hasFDerivAt (A : E →L[ℝ] V) (k l : ℝ)
    {x : E} (hx : A x ≠ 0) :
    HasFDerivAt (fun y => k / 2 * (‖A y‖ - l) ^ 2)
      ((k * (1 - l / ‖A x‖)) • (innerSL ℝ (A x)).comp A) x :=
  Interaction.centralSpring_hasFDerivAt A k l hx

namespace Parameters
variable (P : Parameters)

/-- Coupling strength for one Newtonian pair, using the stipulated equal masses. -/
def pairCoupling (ij : Fin 5 × Fin 5) : ℝ :=
  P.gravitationalConstant * P.mass ij.1 * P.mass ij.2

/-- Uniform gravity, ground springs, coupling spring, and ten pair potentials. -/
def potentialValue (x : E) : ℝ :=
  P.uniformGravity * (∑ i, P.mass i * coord i 2 x) +
    (∑ i : Fin 2, P.groundStiffness i / 2 * (coord (cart i) 0 x - P.groundCenter i) ^ 2) +
    P.springStiffness / 2 * (‖separation 4 1 x‖ - P.springLength) ^ 2 +
    ∑ ij ∈ pairs, -P.pairCoupling ij / ‖separation ij.1 ij.2 x‖

theorem potentialValue_contDiffAt {x : E} (hx : CollisionFree x) :
    ContDiffAt ℝ ∞ P.potentialValue x := by
  have hg : ContDiff ℝ ∞ (fun y : E =>
      P.uniformGravity * (∑ i, P.mass i * coord i 2 y)) :=
    contDiff_const.mul (ContDiff.sum (fun i _ => contDiff_const.mul (coord i 2).contDiff))
  have hs : ContDiff ℝ ∞ (fun y : E =>
      ∑ i : Fin 2, P.groundStiffness i / 2 *
        (coord (cart i) 0 y - P.groundCenter i) ^ 2) :=
    ContDiff.sum (fun i _ => Interaction.quadratic_contDiff
      (coord (cart i) 0) (P.groundStiffness i) (P.groundCenter i))
  have hc : ContDiffAt ℝ ∞ (fun y : E =>
      P.springStiffness / 2 * (‖separation 4 1 y‖ - P.springLength) ^ 2) x :=
    Interaction.centralSpring_contDiffAt (separation 4 1) P.springStiffness
      P.springLength (hx 4 1 (by decide))
  have hp : ContDiffAt ℝ ∞ (fun y : E =>
      ∑ ij ∈ pairs, -P.pairCoupling ij / ‖separation ij.1 ij.2 y‖) x := by
    apply ContDiffAt.sum
    intro ij hij
    have hne := hx ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)
    exact Interaction.inverseDistance_contDiffAt (separation ij.1 ij.2) (P.pairCoupling ij) hne
  exact ((hg.contDiffAt.add hs.contDiffAt).add hc).add hp

/-- The independently written differential, with each pair acting through relative displacement. -/
def potentialDifferential (x : E) : E →L[ℝ] ℝ :=
  P.uniformGravity • (∑ i, P.mass i • coord i 2) +
    (∑ i : Fin 2, (P.groundStiffness i *
      (coord (cart i) 0 x - P.groundCenter i)) • coord (cart i) 0) +
    (P.springStiffness * (1 - P.springLength / ‖separation 4 1 x‖)) •
      (innerSL ℝ (separation 4 1 x)).comp (separation 4 1) +
    ∑ ij ∈ pairs, (P.pairCoupling ij / ‖separation ij.1 ij.2 x‖ ^ 3) •
      (innerSL ℝ (separation ij.1 ij.2 x)).comp (separation ij.1 ij.2)

/-- The displayed force coefficients come from differentiating the stated potential. -/
theorem potentialValue_hasFDerivAt {x : E} (hx : CollisionFree x) :
    HasFDerivAt P.potentialValue (P.potentialDifferential x) x := by
  have hg : HasFDerivAt (fun y : E => P.uniformGravity *
      (∑ i, P.mass i * coord i 2 y))
      (P.uniformGravity • (∑ i, P.mass i • coord i 2)) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (coord i 2).hasFDerivAt.const_mul (P.mass i))).const_mul _
  have hs := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => quadratic_hasFDerivAt (coord (cart i) 0)
      (P.groundStiffness i) (P.groundCenter i) x)
  have hc := centralSpring_hasFDerivAt (separation 4 1) P.springStiffness P.springLength
    (hx 4 1 (by decide))
  have hp := HasFDerivAt.fun_sum (u := pairs) (fun ij hij =>
    inverseDistance_hasFDerivAt (separation ij.1 ij.2) (P.pairCoupling ij)
      (hx ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)))
  exact ((hg.add hs).add hc).add hp

/-- The smooth potential is restricted to its genuine ambient base domain. -/
def ambientPotential : SmoothPotentialOn P.ambientBaseDomain :=
  Cartesian.potentialOfConfiguration P.ambientBaseDomain P.potentialValue
    (fun x => P.potentialValue_contDiffAt x.property)

/-- The domain potential agrees locally with the physical potential formula. -/
theorem ambientPotential_extend_eventuallyEq {t : ℝ} {x : E} (hx : CollisionFree x) :
    P.ambientPotential.extend =ᶠ[𝓝 (t, x)] (fun y => P.potentialValue y.2) := by
  filter_upwards [P.ambientBaseDomain.openSet.isOpen.mem_nhds hx] with y hy
  exact P.ambientPotential.extend_at ⟨y, hy⟩

/-- The domain differential equals the explicit spring and gravity differential. -/
theorem ambientPotential_differential (t : ℝ) {x : E} (hx : CollisionFree x) :
    P.ambientPotential.configurationDifferential t x = P.potentialDifferential x := by
  rw [P.ambientPotential.configurationDifferential_eq_mfderiv t x hx]
  have he : (fun y : E => P.ambientPotential.extend (t, y)) =ᶠ[𝓝 x]
      P.potentialValue := by
    filter_upwards [collisionFree_isOpen.mem_nhds hx] with y hy
    exact P.ambientPotential.extend_at ⟨(t, y), hy⟩
  exact (he.mfderiv_eq (I := Ambient.model) (I' := 𝓘(ℝ, ℝ))).trans
    (by rw [mfderiv_eq_fderiv]; exact (P.potentialValue_hasFDerivAt hx).fderiv)

end Parameters
end AOCM.CartChainBenchmark
