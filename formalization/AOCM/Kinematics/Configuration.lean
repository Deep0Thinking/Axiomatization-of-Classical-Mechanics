/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Topology.Order.Real

/-!
# Configuration manifolds and evolution domains

Configuration and tangent-state objects in the paper.
`Q.Carrier` is an arbitrary manifold; `EuclideanSpace ℝ (Fin Q.dim)` is its chart model,
not an assumption that configurations form a global vector space.
-/

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open Bundle

namespace AOCM

universe u

/-- `def:configuration`: a nonempty finite-dimensional smooth configuration manifold
without boundary, with the separation and countability hypotheses in the paper. -/
structure ConfigurationManifold where
  dim : ℕ
  Carrier : Type u
  topology : TopologicalSpace Carrier
  chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Carrier
  smooth : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ Carrier
  hausdorff : T2Space Carrier
  secondCountable : SecondCountableTopology Carrier
  nonempty : Nonempty Carrier

attribute [instance] ConfigurationManifold.topology ConfigurationManifold.chartedSpace
  ConfigurationManifold.smooth ConfigurationManifold.hausdorff
  ConfigurationManifold.secondCountable ConfigurationManifold.nonempty

namespace ConfigurationManifold

abbrev ModelSpace (Q : ConfigurationManifold) := EuclideanSpace ℝ (Fin Q.dim)

abbrev model (Q : ConfigurationManifold) := 𝓘(ℝ, Q.ModelSpace)

/-- A configuration is a point of the configuration manifold. -/
abbrev Configuration (Q : ConfigurationManifold) := Q.Carrier

/-- `def:velocity`: a velocity belongs to the tangent space at a specified point. -/
abbrev Velocity (Q : ConfigurationManifold) (q : Q.Carrier) := TangentSpace Q.model q

/-- `def:state`. A state has both a base configuration and a fiber vector. -/
abbrev KinematicState (Q : ConfigurationManifold) := TangentBundle Q.model Q.Carrier

/-- Kinematic evolution space: time and a position–velocity state. -/
abbrev EvolutionSpace (Q : ConfigurationManifold) := ℝ × Q.KinematicState

abbrev evolutionModel (Q : ConfigurationManifold) := 𝓘(ℝ, ℝ).prod Q.model.tangent

/-- Hausdorffness of the tangent bundle follows from the base and local
trivializations; it is a consequence, not an additional model assumption. -/
instance kinematicStateT2 (Q : ConfigurationManifold) : T2Space Q.KinematicState := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hb : x.proj = y.proj
  · let e := trivializationAt Q.ModelSpace (TangentSpace Q.model) x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ _)
    have hy : y ∈ e.source := e.mem_source.mpr (hb ▸ mem_baseSet_trivializationAt _ _ _)
    have he : e x ≠ e y := fun h => hxy (e.injOn hx hy h)
    exact (e.continuousAt hx).disjoint (disjoint_nhds_nhds.mpr he) (e.continuousAt hy)
  · exact (FiberBundle.continuous_proj Q.ModelSpace (TangentSpace Q.model)).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hb)
      (FiberBundle.continuous_proj Q.ModelSpace (TangentSpace Q.model)).continuousAt

/-- The explicit paper notation `(t, (q, v_q))`, with a dependent inner pair. -/
def state (Q : ConfigurationManifold) (t : ℝ) (q : Q.Carrier) (v_q : Q.Velocity q) :
    Q.EvolutionSpace := (t, ⟨q, v_q⟩)

@[simp] theorem state_time (Q : ConfigurationManifold) (t : ℝ) (q : Q.Carrier)
    (v_q : Q.Velocity q) : (Q.state t q v_q).1 = t := rfl

@[simp] theorem state_configuration (Q : ConfigurationManifold) (t : ℝ) (q : Q.Carrier)
    (v_q : Q.Velocity q) : (Q.state t q v_q).2.proj = q := rfl

@[simp] theorem state_velocity (Q : ConfigurationManifold) (t : ℝ) (q : Q.Carrier)
    (v_q : Q.Velocity q) : (Q.state t q v_q).2.snd = v_q := rfl

/-- Each actual tangent fiber has the dimension of the configuration chart model. -/
theorem velocity_finrank (Q : ConfigurationManifold) (q : Q.Carrier) :
    Module.finrank ℝ (Q.Velocity q) = Q.dim := by
  have h := (VectorBundle.continuousLinearEquivAt ℝ Q.ModelSpace (TangentSpace Q.model) q).toLinearEquiv.finrank_eq
  simpa only [ConfigurationManifold.ModelSpace, finrank_euclideanSpace_fin] using h

end ConfigurationManifold

/-- Tangent-state specialization of `def:state-domain`: a nonempty open subset, not assumed connected. -/
structure EvolutionDomain (Q : ConfigurationManifold) where
  openSet : TopologicalSpace.Opens Q.EvolutionSpace
  nonempty : (openSet : Set Q.EvolutionSpace).Nonempty

namespace EvolutionDomain

variable {Q : ConfigurationManifold}

abbrev Point (D : EvolutionDomain Q) := D.openSet

instance (D : EvolutionDomain Q) : Nonempty D.Point := D.nonempty.to_subtype

/-- `def:state-time-projection`. Its input is a single element of the domain subtype. -/
abbrev time (D : EvolutionDomain Q) (z : D.Point) : ℝ := z.val.1

/-- Projection of an admitted tangent state to its configuration. -/
def configuration (D : EvolutionDomain Q) (z : D.Point) : Q.Carrier := z.val.2.proj

/-- The velocity recorded at the configuration of an admitted state. -/
def velocity (D : EvolutionDomain Q) (z : D.Point) : Q.Velocity (D.configuration z) :=
  z.val.2.snd

theorem time_smooth (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ D.time :=
  contMDiff_fst.comp contMDiff_subtype_val

theorem configuration_smooth (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel Q.model ∞ D.configuration := by
  exact (Bundle.contMDiff_proj (TangentSpace Q.model)).comp
    (contMDiff_snd.comp contMDiff_subtype_val)

/-- At an admitted state, sufficiently nearby velocities at fixed time and configuration
remain admitted. No global condition on the velocity fiber is required. -/
theorem eventually_state_mem (D : EvolutionDomain Q) (z : D.Point) :
    ∀ᶠ v in nhds (D.velocity z), Q.state (D.time z) (D.configuration z) v ∈ D.openSet := by
  have hc : Continuous (Q.state (D.time z) (D.configuration z)) :=
    continuous_const.prodMk
      (FiberBundle.totalSpaceMk_isInducing Q.ModelSpace (TangentSpace Q.model)
        (D.configuration z)).continuous
  exact hc.continuousAt (D.openSet.isOpen.mem_nhds z.property)

end EvolutionDomain

/-- The paper's nonempty open real time interval, allowing unbounded intervals. -/
structure TimeInterval where
  openSet : TopologicalSpace.Opens ℝ
  nonempty : (openSet : Set ℝ).Nonempty
  ordConnected : Set.OrdConnected (openSet : Set ℝ)

namespace TimeInterval

abbrev Point (I : TimeInterval) := I.openSet

instance (I : TimeInterval) : Nonempty I.Point := I.nonempty.to_subtype

/-- All real times are an allowed time interval. -/
def all : TimeInterval where
  openSet := ⊤
  nonempty := Set.univ_nonempty
  ordConnected := Set.ordConnected_univ

end TimeInterval

end AOCM
