/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Topology of bundle total spaces

The total space of a fiber bundle inherits second countability and Hausdorffness
from its base and model fiber. These consequences supply the state-manifold
hypotheses for tangent and cotangent bundles.
-/

@[expose] public section

noncomputable section

open Bundle TopologicalSpace Set

namespace AOCM.BundleTopology

universe u v w

variable {B : Type u} {F : Type v} {E : B → Type w}
  [TopologicalSpace B] [TopologicalSpace F]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- Countably many trivialization sources cover the total space, and each source
is homeomorphic to a subspace of the second-countable product of base and fiber. -/
theorem secondCountableTopology_totalSpace [SecondCountableTopology B]
    [SecondCountableTopology F] : SecondCountableTopology (TotalSpace F E) := by
  let e : B → Trivialization F (Bundle.TotalSpace.proj : TotalSpace F E → B) :=
    trivializationAt F E
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds
    (fun b : B => (e b).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b))
  have : Countable s := hsc.to_subtype
  have : ∀ b : s, SecondCountableTopology (e b.val).source := fun b =>
    (e b.val).toOpenPartialHomeomorph.secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (fun b : s => (e b.val).open_source)
  ext x
  constructor
  · simp
  · intro _
    have hx : x.proj ∈ ⋃ b ∈ s, (e b).baseSet := by rw [hs]; trivial
    obtain ⟨b, hbs, hxb⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨b, hbs⟩, (e b).mem_source.mpr hxb⟩

/-- Different base points are separated by projection; points in the same fiber
are separated inside a common trivialization. -/
theorem t2Space_totalSpace [T2Space B] [T2Space F] : T2Space (TotalSpace F E) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hb : x.proj = y.proj
  · let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt _ _ _)
    have hy : y ∈ e.source := e.mem_source.mpr (hb ▸ mem_baseSet_trivializationAt _ _ _)
    have he : e x ≠ e y := fun h => hxy (e.injOn hx hy h)
    exact (e.continuousAt hx).disjoint (disjoint_nhds_nhds.mpr he) (e.continuousAt hy)
  · exact (FiberBundle.continuous_proj F E).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hb) (FiberBundle.continuous_proj F E).continuousAt

end AOCM.BundleTopology
