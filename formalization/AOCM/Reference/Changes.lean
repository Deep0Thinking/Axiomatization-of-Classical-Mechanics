/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.AccelerationComparison
public import AOCM.Force.Reconstruction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Reference changes, scaling and identification

The reference-change formula compares the existing accelerations in one local
frame. Its force-compensation and scaling consequences preserve the entire law.
Velocity independence on open admitted velocity fibers then identifies the
connection and force for a fixed mass metric.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

namespace ReferenceConnection

variable {Q : ConfigurationManifold} (conn conn' : ReferenceConnection Q)
  {D : EvolutionDomain Q}

/-- A connection difference whose diagonal is locally constant must vanish. -/
theorem difference_eq_zero_of_diagonal_locally_constant (q : Q.Carrier) (v : Q.Velocity q)
    (h : ∀ᶠ u in 𝓝 v, conn.difference conn' q u u = conn.difference conn' q v v) :
    conn.difference conn' q = 0 := by
  have hdiag (u : Q.Velocity q) : conn.difference conn' q u u = 0 := by
    have hp : ∀ᶠ s : ℝ in 𝓝 0,
        conn.difference conn' q (v + s • u) (v + s • u) = conn.difference conn' q v v := by
      have hc : Continuous (fun s : ℝ => v + s • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have ht : Filter.Tendsto (fun s : ℝ => v + s • u) (𝓝 0) (𝓝 v) := by
        simpa using hc.tendsto 0
      exact ht.eventually h
    have hm : ∀ᶠ s : ℝ in 𝓝 0,
        conn.difference conn' q (v - s • u) (v - s • u) = conn.difference conn' q v v := by
      have hc : Continuous (fun s : ℝ => v - s • u) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have ht : Filter.Tendsto (fun s : ℝ => v - s • u) (𝓝 0) (𝓝 v) := by
        simpa using hc.tendsto 0
      exact ht.eventually h
    have hne : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
    obtain ⟨s, ⟨hsplus, hsminus⟩, hs⟩ :=
      (((hp.and hm).filter_mono nhdsWithin_le_nhds).and hne).exists
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply] at hsplus hsminus
    have hz : (2 * s ^ 2) • conn.difference conn' q u u = 0 := by
      linear_combination (norm := module) hsplus + hsminus
    exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hs))
  ext u w
  change conn.difference conn' q u w = 0
  have hsum := hdiag (u + w)
  simp only [map_add, add_apply, hdiag, conn.difference_symmetric conn' q w u,
    zero_add, add_zero] at hsum
  have hz : (2 : ℝ) • conn.difference conn' q u w = 0 := by
    simpa only [two_smul] using hsum
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Geodesic motion (affinely parametrized): the time parameter is the supplied physical clock. -/
def IsFreeHistory {I : TimeInterval} (γ : ConfigurationHistory Q I) : Prop :=
  ∀ t : I.Point, conn.acceleration γ t = 0

/-- Equality of connections on the configurations visited by the domain. -/
def AgreeOn (O : Set Q.Carrier) : Prop := ∀ q ∈ O, conn.difference conn' q = 0

end ReferenceConnection

namespace GeneralizedForceLaw

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q}

/-- Constant rescaling preserves the actual cotangent-bundle regularity. -/
theorem smul_regular (c : ℝ) (F : GeneralizedForceLaw D) :
    ContMDiff Q.evolutionModel Q.cotangentModel 1
      (fun z => (⟨D.configuration z, c • F.toFun z⟩ : Q.CotangentBundle)) := by
  intro z
  let e := trivializationAt Q.CotangentModelSpace Q.Covector (D.configuration z)
  have hz : D.configuration z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(D.configuration_smooth.of_le (by simp)) z, ?_⟩
  have hf := (Bundle.contMDiffAt_totalSpace.mp (F.regular z)).2
  have hc : ContMDiffAt Q.evolutionModel 𝓘(ℝ, ℝ) 1 (fun _ : D.Point => c) z := contMDiffAt_const
  apply (hc.smul hf).congr_of_eventuallyEq
  filter_upwards [D.configuration_smooth.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hz)] with y hy
  exact (e.linear ℝ hy).map_smul c (F.toFun y)

def scaled (c : ℝ) (F : GeneralizedForceLaw D) : GeneralizedForceLaw D :=
  ⟨fun z => c • F.toFun z, smul_regular c F⟩

@[simp] theorem scaled_apply (c : ℝ) (F : GeneralizedForceLaw D) (z : D.Point) :
    (F.scaled c).toFun z = c • F.toFun z := rfl

/-- `def:velocity-independent-force`: two admitted velocities at the same time and configuration give the same force. -/
def IsVelocityIndependent (F : GeneralizedForceLaw D) : Prop :=
  ∀ (t : ℝ) (q : Q.Carrier) (v w : Q.Velocity q)
    (hv : Q.state t q v ∈ D.openSet) (hw : Q.state t q w ∈ D.openSet),
    F.toFun ⟨Q.state t q v, hv⟩ = F.toFun ⟨Q.state t q w, hw⟩

end GeneralizedForceLaw

namespace MassMetric

variable {Q : ConfigurationManifold} (g : MassMetric Q) {D : EvolutionDomain Q}

/-- The positive common mass scale is supplied explicitly. -/
def scaled (c : ℝ) (hc : 0 < c) : MassMetric Q where
  form := fun q => c • g.form q
  symmetric := by intro q v w; change c * g.form q v w = c * g.form q w v; rw [g.symmetric]
  positive := by intro q v hv; exact mul_pos hc (g.positive q v hv)
  regular := g.regular.const_smul_section

@[simp] theorem scaled_flat (c : ℝ) (hc : 0 < c) (q : Q.Carrier) (v : Q.Velocity q) :
    (g.scaled c hc).flat q v = c • g.flat q v := rfl

/-- The changed force is a genuine C¹ law, constructed before its pointwise formula is used. -/
def compensatedForce (conn conn' : ReferenceConnection Q) (F : GeneralizedForceLaw D) :
    GeneralizedForceLaw D := g.associatedForce conn' (g.lawOfForce conn F)

theorem compensatedForce_apply (conn conn' : ReferenceConnection Q)
    (F : GeneralizedForceLaw D) (z : D.Point) :
    (g.compensatedForce conn conn' F).toFun z = F.toFun z +
      g.flat (D.configuration z) (conn.difference conn' (D.configuration z)
        (D.velocity z) (D.velocity z)) := by
  rw [compensatedForce, g.associatedForce_apply, conn.lawAcceleration_difference conn',
    map_add, g.lawOfForce_acceleration, g.flat_sharp]

/-- `prop:reference-change`: compensating the connection change preserves the entire law. -/
theorem change_reference (conn conn' : ReferenceConnection Q) (F : GeneralizedForceLaw D) :
    g.lawOfForce conn' (g.compensatedForce conn conn' F) = g.lawOfForce conn F :=
  g.lawOfForce_associatedForce conn' _

/-- `prop:mass-scale`: mass and force must be rescaled together. -/
theorem common_scaling (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D)
    (c : ℝ) (hc : 0 < c) :
    (g.scaled c hc).lawOfForce conn (F.scaled c) = g.lawOfForce conn F := by
  apply (g.scaled c hc).associatedForce_injective conn
  rw [(g.scaled c hc).associatedForce_lawOfForce]
  apply GeneralizedForceLaw.ext
  funext z
  rw [GeneralizedForceLaw.scaled_apply, (g.scaled c hc).associatedForce_apply,
    g.scaled_flat, g.lawOfForce_acceleration, g.flat_sharp]

/-- `prop:restricted-identification`: the fixed metric and open velocity fibers are essential hypotheses. -/
theorem velocityIndependent_identification (conn conn' : ReferenceConnection Q)
    (F F' : GeneralizedForceLaw D) (hF : F.IsVelocityIndependent) (hF' : F'.IsVelocityIndependent) :
    g.lawOfForce conn F = g.lawOfForce conn' F' ↔
      conn.AgreeOn conn' (Set.range D.configuration) ∧ F = F' := by
  constructor
  · intro hlaw
    have hforce : F' = g.compensatedForce conn conn' F := by
      rw [compensatedForce, hlaw, g.associatedForce_lawOfForce]
    have hbalance (z : D.Point) : F'.toFun z = F.toFun z +
        g.flat (D.configuration z) (conn.difference conn' (D.configuration z)
          (D.velocity z) (D.velocity z)) := by
      rw [hforce, g.compensatedForce_apply]
    have hagree : conn.AgreeOn conn' (Set.range D.configuration) := by
      intro q hq
      obtain ⟨z, rfl⟩ := hq
      have hstate : Continuous (Q.state (D.time z) (D.configuration z)) :=
        continuous_const.prodMk
          (FiberBundle.continuous_totalSpaceMk Q.ModelSpace (TangentSpace Q.model)
            (D.configuration z))
      have hadmitted : ∀ᶠ u in 𝓝 (D.velocity z),
          Q.state (D.time z) (D.configuration z) u ∈ D.openSet :=
        hstate.continuousAt.preimage_mem_nhds (D.openSet.isOpen.mem_nhds z.property)
      apply conn.difference_eq_zero_of_diagonal_locally_constant conn'
        (D.configuration z) (D.velocity z)
      filter_upwards [hadmitted] with u hu
      apply g.flat_injective (D.configuration z)
      have hFz := hF (D.time z) (D.configuration z) u (D.velocity z) hu z.property
      have hF'z := hF' (D.time z) (D.configuration z) u (D.velocity z) hu z.property
      have hu_balance := hbalance ⟨Q.state (D.time z) (D.configuration z) u, hu⟩
      rw [hFz, hF'z] at hu_balance
      exact add_left_cancel (hu_balance.symm.trans (hbalance z))
    refine ⟨hagree, ?_⟩
    apply GeneralizedForceLaw.ext
    funext z
    have hz := hagree (D.configuration z) ⟨z, rfl⟩
    simpa only [hz, zero_apply, map_zero, add_zero] using (hbalance z).symm
  · rintro ⟨hagree, rfl⟩
    apply conn'.lawAcceleration_injective
    funext z
    rw [conn.lawAcceleration_difference conn', hagree (D.configuration z) ⟨z, rfl⟩]
    simp only [zero_apply, add_zero, g.lawOfForce_acceleration]

end MassMetric

namespace NewtonianModel

/-- Unforced motions: zero force along this motion is equivalent to free reference motion. -/
theorem unforced_iff (P : NewtonianModel) {I : TimeInterval}
    (γ : AdmissibleHistory P.domain I) (hγ : γ.IsMotion P.model.law) :
    P.connection.IsFreeHistory γ.history ↔ ∀ t, P.force.toFun (γ.stateHistory t) = 0 := by
  have h := (P.isMotion_iff_Newton γ).mp hγ
  constructor
  · intro hf t
    rw [← h t, hf t, map_zero]
  · intro hf t
    apply P.massMetric.flat_injective (γ.history t)
    rw [h t, hf t, map_zero]

end NewtonianModel

end AOCM
