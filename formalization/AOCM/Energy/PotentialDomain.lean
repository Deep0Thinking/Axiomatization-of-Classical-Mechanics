/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Balance

/-!
# Potentials on open time–configuration domains

A potential needs no value or regularity at excluded configurations. The total
representative used for differentiation agrees with the potential on its open
domain; all identities below are evaluated there. Global potentials remain a
special case.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCM

/-- A nonempty open time–configuration domain, which can exclude collisions. -/
structure PotentialDomain (Q : ConfigurationManifold) where
  openSet : TopologicalSpace.Opens (ℝ × Q.Carrier)
  nonempty : (openSet : Set (ℝ × Q.Carrier)).Nonempty

namespace PotentialDomain
variable {Q : ConfigurationManifold}

/-- A time–configuration point belonging to the declared open domain. -/
abbrev Point (B : PotentialDomain Q) := B.openSet

instance (B : PotentialDomain Q) : Nonempty B.Point := B.nonempty.to_subtype

/-- Every admitted state has its time and configuration in this potential domain. -/
def Covers (B : PotentialDomain Q) (D : EvolutionDomain Q) : Prop :=
  ∀ z : D.Point, (D.time z, D.configuration z) ∈ B.openSet

/-- The unrestricted time–configuration domain. -/
def full (Q : ConfigurationManifold) : PotentialDomain Q :=
  ⟨⊤, Set.univ_nonempty⟩

/-- All velocities over the admitted time–configuration points. -/
def evolutionDomain (B : PotentialDomain Q) : EvolutionDomain Q where
  openSet := ⟨{z | (z.1, z.2.proj) ∈ B.openSet},
    B.openSet.isOpen.preimage (continuous_fst.prodMk
      ((FiberBundle.continuous_proj Q.ModelSpace (TangentSpace Q.model)).comp continuous_snd))⟩
  nonempty := by
    obtain ⟨⟨t, q⟩, h⟩ := B.nonempty
    exact ⟨Q.state t q 0, h⟩

/-- The full velocity domain is covered by its defining potential domain. -/
theorem covers_evolutionDomain (B : PotentialDomain Q) : B.Covers B.evolutionDomain :=
  fun z => z.property

end PotentialDomain

/-- A function of class `n` on its declared open time–configuration domain. -/
abbrev DomainPotential {Q : ConfigurationManifold} (B : PotentialDomain Q) (n : ℕ∞ω) :=
  ContMDiffMap (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) B.Point ℝ n

/-- A C² potential on an open time–configuration domain. -/
abbrev PotentialOn {Q : ConfigurationManifold} (B : PotentialDomain Q) := DomainPotential B 2

/-- A smooth potential on an open time–configuration domain. -/
abbrev SmoothPotentialOn {Q : ConfigurationManifold} (B : PotentialDomain Q) :=
  DomainPotential B ∞

namespace DomainPotential
variable {Q : ConfigurationManifold} {B : PotentialDomain Q} {n : ℕ∞ω}
  (U : DomainPotential B n)

/-- A total representative; its values outside the declared open domain are immaterial. -/
def extend (x : ℝ × Q.Carrier) : ℝ := by
  classical
  exact if h : x ∈ B.openSet then U ⟨x, h⟩ else 0

@[simp] theorem extend_at (x : B.Point) : U.extend x.val = U x := by
  simp [extend, x.property]

/-- The representative retains the declared regularity at every admitted base point. -/
theorem extend_contMDiffAt (x : B.Point) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) n U.extend x.val := by
  have h : ContMDiffAt (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) n
      (fun y : B.Point => U.extend y.val) x := by
    simpa only [U.extend_at] using U.contMDiff x
  exact contMDiffAt_subtype_iff.mp h

/-- The partial time derivative of the representative, used only inside the domain. -/
def timeDerivative (t : ℝ) (q : Q.Carrier) : ℝ :=
  mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U.extend (t, q) (1, 0)

/-- The configuration differential of the representative, used only inside the domain. -/
def configurationDifferential (t : ℝ) (q : Q.Carrier) : Q.Covector q :=
  (mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U.extend (t, q)).comp
    (ContinuousLinearMap.inr ℝ ℝ (Q.Velocity q))

/-- Evaluate a potential on the time and configuration of a state. -/
def onStates (D : EvolutionDomain Q) (z : D.Point) : ℝ :=
  U.extend (D.time z, D.configuration z)

/-- Pullback regularity uses only that the admitted states lie over the potential domain. -/
theorem onStates_contMDiff {D : EvolutionDomain Q} (hD : B.Covers D) (hn : n ≤ ∞) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) n (U.onStates D) := by
  intro z
  exact (U.extend_contMDiffAt ⟨_, hD z⟩).comp z
    ((D.time_smooth.of_le hn z).prodMk (D.configuration_smooth.of_le hn z))

/-- The chain rule along a second-order field needs no extension across a boundary. -/
theorem rate_onStates {D : EvolutionDomain Q} (hD : B.Covers D) (hn : 1 ≤ n)
    (Γ : SecondOrderField D) (z : D.Point) :
    Γ.observableRate (U.onStates D) z = U.timeDerivative (D.time z) (D.configuration z) +
      U.configurationDifferential (D.time z) (D.configuration z) (D.velocity z) := by
  have ht := D.time_smooth.mdifferentiable (by simp) z
  have hq := D.configuration_smooth.mdifferentiable (by simp) z
  have h := mfderiv_comp_apply z ((U.extend_contMDiffAt ⟨_, hD z⟩).mdifferentiableAt (by intro hzero; rw [hzero] at hn; norm_num at hn))
    (ht.prodMk hq) (Γ.toFun z)
  rw [mfderiv_prodMk ht hq] at h
  change Γ.observableRate (U.onStates D) z =
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U.extend (D.time z, D.configuration z)
      (mfderiv Q.evolutionModel 𝓘(ℝ, ℝ) D.time z (Γ.toFun z),
       mfderiv Q.evolutionModel Q.model D.configuration z (Γ.toFun z)) at h
  rw [Γ.time_component, Γ.configuration_component] at h
  rw [h]
  change _ = _ + _
  rw [show ((1 : ℝ), D.velocity z) = (1, 0) + (0, D.velocity z) by simp, map_add]
  rfl

end DomainPotential

/-- Restrict a global C² potential to any declared open base domain. -/
def Potential.restrictTo {Q : ConfigurationManifold} (U : Potential Q)
    (B : PotentialDomain Q) : PotentialOn B :=
  ⟨fun x => U x.val, U.contMDiff.comp contMDiff_subtype_val⟩

/-- A potential decomposition whose potential is needed only on a covering base domain. -/
structure PotentialDecompositionOn {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (F : GeneralizedForceLaw D) where
  domain : PotentialDomain Q
  covers : domain.Covers D
  potential : PotentialOn domain
  residual : GeneralizedForceLaw D
  equation : ∀ z, F.toFun z =
    -potential.configurationDifferential (D.time z) (D.configuration z) + residual.toFun z

namespace PotentialDecompositionOn
variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {F : GeneralizedForceLaw D}
  (V : PotentialDecompositionOn F) (g : MassMetric Q)

/-- Mechanical energy on the admitted state domain. -/
def mechanicalEnergy (z : D.Point) : ℝ := g.kineticEnergy D z + V.potential.onStates D z

theorem mechanicalEnergy_contMDiff :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 (V.mechanicalEnergy g) :=
  (g.kineticEnergy_smooth.of_le (by simp)).add
    ((V.potential.onStates_contMDiff V.covers (WithTop.coe_le_coe.mpr le_top)).of_le (by norm_num))

/-- The energy balance holds for potentials on an open covering base domain. -/
theorem mechanicalEnergy_balance (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    (z : D.Point) :
    (g.lawOfForce conn F).observableRate (V.mechanicalEnergy g) z =
      V.potential.timeDerivative (D.time z) (D.configuration z) + V.residual.power z := by
  let Γ := g.lawOfForce conn F
  have h := D.scalarRate_add (Γ.toFun z)
    (g.kineticEnergy_smooth.mdifferentiable (by simp) z)
    ((V.potential.onStates_contMDiff V.covers (WithTop.coe_le_coe.mpr le_top)).mdifferentiable (by norm_num) z)
  change Γ.observableRate (V.mechanicalEnergy g) z =
    Γ.observableRate (g.kineticEnergy D) z + Γ.observableRate (V.potential.onStates D) z at h
  rw [h, g.work_energy conn F hconn, V.potential.rate_onStates V.covers (by norm_num)]
  have hf := congrArg (fun f : Q.Covector (D.configuration z) => f (D.velocity z)) (V.equation z)
  change F.power z = -V.potential.configurationDifferential (D.time z) (D.configuration z)
    (D.velocity z) + V.residual.power z at hf
  rw [hf]
  ring

/-- Time-independence on the admitted domain and zero residual imply conservation. -/
theorem mechanicalEnergy_conserved (conn : ReferenceConnection Q) (hconn : conn.IsMetricCompatible g)
    (ht : ∀ z : D.Point, V.potential.timeDerivative (D.time z) (D.configuration z) = 0)
    (hr : V.residual = GeneralizedForceLaw.zero D) :
    (g.lawOfForce conn F).IsFirstIntegral (V.mechanicalEnergy g) := by
  refine ⟨V.mechanicalEnergy_contMDiff g, fun z => ?_⟩
  rw [V.mechanicalEnergy_balance g conn hconn, ht, hr,
    GeneralizedForceLaw.zero_power, add_zero]

end PotentialDecompositionOn

/-- On the full base domain, restriction and the total representative recover the global function. -/
@[simp] theorem Potential.restrictTo_full_extend {Q : ConfigurationManifold} (U : Potential Q) :
    (U.restrictTo (PotentialDomain.full Q)).extend = U := by
  funext x
  simp [DomainPotential.extend, Potential.restrictTo, PotentialDomain.full]

/-- Every original global decomposition is a decomposition on the full base domain. -/
def PotentialDecomposition.toOn {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    {F : GeneralizedForceLaw D} (V : PotentialDecomposition F) : PotentialDecompositionOn F where
  domain := PotentialDomain.full Q
  covers := fun _ => Set.mem_univ _
  potential := V.potential.restrictTo (PotentialDomain.full Q)
  residual := V.residual
  equation := by
    intro z
    have hd : (V.potential.restrictTo (PotentialDomain.full Q)).configurationDifferential
        (D.time z) (D.configuration z) =
        V.potential.configurationDifferential (D.time z) (D.configuration z) := by
      unfold DomainPotential.configurationDifferential Potential.configurationDifferential
      rw [Potential.restrictTo_full_extend]
    change F.toFun z =
      -(V.potential.restrictTo (PotentialDomain.full Q)).configurationDifferential
        (D.time z) (D.configuration z) + V.residual.toFun z
    rw [hd]
    exact V.equation z


/-- Moving a global decomposition to the domain API changes no energy values. -/
@[simp] theorem PotentialDecomposition.toOn_mechanicalEnergy {Q : ConfigurationManifold}
    {D : EvolutionDomain Q} {F : GeneralizedForceLaw D}
    (V : PotentialDecomposition F) (g : MassMetric Q) (z : D.Point) :
    V.toOn.mechanicalEnergy g z = V.mechanicalEnergy g z := by
  simp only [PotentialDecompositionOn.mechanicalEnergy, PotentialDecomposition.mechanicalEnergy,
    PotentialDecomposition.toOn, DomainPotential.onStates, Potential.restrictTo_full_extend,
    Potential.onStates]

end AOCM
