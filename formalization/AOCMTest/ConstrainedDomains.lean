module

public import AOCM.Constraints.SecondVariationDomain
public import AOCM.Examples.CartChain.Reduction

/-!
# Contracts for open-domain holonomic mechanics

These tests keep admission, time dependence and dissipative rest behavior
explicit. In particular, equilibrium on a bounded time interval must not
be confused with the original all-real-time equilibrium definition.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false

namespace AOCMTest.ConstrainedDomains
open AOCM

def window : TimeInterval where
  openSet := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  nonempty := ⟨0, by constructor <;> norm_num⟩
  ordConnected := Set.ordConnected_Ioo

def windowDomain (Q : ConfigurationManifold) : EvolutionDomain Q where
  openSet := ⟨{z | z.1 ∈ window.openSet}, window.openSet.isOpen.preimage continuous_fst⟩
  nonempty := ⟨Q.state 0 (Classical.choice Q.nonempty) 0, by constructor <;> norm_num⟩

def freeWindow (Q : ConfigurationManifold) (g : MassMetric Q) : HolonomicNewtonianModel where
  ambient := Q
  ambientMetric := g
  configuration := Q
  constraint := ⟨id, Manifold.IsSmoothEmbedding.id⟩
  domain := windowDomain Q
  applied _ := 0
  regular := (Bundle.contMDiff_zeroSection ℝ (F := Q.CotangentModelSpace) Q.Covector).comp
    (windowDomain Q).configuration_smooth

/-- An actual model on a bounded open time domain admits rest on that interval. -/
example (Q : ConfigurationManifold) (g : MassMetric Q) (q : Q.Carrier) :
    (freeWindow Q g).IsEquilibriumOn window q := by
  apply ((freeWindow Q g).equilibriumOn_iff_force window q (fun t => t.property)).mpr
  intro t
  exact ContinuousLinearMap.zero_comp _

/-- The same model has no all-real-time equilibrium: time 2 is excluded. -/
example (Q : ConfigurationManifold) (g : MassMetric Q) (q : Q.Carrier) :
    ¬ (freeWindow Q g).IsEquilibrium q := by
  rintro ⟨γ, _, _⟩
  have h := γ.admissible ⟨2, Set.mem_univ _⟩
  change (-1 : ℝ) < 2 ∧ (2 : ℝ) < 1 at h
  linarith [h.2]

/-- Pullback differentiates a time-dependent potential on its open domain; it does not
silently impose autonomy or a global ambient extension. -/
example {Q M : ConfigurationManifold} (i : HolonomicConstraint Q M)
    (B : PotentialDomain M) (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × Q.Carrier, (x.1, i.toFun x.2) ∈ B.openSet)
    (t : ℝ) (q : Q.Carrier) (hq : (t, i.toFun q) ∈ B.openSet) :
    (i.pullPotentialOn U hne).timeDerivative t q = U.timeDerivative t (i.toFun q) ∧
      (i.pullPotentialOn U hne).configurationDifferential t q =
        (U.configurationDifferential t (i.toFun q)).comp (i.differential q) :=
  ⟨i.pullPotentialOn_timeDerivative U hne t q hq,
    i.pullPotentialOn_differential U hne t q hq⟩

/-- The energy contract retains both nonautonomous work and residual power. -/
example (C : HolonomicNewtonianModel) (B : PotentialDomain C.ambient)
    (U : SmoothPotentialOn B)
    (hne : ∃ x : ℝ × C.configuration.Carrier, (x.1, C.constraint.toFun x.2) ∈ B.openSet)
    (hD : ∀ z : C.domain.Point,
      (C.domain.time z, C.constraint.toFun (C.domain.configuration z)) ∈ B.openSet)
    (R : GeneralizedForceLaw C.domain)
    (hF : ∀ z, C.inducedForce.toFun z =
      -(U.configurationDifferential (C.domain.time z)
        (C.constraint.toFun (C.domain.configuration z))).comp
          (C.constraint.differential (C.domain.configuration z)) + R.toFun z)
    (z : C.domain.Point) :
    C.model.law.observableRate
        ((C.potentialDecompositionOn U hne hD R hF).mechanicalEnergy C.metric) z =
      U.timeDerivative (C.domain.time z) (C.constraint.toFun (C.domain.configuration z)) +
        R.toFun z (C.domain.velocity z) :=
  C.potentialDecompositionOn_balance U hne hD R hF z

/-- Nonzero viscous damping is allowed in the collision-excluding equilibrium criterion. -/
example (P : CartChainBenchmark.Parameters) (hA : P.driveAmplitude = 0)
    (q : P.configuration.Carrier)
    (hq : CartChainBenchmark.CollisionFree (P.constraint.toFun q)) :
    P.mechanicalModel.IsEquilibrium q ↔
      (P.potentialDifferential (P.constraint.toFun q)).comp (P.constraint.differential q) = 0 :=
  P.equilibrium_iff_critical hA q hq

/-- Conservative specialization of the singular constrained model needs no assumed
correspondence and no potential value at collisions. -/
example (P : CartChainBenchmark.Parameters) (hA : P.driveAmplitude = 0)
    (hη : ∀ i, P.drag i = 0) (I : TimeInterval) (γ : AdmissibleHistory P.domain I) :
    P.mechanicalModel.IsIdealMotion γ ↔
      (P.mechanicalModel.metric.naturalLagrangianOn P.potential
        P.baseDomain.covers_evolutionDomain).IsStationary γ :=
  P.natural_reduction hA hη γ

/-- Criticality for a singular constrained potential is the differential on the
actual admitted configuration manifold. -/
example (P : CartChainBenchmark.Parameters) (q : P.configuration.Carrier)
    (hq : CartChainBenchmark.CollisionFree (P.constraint.toFun q)) :
    mfderiv P.configuration.model 𝓘(ℝ, ℝ)
        (P.potential.slice 0 ⟨q, hq⟩) ⟨q, hq⟩ =
      (P.potentialDifferential (P.constraint.toFun q)).comp (P.constraint.differential q) := by
  rw [P.potential.slice_differential, P.potential_differential _ hq]

end AOCMTest.ConstrainedDomains
