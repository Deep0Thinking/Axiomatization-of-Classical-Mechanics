/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Constraints.EquilibriumDomain

/-!
# Equilibrium on a bounded admitted time domain

A zero-force identity constraint admits rest on (−1, 1). It has no all-time
equilibrium because time 2 is excluded; domain admission is part of the claim.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace AOCM.BoundedTimeEquilibrium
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
theorem equilibriumOn_window (Q : ConfigurationManifold) (g : MassMetric Q) (q : Q.Carrier) :
    (freeWindow Q g).IsEquilibriumOn window q := by
  apply ((freeWindow Q g).equilibriumOn_iff_force window q (fun t => t.property)).mpr
  intro t
  exact ContinuousLinearMap.zero_comp _

/-- The same model has no all-real-time equilibrium: time 2 is excluded. -/
theorem not_global_equilibrium (Q : ConfigurationManifold) (g : MassMetric Q) (q : Q.Carrier) :
    ¬ (freeWindow Q g).IsEquilibrium q := by
  rintro ⟨γ, _, _⟩
  have h := γ.admissible ⟨2, Set.mem_univ _⟩
  change (-1 : ℝ) < 2 ∧ (2 : ℝ) < 1 at h
  linarith [h.2]

end AOCM.BoundedTimeEquilibrium
