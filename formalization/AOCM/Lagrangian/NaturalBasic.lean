/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Energy.Balance
public import AOCM.Geometry.Connection.KoszulRegularity
public import AOCM.Lagrangian.Basic
public import AOCM.Reference.Changes

/-!
# Natural Lagrangian data and regularity

Smooth potentials, conservative forces, the Levi–Civita connection, and the
natural Lagrangian's momentum and invertible velocity Hessian. Correspondence
with Newtonian dynamics is proved after its coordinate differential identities.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM

abbrev SmoothPotential (Q : ConfigurationManifold) :=
  ContMDiffMap (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) (ℝ × Q.Carrier) ℝ ∞

namespace SmoothPotential
variable {Q : ConfigurationManifold} (U : SmoothPotential Q)

def toPotential : Potential Q := ⟨U, U.contMDiff.of_le (WithTop.coe_le_coe.mpr le_top)⟩

def onStates (D : EvolutionDomain Q) (z : D.Point) : ℝ := U (D.time z, D.configuration z)

theorem onStates_smooth (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ (U.onStates D) :=
  U.contMDiff.comp (D.time_smooth.prodMk D.configuration_smooth)

/-- The configuration differential is the ordinary manifold differential with time fixed. -/
theorem configurationDifferential_eq_mfderiv (t : ℝ) (q : Q.Carrier) :
    U.toPotential.configurationDifferential t q =
      mfderiv Q.model 𝓘(ℝ, ℝ) (fun r => U (t, r)) q := by
  have hU := U.contMDiff.mdifferentiable (by simp) (t, q)
  have hp : MDifferentiableAt Q.model (𝓘(ℝ, ℝ).prod Q.model)
      (fun r : Q.Carrier => (t, r)) q := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hpair : HasMFDerivAt Q.model (𝓘(ℝ, ℝ).prod Q.model)
      (fun r : Q.Carrier => (t, r)) q
      ((0 : Q.Velocity q →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Q.Velocity q))) :=
    (hasMFDerivAt_const t q).prodMk (hasMFDerivAt_id q)
  ext v
  have h := mfderiv_comp_apply q hU hp v
  rw [hpair.mfderiv] at h
  exact h.symm

/-- The configuration differential is a smooth section of the actual cotangent bundle along states. -/
theorem configurationDifferential_regular (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel Q.cotangentModel ∞
      (fun z : D.Point => (⟨D.configuration z,
        U.toPotential.configurationDifferential (D.time z) (D.configuration z)⟩ : Q.CotangentBundle)) := by
  intro z₀
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨D.configuration_smooth z₀, ?_⟩
  have hf : ContMDiff (Q.evolutionModel.prod Q.model) 𝓘(ℝ, ℝ) ∞
      (fun p : D.Point × Q.Carrier => U (D.time p.1, p.2)) :=
    U.contMDiff.comp ((D.time_smooth.comp contMDiff_fst).prodMk contMDiff_snd)
  have hd := (hf (z₀, D.configuration z₀)).mfderiv
    (fun z q => U (D.time z, q)) D.configuration (D.configuration_smooth z₀)
      (m := ∞) (by simp)
  convert! hd using 1
  funext z
  simp only [U.configurationDifferential_eq_mfderiv]
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  have hr (r₀ r : ℝ) :
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) r₀).continuousLinearMapAt ℝ r =
        ContinuousLinearMap.id ℝ ℝ := by
    rw [(tangentBundleCore 𝓘(ℝ, ℝ) ℝ).trivializationAt_continuousLinearMapAt (by simp)]
    exact tangentBundleCore_coordChange_model_space _ _ _
  rw [hr]
  change (Bundle.Trivial.trivialization Q.Carrier ℝ).continuousLinearMapAt ℝ
    (D.configuration z) ∘L _ = _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization]

theorem conservativeForce_regular (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel Q.cotangentModel ∞
      (fun z : D.Point => (⟨D.configuration z,
        -U.toPotential.configurationDifferential (D.time z) (D.configuration z)⟩ : Q.CotangentBundle)) := by
  intro z₀
  have h := (contMDiffAt_hom_bundle _).mp (U.configurationDifferential_regular D z₀)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨h.1, ?_⟩
  convert! h.2.neg using 1
  funext z
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.neg_comp]

def conservativeForce (D : EvolutionDomain Q) : GeneralizedForceLaw D where
  toFun := fun z => -U.toPotential.configurationDifferential (D.time z) (D.configuration z)
  regular := (U.conservativeForce_regular D).of_le (by simp)

/-- The total derivative along a position–velocity state. -/
def totalDerivative (D : EvolutionDomain Q) (z : D.Point) : ℝ :=
  U.toPotential.timeDerivative (D.time z) (D.configuration z) +
    U.toPotential.configurationDifferential (D.time z) (D.configuration z) (D.velocity z)

theorem totalDerivative_smooth (D : EvolutionDomain Q) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) ∞ (U.totalDerivative D) := by
  have ht : ContMDiff Q.evolutionModel (𝓘(ℝ, ℝ)).tangent ∞
      (fun z : D.Point => (⟨D.time z, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    by
      have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ)).tangent ∞
          (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
        convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm
          (I := 𝓘(ℝ, ℝ)) (n := ∞)) using 1
        exact modelWithCornersSelf_prod
      exact hm.comp (D.time_smooth.prodMk_space contMDiff_const)
  have hv : ContMDiff Q.evolutionModel Q.model.tangent ∞
      (fun z : D.Point => (⟨D.configuration z, D.velocity z⟩ : Q.KinematicState)) :=
    contMDiff_snd.comp contMDiff_subtype_val
  have hV : ContMDiff Q.evolutionModel (𝓘(ℝ, ℝ).prod Q.model).tangent ∞
      (fun z : D.Point => (⟨(D.time z, D.configuration z), (1, D.velocity z)⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod Q.model) (ℝ × Q.Carrier))) :=
    contMDiff_equivTangentBundleProd_symm.comp (ht.prodMk hv)
  have hU := U.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
  have h := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp (hU.comp hV)
  convert! h using 1
  funext z
  change U.toPotential.timeDerivative (D.time z) (D.configuration z) +
    U.toPotential.configurationDifferential (D.time z) (D.configuration z) (D.velocity z) = _
  unfold Potential.timeDerivative Potential.configurationDifferential
  change mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U
      (D.time z, D.configuration z) (1, 0) +
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U
      (D.time z, D.configuration z) (0, D.velocity z) =
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U
      (D.time z, D.configuration z) (1, D.velocity z)
  rw [← map_add]
  congr 1
  change ((1 : ℝ) + 0, (0 : Q.Velocity (D.configuration z)) + D.velocity z) = (1, D.velocity z)
  simp only [add_zero, zero_add]

/-- The ordinary chain rule along a curve gives the total time derivative. -/
theorem curve_hasDerivAt {f : ℝ → Q.Carrier} {t : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) Q.model f t) :
    HasDerivAt (fun s => U (s, f s))
      (U.toPotential.timeDerivative t (f t) +
        U.toPotential.configurationDifferential t (f t)
          (mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ))) t := by
  have hU := U.contMDiff.mdifferentiable (by simp) (t, f t)
  have hp := (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := t)).prodMk hf
  have hchain := mfderiv_comp_apply t hU hp (1 : ℝ)
  rw [mfderiv_prodMk mdifferentiableAt_id hf, mfderiv_id] at hchain
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => U (s, f s)) t (1 : ℝ) =
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (t, f t)
      (1, mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ)) at hchain
  convert! (hU.comp t hp).differentiableAt.hasDerivAt using 1
  change _ = fderiv ℝ (fun s => U (s, f s)) t (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hchain
  apply Eq.trans _ hchain.symm
  change mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (t, f t) (1, 0) +
    mfderiv (𝓘(ℝ, ℝ).prod Q.model) 𝓘(ℝ, ℝ) U (t, f t)
      (0, mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ)) = _
  rw [show ((1 : ℝ), mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ)) =
    (1, 0) + (0, mfderiv 𝓘(ℝ, ℝ) Q.model f t (1 : ℝ)) by simp, map_add]

end SmoothPotential

namespace MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- Fundamental theorem of Riemannian geometry for the paper's actual smooth connections. -/
theorem exists_leviCivita : ∃ conn : ReferenceConnection Q, conn.IsMetricCompatible g := by
  exact ⟨g.koszulConnection, g.koszulConnection_compatible⟩

def leviCivita : ReferenceConnection Q := g.exists_leviCivita.choose

theorem leviCivita_compatible : g.leviCivita.IsMetricCompatible g :=
  g.exists_leviCivita.choose_spec

/-- Uniqueness is tensorial: mathlib leaves values on nondifferentiable
sections unconstrained, so literal equality of those total functions is too strong. -/
theorem leviCivita_unique (conn : ReferenceConnection Q) (hc : conn.IsMetricCompatible g) :
    g.leviCivita.AgreeOn conn Set.univ := by
  intro q _
  exact g.leviCivita.difference_eq_zero_of_metric_compatible conn g g.leviCivita_compatible hc q

/-- Kinetic energy minus a supplied smooth potential. -/
def naturalLagrangian (U : SmoothPotential Q) (D : EvolutionDomain Q) : Lagrangian D :=
  ⟨fun z => g.kineticEnergy D z - U.onStates D z,
    g.kineticEnergy_smooth.sub (U.onStates_smooth D)⟩

/-- The differential of the kinetic quadratic form is index lowering by the mass metric. -/
theorem kineticFiber_hasFDerivAt (q : Q.Carrier) (v : Q.Velocity q) :
    HasFDerivAt (fun w : Q.Velocity q => (1 / 2 : ℝ) * g.form q w w) (g.flat q v) v := by
  let : NormedAddCommGroup (Q.Velocity q) := inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity q) := inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  have h := ((g.form q).hasFDerivAt_of_bilinear (hasFDerivAt_id v)
    (hasFDerivAt_id v)).const_mul (1 / 2 : ℝ)
  convert! h using 1
  ext w
  change g.form q v w = (1 / 2 : ℝ) * (g.form q v w + g.form q w v)
  rw [g.symmetric q w v]
  ring

/-- On a neighborhood of an admitted velocity, the natural Lagrangian is its quadratic formula. -/
theorem natural_fiber_eventually_eq (U : SmoothPotential Q) (D : EvolutionDomain Q) (z : D.Point) :
    (g.naturalLagrangian U D).fiberFunction (D.time z) (D.configuration z) =ᶠ[nhds (D.velocity z)]
      (fun v => (1 / 2 : ℝ) * g.form (D.configuration z) v v - U (D.time z, D.configuration z)) := by
  filter_upwards [D.eventually_state_mem z] with v hv
  unfold Lagrangian.fiberFunction Lagrangian.extend
  rw [dite_eq_left hv]
  rfl

theorem natural_momentum (U : SmoothPotential Q) (D : EvolutionDomain Q) (z : D.Point) :
    (g.naturalLagrangian U D).momentum z = g.flat (D.configuration z) (D.velocity z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  unfold Lagrangian.momentum
  rw [(g.natural_fiber_eventually_eq U D z).fderiv_eq]
  rw [fderiv_sub_const]
  exact (g.kineticFiber_hasFDerivAt (D.configuration z) (D.velocity z)).fderiv

theorem natural_velocityHessian (U : SmoothPotential Q) (D : EvolutionDomain Q) (z : D.Point) :
    (g.naturalLagrangian U D).velocityHessian z = g.form (D.configuration z) := by
  let : NormedAddCommGroup (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedAddCommGroup Q.ModelSpace)
  let : NormedSpace ℝ (Q.Velocity (D.configuration z)) :=
    inferInstanceAs (NormedSpace ℝ Q.ModelSpace)
  unfold Lagrangian.velocityHessian
  rw [(g.natural_fiber_eventually_eq U D z).fderiv.fderiv_eq]
  have hd : fderiv ℝ (fun v : Q.Velocity (D.configuration z) =>
      (1 / 2 : ℝ) * g.form (D.configuration z) v v - U (D.time z, D.configuration z)) =
      g.flat (D.configuration z) := by
    funext v
    rw [fderiv_sub_const]
    exact (g.kineticFiber_hasFDerivAt (D.configuration z) v).fderiv
  rw [hd]
  exact (g.form (D.configuration z)).fderiv

theorem natural_regular (U : SmoothPotential Q) (D : EvolutionDomain Q) :
    (g.naturalLagrangian U D).IsRegular := by
  intro z
  rw [g.natural_velocityHessian]
  exact g.flat_bijective _

end MassMetric

end AOCM
