/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Hamiltonian.Observables

/-!
# Symplectic preservation by local Hamiltonian evolution

The actual pullback of the canonical form has zero time derivative. Local
input and output charts reduce this to symmetric second derivatives; the
initial identity and the connected time interval then give preservation.
The supplied evolution may be time dependent and need not be complete.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace AOCM
section PullbackRate
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiating a fixed directional derivative evaluates the actual second derivative. -/
theorem fderiv_directional_apply {f : E → V} {x : E} (hf : ContDiffAt ℝ 2 f x) (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ f y a) x b = fderiv ℝ (fderiv ℝ f) x b a := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hc := ((ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp x hd).fderiv
  exact congrArg (fun D => D b) hc

/-- The derivative of a constant bilinear pairing of tangent images is the sum of its two variations. -/
theorem fderiv_pair_directional (θ : V →L[ℝ] V →L[ℝ] ℝ)
    {f : E → V} {x : E} (hf : ContDiffAt ℝ 2 f x) (u v w : E) :
    fderiv ℝ (fun y => θ (fderiv ℝ f y u) (fderiv ℝ f y v)) x w =
      θ (fderiv ℝ (fderiv ℝ f) x w u) (fderiv ℝ f x v) +
        θ (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x w v) := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have ha (a : E) := (ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp x hd
  have hc := ((θ.hasFDerivAt.comp x (ha u)).clm_apply (ha v)).fderiv
  change fderiv ℝ (fun y => θ (fderiv ℝ f y u) (fderiv ℝ f y v)) x = _ at hc
  rw [hc]
  exact add_comm _ _

/-- A local Hamiltonian pairing identity forces zero variation of the pulled-back alternating form. -/
theorem alternating_pullback_rate_zero (θ : V →L[ℝ] V →L[ℝ] ℝ)
    (hθ : ∀ a b, θ a b = -θ b a)
    {f : E → V} {h : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (e u v : E)
    (hu : (fun y => θ (fderiv ℝ f y e) (fderiv ℝ f y u)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ h y u))
    (hv : (fun y => θ (fderiv ℝ f y e) (fderiv ℝ f y v)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ h y v)) :
    fderiv ℝ (fun y => θ (fderiv ℝ f y u) (fderiv ℝ f y v)) x e = 0 := by
  have du := congrArg (fun D : E →L[ℝ] ℝ => D v) (hu.fderiv_eq (𝕜 := ℝ))
  have dv := congrArg (fun D : E →L[ℝ] ℝ => D u) (hv.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_pair_directional θ hf, fderiv_directional_apply hh] at du dv
  rw [(hf.isSymmSndFDerivAt (by simp)).eq v e,
    (hf.isSymmSndFDerivAt (by simp)).eq v u] at du
  rw [(hf.isSymmSndFDerivAt (by simp)).eq u e] at dv
  have hsym := (hh.isSymmSndFDerivAt (by simp)).eq v u
  rw [fderiv_pair_directional θ hf, hθ (fderiv ℝ f x u)]
  linarith only [du, dv, hsym]
end PullbackRate

namespace ConfigurationManifold
variable (Q : ConfigurationManifold)

/-- An extended chart on an open phase domain is an open partial homeomorphism because the model has no boundary. -/
def phaseChart (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O) : OpenPartialHomeomorph O Q.PhaseModelSpace where
  toPartialEquiv := extChartAt Q.cotangentModel ζ
  open_source := isOpen_extChartAt_source ζ
  open_target := isOpen_extChartAt_target ζ
  continuousOn_toFun := continuousOn_extChartAt ζ
  continuousOn_invFun := continuousOn_extChartAt_symm ζ

/-- The center belongs to its extended phase chart. -/
theorem phaseChart_mem_source (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O) :
    ζ ∈ (Q.phaseChart O ζ).source := mem_extChartAt_source ζ

/-- The inverse phase chart is smooth on its open target. -/
theorem phaseChart_symm_contMDiffAt (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O)
    {y : Q.PhaseModelSpace} (hy : y ∈ (Q.phaseChart O ζ).target) :
    ContMDiffAt 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel ∞ (Q.phaseChart O ζ).symm y :=
  (contMDiffOn_extChartAt_symm ζ y hy).contMDiffAt ((Q.phaseChart O ζ).open_target.mem_nhds hy)

/-- The phase chart is smooth on its source. -/
theorem phaseChart_contMDiffAt (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O)
    {η : O} (hη : η ∈ (Q.phaseChart O ζ).source) :
    ContMDiffAt Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) ∞ (Q.phaseChart O ζ) η := by
  apply contMDiffAt_extChartAt'
  change η ∈ (extChartAt Q.cotangentModel ζ).source at hη
  rwa [extChartAt_source] at hη

/-- The phase chart and its inverse have inverse tangent derivatives. -/
theorem phaseChart_mdifferentiable (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O) :
    (Q.phaseChart O ζ).MDifferentiable Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) :=
  ⟨fun η hη => (Q.phaseChart_contMDiffAt O ζ hη).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
    fun y hy => (Q.phaseChart_symm_contMDiffAt O ζ hy).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩

/-- The centered input coordinates identify the actual tangent vector with its model representative. -/
theorem phaseChart_symm_mfderiv_self (O : TopologicalSpace.Opens Q.PhaseSpace) (ζ : O) :
    mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel (Q.phaseChart O ζ).symm
      (Q.phaseChart O ζ ζ) = ContinuousLinearMap.id ℝ Q.PhaseModelSpace := by
  have h := (Q.phaseChart_mdifferentiable O ζ).symm_comp_deriv (Q.phaseChart_mem_source O ζ)
  have hd : mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) (Q.phaseChart O ζ) ζ =
      ContinuousLinearMap.id ℝ Q.PhaseModelSpace := mfderiv_extChartAt_self
  rw [hd] at h
  convert! h using 1
end ConfigurationManifold

namespace TimeInterval
/-- The total extension of the identity returns an admitted time and is locally the inverse inclusion. -/
def retract (J : TimeInterval) : ℝ → J.Point := J.extend id

@[simp] theorem retract_coe (J : TimeInterval) (t : J.Point) : J.retract t.val = t := J.extend_apply id t

theorem retract_contMDiffAt (J : TimeInterval) (t : J.Point) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ J.retract t.val :=
  (J.contMDiffAt_extend_iff id t).mpr contMDiffAt_id

theorem retract_mfderiv (J : TimeInterval) (t : J.Point) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) J.retract t.val = ContinuousLinearMap.id ℝ ℝ := by
  rw [retract, J.mfderiv_extend id t contMDiffAt_id, mfderiv_id]
  rfl
end TimeInterval
namespace Canonical
variable (Q : ConfigurationManifold)

/-- The constant canonical alternating form on the cotangent chart model. -/
def modelForm : Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ :=
  let π : Q.PhaseModelSpace →L[ℝ] Q.ModelSpace := ContinuousLinearMap.fst ℝ _ _
  let p : Q.PhaseModelSpace →L[ℝ] Q.CotangentModelSpace := ContinuousLinearMap.snd ℝ _ _
  let B : Q.PhaseModelSpace →L[ℝ] Q.PhaseModelSpace →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun z => (p z).comp π
          map_add' := by intros; simp only [map_add, ContinuousLinearMap.add_comp]
          map_smul' := by
            intros; simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp] }
      cont := p.continuous.clm_comp_const π }
  negativeAlternation B (ContinuousLinearMap.id ℝ Q.PhaseModelSpace)

theorem modelForm_apply (a b : Q.PhaseModelSpace) : modelForm Q a b = b.2 a.1 - a.2 b.1 := by
  change -(a.2 b.1 - b.2 a.1) = b.2 a.1 - a.2 b.1
  ring

theorem modelForm_alternating (a b : Q.PhaseModelSpace) : modelForm Q a b = -modelForm Q b a := by
  simp only [modelForm_apply]
  ring
end Canonical

namespace Hamiltonian.LocalEvolution
variable {Q : ConfigurationManifold} {Ω : PhaseDomain Q} {H : Hamiltonian Ω}
  {J : TimeInterval} {s : J.Point} {O : TopologicalSpace.Opens Q.PhaseSpace}
  (Φ : H.LocalEvolution J s O)

/-- The actual two-form pulled back by an evolution slice, evaluated on fixed input tangent vectors. -/
def pullbackValue (ζ : O) (v w : TangentSpace Q.cotangentModel ζ) (t : J.Point) : ℝ :=
  Canonical.form Q (Φ.toFun (t, ζ))
    (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ v)
    (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ w)

/-- Smooth real parameters for the original evolution, using a centered chart only on its input. -/
def inParameters (ζ₀ : O) (y : ℝ × Q.PhaseModelSpace) : Q.PhaseSpace :=
  Φ.toFun (J.retract y.1, (Q.phaseChart O ζ₀).symm y.2)

/-- At admitted real times the parameterization uses exactly the original evolution slice. -/
theorem inParameters_apply (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace} (ht : y.1 ∈ J.openSet) :
    Φ.inParameters ζ₀ y = Φ.toFun (⟨y.1, ht⟩, (Q.phaseChart O ζ₀).symm y.2) := by
  unfold inParameters
  rw [J.retract_coe ⟨y.1, ht⟩]

/-- The parameter map is smooth wherever its time and input-chart parameters are admitted. -/
theorem inParameters_contMDiffAt (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target) :
    ContMDiffAt 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel ∞ (Φ.inParameters ζ₀) y := by
  have h₁ := (J.retract_contMDiffAt ⟨y.1, ht⟩).comp y
    ((ContinuousLinearMap.fst ℝ ℝ Q.PhaseModelSpace).contMDiff (n := ∞) y)
  have h₂ := (Q.phaseChart_symm_contMDiffAt O ζ₀ hy).comp y
    ((ContinuousLinearMap.snd ℝ ℝ Q.PhaseModelSpace).contMDiff (n := ∞) y)
  exact (Φ.regular _).comp y (h₁.prodMk h₂)

/-- The full derivative of the input parameterization preserves the real time component. -/
theorem inParameters_mfderiv (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target)
    (r : ℝ) (a : Q.PhaseModelSpace) :
    mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y (r, a) =
      mfderiv (𝓘(ℝ, ℝ).prod Q.cotangentModel) Q.cotangentModel Φ.toFun
        (⟨y.1, ht⟩, (Q.phaseChart O ζ₀).symm y.2)
        (r, mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel (Q.phaseChart O ζ₀).symm y.2 a) := by
  have h₁ := ((J.retract_contMDiffAt ⟨y.1, ht⟩).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    (ContinuousLinearMap.fst ℝ ℝ Q.PhaseModelSpace).hasMFDerivAt
  have h₂ := ((Q.phaseChart_symm_contMDiffAt O ζ₀ hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    (ContinuousLinearMap.snd ℝ ℝ Q.PhaseModelSpace).hasMFDerivAt
  rw [J.retract_mfderiv ⟨y.1, ht⟩] at h₁
  have hc := mfderiv_comp_apply y ((Φ.regular _).mdifferentiableAt (by simp))
    (h₁.prodMk h₂).mdifferentiableAt (r, a)
  rw [(h₁.prodMk h₂).mfderiv] at hc
  change mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y (r, a) =
    mfderiv (𝓘(ℝ, ℝ).prod Q.cotangentModel) Q.cotangentModel Φ.toFun
      (J.retract y.1, (Q.phaseChart O ζ₀).symm y.2)
      (r, mfderiv 𝓘(ℝ, Q.PhaseModelSpace) Q.cotangentModel (Q.phaseChart O ζ₀).symm y.2 a) at hc
  rw [J.retract_coe ⟨y.1, ht⟩] at hc
  exact hc

/-- The full family differential on a time vector is the original Hamiltonian equation. -/
theorem time_mfderiv (t : J.Point) (ζ : O) :
    mfderiv (𝓘(ℝ, ℝ).prod Q.cotangentModel) Q.cotangentModel Φ.toFun (t, ζ) (1, 0) =
      H.field ⟨(t.val, Φ.toFun (t, ζ)), Φ.admitted t ζ⟩ := by
  have hp := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := Q.cotangentModel) ζ t)
  have hc := mfderiv_comp_apply t ((Φ.regular (t, ζ)).mdifferentiableAt (by simp))
    hp.mdifferentiableAt (1 : ℝ)
  rw [hp.mfderiv] at hc
  exact hc.symm.trans (Φ.equation t ζ)

/-- The full family differential on an input-state vector is the derivative of its time slice. -/
theorem state_mfderiv (t : J.Point) (ζ : O) (v : TangentSpace Q.cotangentModel ζ) :
    mfderiv (𝓘(ℝ, ℝ).prod Q.cotangentModel) Q.cotangentModel Φ.toFun (t, ζ) (0, v) =
      mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ v := by
  have hp := (hasMFDerivAt_const (I := Q.cotangentModel) (I' := 𝓘(ℝ, ℝ)) t ζ).prodMk (hasMFDerivAt_id (I := Q.cotangentModel) ζ)
  change HasMFDerivAt Q.cotangentModel (𝓘(ℝ, ℝ).prod Q.cotangentModel) (Prod.mk t : O → J.Point × O) ζ _ at hp
  have hc := mfderiv_comp_apply ζ ((Φ.regular (t, ζ)).mdifferentiableAt (by simp)) hp.mdifferentiableAt v
  rw [hp.mfderiv] at hc
  exact hc.symm

/-- The real parameterization satisfies the actual Hamiltonian equation in the time direction. -/
theorem inParameters_time (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target) :
    mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y (1, 0) =
      H.field ⟨(y.1, Φ.toFun (⟨y.1, ht⟩, (Q.phaseChart O ζ₀).symm y.2)),
        Φ.admitted ⟨y.1, ht⟩ ((Q.phaseChart O ζ₀).symm y.2)⟩ := by
  rw [Φ.inParameters_mfderiv ζ₀ ht hy, map_zero]
  exact Φ.time_mfderiv _ _

/-- At the centered input, spatial parameter derivatives are the original slice derivatives. -/
theorem inParameters_state (ζ₀ : O) (t : J.Point) (v : TangentSpace Q.cotangentModel ζ₀) :
    mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀)
      (t.val, Q.phaseChart O ζ₀ ζ₀) (0, v) =
        mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ₀ v := by
  have hy := (Q.phaseChart O ζ₀).map_source (Q.phaseChart_mem_source O ζ₀)
  rw [Φ.inParameters_mfderiv ζ₀ t.property hy, Q.phaseChart_symm_mfderiv_self,
    (Q.phaseChart O ζ₀).left_inv (Q.phaseChart_mem_source O ζ₀)]
  exact Φ.state_mfderiv t ζ₀ v

/-- The parameterized family remains in the original Hamiltonian domain at admitted times. -/
def parameterState (ζ₀ : O) (y : ℝ × Q.PhaseModelSpace) (ht : y.1 ∈ J.openSet) : Ω.Point :=
  ⟨(y.1, Φ.inParameters ζ₀ y), by
    rw [Φ.inParameters_apply ζ₀ ht]
    exact Φ.admitted ⟨y.1, ht⟩ ((Q.phaseChart O ζ₀).symm y.2)⟩

/-- The original evolution expressed in a chosen output cotangent chart. -/
def inChart (ζ₀ : O) (φ : ConfigurationChart Q) : ℝ × Q.PhaseModelSpace → Q.PhaseModelSpace :=
  φ.cotangentChart ∘ Φ.inParameters ζ₀

/-- The actual Hamiltonian evaluated along the parameterized evolution. -/
def energyInParameters (ζ₀ : O) (y : ℝ × Q.PhaseModelSpace) : ℝ :=
  H.extend (y.1, Φ.inParameters ζ₀ y)

theorem inChart_contDiffAt (ζ₀ : O) (φ : ConfigurationChart Q) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target)
    (hφ : Φ.inParameters ζ₀ y ∈ φ.cotangentChart.source) :
    ContDiffAt ℝ ∞ (Φ.inChart ζ₀ φ) y :=
  ((φ.cotangentChart_contMDiffAt hφ).comp y (Φ.inParameters_contMDiffAt ζ₀ ht hy)).contDiffAt

/-- The coordinate family derivative is the actual tangent map followed by the output chart derivative. -/
theorem inChart_fderiv (ζ₀ : O) (φ : ConfigurationChart Q) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target)
    (hφ : Φ.inParameters ζ₀ y ∈ φ.cotangentChart.source) (a : ℝ × Q.PhaseModelSpace) :
    fderiv ℝ (Φ.inChart ζ₀ φ) y a =
      mfderiv Q.cotangentModel 𝓘(ℝ, Q.PhaseModelSpace) φ.cotangentChart (Φ.inParameters ζ₀ y)
        (mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y a) := by
  have hc := mfderiv_comp_apply y ((φ.cotangentChart_contMDiffAt hφ).mdifferentiableAt (by simp))
    ((Φ.inParameters_contMDiffAt ζ₀ ht hy).mdifferentiableAt (by simp)) a
  simp only [mfderiv_eq_fderiv] at hc
  exact hc

theorem energyInParameters_contDiffAt (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target) :
    ContDiffAt ℝ ∞ (Φ.energyInParameters ζ₀) y := by
  have hp := ((ContinuousLinearMap.fst ℝ ℝ Q.PhaseModelSpace).contMDiff (n := ∞) y).prodMk
    (Φ.inParameters_contMDiffAt ζ₀ ht hy)
  exact ((H.extend_contMDiffAt (Φ.parameterState ζ₀ y ht)).comp_of_eq hp rfl).contDiffAt

/-- Spatial differentiation of the transported Hamiltonian evaluates its phase differential. -/
theorem energyInParameters_fderiv (ζ₀ : O) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target) (a : Q.PhaseModelSpace) :
    fderiv ℝ (Φ.energyInParameters ζ₀) y (0, a) =
      H.phaseDifferential (Φ.parameterState ζ₀ y ht)
        (mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y (0, a)) := by
  have hp := (ContinuousLinearMap.fst ℝ ℝ Q.PhaseModelSpace).hasMFDerivAt.prodMk
    ((Φ.inParameters_contMDiffAt ζ₀ ht hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := mfderiv_comp_apply y
    ((H.extend_contMDiffAt (Φ.parameterState ζ₀ y ht)).mdifferentiableAt (by simp)) hp.mdifferentiableAt (0, a)
  rw [hp.mfderiv] at hc
  simp only [mfderiv_eq_fderiv] at hc
  exact hc.trans (H.phaseDifferential_apply (Φ.parameterState ζ₀ y ht) _).symm

/-- The Hamiltonian equation identifies the time–space pairing with an exact differential on parameter space. -/
theorem hamiltonian_pairing (ζ₀ : O) (φ : ConfigurationChart Q) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target)
    (hφ : Φ.inParameters ζ₀ y ∈ φ.cotangentChart.source) (a : Q.PhaseModelSpace) :
    Canonical.modelForm Q (fderiv ℝ (Φ.inChart ζ₀ φ) y (1, 0))
      (fderiv ℝ (Φ.inChart ζ₀ φ) y (0, a)) = fderiv ℝ (Φ.energyInParameters ζ₀) y (0, a) := by
  have hq : (Φ.inParameters ζ₀ y).proj ∈ φ.chart.source := by
    rwa [φ.cotangentChart_spec.2.1] at hφ
  have htime : mfderiv 𝓘(ℝ, ℝ × Q.PhaseModelSpace) Q.cotangentModel (Φ.inParameters ζ₀) y (1, 0) =
      H.field (Φ.parameterState ζ₀ y ht) := by
    have he : (⟨(y.1, Φ.toFun (⟨y.1, ht⟩, (Q.phaseChart O ζ₀).symm y.2)),
        Φ.admitted ⟨y.1, ht⟩ ((Q.phaseChart O ζ₀).symm y.2)⟩ : Ω.Point) = Φ.parameterState ζ₀ y ht :=
      Subtype.ext (Prod.ext rfl (Φ.inParameters_apply ζ₀ ht).symm)
    exact (Φ.inParameters_time ζ₀ ht hy).trans (congrArg (fun z : Ω.Point => (H.field z : Q.PhaseModelSpace)) he)
  rw [Φ.inChart_fderiv ζ₀ φ ht hy hφ, Φ.inChart_fderiv ζ₀ φ ht hy hφ, Canonical.modelForm_apply]
  rw [← (Canonical.coordinate_form Q φ (Φ.inParameters ζ₀ y) hq _ _).2, htime]
  change Canonical.form Q (Φ.inParameters ζ₀ y)
    (Canonical.sharp Q (Φ.inParameters ζ₀ y) (H.phaseDifferential (Φ.parameterState ζ₀ y ht))) _ = _
  rw [Canonical.form_sharp]
  exact (Φ.energyInParameters_fderiv ζ₀ ht hy a).symm

/-- The derivative of the coordinate pullback of the canonical form vanishes in the time direction. -/
theorem inChart_pairing_rate_zero (ζ₀ : O) (φ : ConfigurationChart Q) {y : ℝ × Q.PhaseModelSpace}
    (ht : y.1 ∈ J.openSet) (hy : y.2 ∈ (Q.phaseChart O ζ₀).target)
    (hφ : Φ.inParameters ζ₀ y ∈ φ.cotangentChart.source) (a b : Q.PhaseModelSpace) :
    fderiv ℝ (fun z => Canonical.modelForm Q
      (fderiv ℝ (Φ.inChart ζ₀ φ) z (0, a)) (fderiv ℝ (Φ.inChart ζ₀ φ) z (0, b))) y (1, 0) = 0 := by
  have hF := (Φ.inChart_contDiffAt ζ₀ φ ht hy hφ).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have hH := (Φ.energyInParameters_contDiffAt ζ₀ ht hy).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have htN := continuousAt_fst.preimage_mem_nhds (J.openSet.isOpen.mem_nhds ht)
  have hyN := continuousAt_snd.preimage_mem_nhds ((Q.phaseChart O ζ₀).open_target.mem_nhds hy)
  have hφN := (Φ.inParameters_contMDiffAt ζ₀ ht hy).continuousAt.preimage_mem_nhds
    (φ.cotangentChart.open_source.mem_nhds hφ)
  have he (c : Q.PhaseModelSpace) : (fun z => Canonical.modelForm Q
      (fderiv ℝ (Φ.inChart ζ₀ φ) z (1, 0)) (fderiv ℝ (Φ.inChart ζ₀ φ) z (0, c))) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (Φ.energyInParameters ζ₀) z (0, c)) := by
    filter_upwards [htN, hyN, hφN] with z htz hyz hφz
    exact Φ.hamiltonian_pairing ζ₀ φ htz hyz hφz c
  exact alternating_pullback_rate_zero (Canonical.modelForm Q) (Canonical.modelForm_alternating Q)
    hF hH (1, 0) (0, a) (0, b) (he a) (he b)

/-- At the initial time the pullback is the original canonical form, by the given initial identity. -/
theorem pullback_initial (ζ : O) (v w : TangentSpace Q.cotangentModel ζ) :
    Φ.pullbackValue ζ v w s = Canonical.form Q ζ.val v w := by
  have he : (fun η : O => Φ.toFun (s, η)) = (Subtype.val : O → Q.PhaseSpace) := funext Φ.initial
  unfold pullbackValue
  rw [he, (hasMFDerivAt_openSubtype_val O ζ).mfderiv, Φ.initial]
  rfl

/-- In every local time chart the actual pulled-back two-form is C¹ with zero time derivative. -/
theorem pullback_regular_rate (ζ : O) (v w : TangentSpace Q.cotangentModel ζ) (t : J.Point) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (Φ.pullbackValue ζ v w) t ∧
      J.scalarDeriv (Φ.pullbackValue ζ v w) t = 0 := by
  classical
  let x₀ := Q.phaseChart O ζ ζ
  let y₀ : ℝ × Q.PhaseModelSpace := (t.val, x₀)
  let φ := ConfigurationChart.centeredAt (Φ.toFun (t, ζ)).proj
  have hy : x₀ ∈ (Q.phaseChart O ζ).target := (Q.phaseChart O ζ).map_source (Q.phaseChart_mem_source O ζ)
  have hp : Φ.inParameters ζ y₀ = Φ.toFun (t, ζ) := by
    rw [Φ.inParameters_apply ζ t.property, (Q.phaseChart O ζ).left_inv (Q.phaseChart_mem_source O ζ)]
  have hφ : Φ.inParameters ζ y₀ ∈ φ.cotangentChart.source := by
    rw [hp, φ.cotangentChart_spec.2.1]
    exact mem_chart_source _ _
  let F := Φ.inChart ζ φ
  let g : ℝ × Q.PhaseModelSpace → ℝ := fun y => Canonical.modelForm Q
    (fderiv ℝ F y (0, v)) (fderiv ℝ F y (0, w))
  let gtime : ℝ → ℝ := fun τ => g (τ, x₀)
  have hF : ContDiffAt ℝ ∞ F y₀ := Φ.inChart_contDiffAt ζ φ t.property hy hφ
  have hD := hF.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hg : ContDiffAt ℝ 1 g y₀ :=
    ((Canonical.modelForm Q).contDiff.contDiffAt.comp y₀ (hD.clm_apply contDiffAt_const)).clm_apply
      (hD.clm_apply contDiffAt_const)
  have hgt : ContDiffAt ℝ 1 gtime t.val :=
    ContDiffAt.comp (g := g) (f := fun τ : ℝ => (τ, x₀)) t.val hg
      (contDiffAt_id.prodMk contDiffAt_const)
  have hinsert : HasFDerivAt (fun τ : ℝ => (τ, x₀))
      (ContinuousLinearMap.inl ℝ ℝ Q.PhaseModelSpace) t.val := by
    convert! (hasFDerivAt_id t.val).prodMk (hasFDerivAt_const x₀ t.val) using 1
  have hgtD := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp t.val hinsert).fderiv
  change fderiv ℝ gtime t.val = _ at hgtD
  have hzero : deriv gtime t.val = 0 := by
    change fderiv ℝ gtime t.val 1 = 0
    rw [hgtD]
    exact Φ.inChart_pairing_rate_zero ζ φ t.property hy hφ v w
  have hψ : ContinuousAt (fun τ : ℝ => Φ.inParameters ζ (τ, x₀)) t.val :=
    (Φ.inParameters_contMDiffAt ζ t.property hy).continuousAt.comp
      (continuousAt_id.prodMk continuousAt_const)
  have hφN := hψ.preimage_mem_nhds (φ.cotangentChart.open_source.mem_nhds hφ)
  have heq : J.extend (Φ.pullbackValue ζ v w) =ᶠ[𝓝 t.val] gtime := by
    filter_upwards [J.openSet.isOpen.mem_nhds t.property, hφN] with τ hτ hφτ
    let t' : J.Point := ⟨τ, hτ⟩
    have hpτ : Φ.inParameters ζ (τ, x₀) = Φ.toFun (t', ζ) := by
      rw [Φ.inParameters_apply ζ hτ, (Q.phaseChart O ζ).left_inv (Q.phaseChart_mem_source O ζ)]
    have hqτ : (Φ.toFun (t', ζ)).proj ∈ φ.chart.source := by
      have hh := hφτ
      change Φ.inParameters ζ (τ, x₀) ∈ φ.cotangentChart.source at hh
      rwa [hpτ, φ.cotangentChart_spec.2.1] at hh
    have fv := Φ.inChart_fderiv ζ φ hτ hy hφτ (0, v)
    have fw := Φ.inChart_fderiv ζ φ hτ hy hφτ (0, w)
    rw [Φ.inParameters_state ζ t' v, hpτ] at fv
    rw [Φ.inParameters_state ζ t' w, hpτ] at fw
    have hext : J.extend (Φ.pullbackValue ζ v w) τ = Φ.pullbackValue ζ v w t' :=
      J.extend_apply (Φ.pullbackValue ζ v w) t'
    rw [hext]
    change Canonical.form Q (Φ.toFun (t', ζ))
      (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t', η)) ζ v)
      (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t', η)) ζ w) =
        Canonical.modelForm Q (fderiv ℝ (Φ.inChart ζ φ) (τ, x₀) (0, v))
          (fderiv ℝ (Φ.inChart ζ φ) (τ, x₀) (0, w))
    rw [fv, fw, Canonical.modelForm_apply]
    exact (Canonical.coordinate_form Q φ (Φ.toFun (t', ζ)) hqτ _ _).2
  have hregExt : ContDiffAt ℝ 1 (J.extend (Φ.pullbackValue ζ v w)) t.val :=
    hgt.congr_of_eventuallyEq heq
  have hreg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (Φ.pullbackValue ζ v w) t :=
    (J.contMDiffAt_extend_iff (Φ.pullbackValue ζ v w) t).mp hregExt.contMDiffAt
  refine ⟨hreg, ?_⟩
  unfold TimeInterval.scalarDeriv
  rw [← J.mfderiv_extend (Φ.pullbackValue ζ v w) t hreg, mfderiv_eq_fderiv]
  exact (congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) (heq.fderiv_eq (𝕜 := ℝ))).trans hzero

/-- Preservation on each interval where the supplied evolution exists. -/
theorem symplectic (t : J.Point) (ζ : O) (v w : TangentSpace Q.cotangentModel ζ) :
    Canonical.form Q (Φ.toFun (t, ζ))
      (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ v)
      (mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ w) =
        Canonical.form Q ζ.val v w := by
  have hc := (TimeInterval.scalarDeriv_zero_iff_constant (Φ.pullbackValue ζ v w)
    (fun τ => (Φ.pullback_regular_rate ζ v w τ).1)).mp
      (fun τ => (Φ.pullback_regular_rate ζ v w τ).2)
  exact (hc t s).trans (Φ.pullback_initial ζ v w)
/-- Derived from preservation of each two-form factor. -/
theorem liouville (t : J.Point) (ζ : O) (v : Fin (2 * Q.dim) → TangentSpace Q.cotangentModel ζ) :
    Canonical.volume Q (Φ.toFun (t, ζ))
      (fun j => mfderiv Q.cotangentModel Q.cotangentModel (fun η => Φ.toFun (t, η)) ζ (v j)) =
        Canonical.volume Q ζ.val v := by
  unfold Canonical.volume Canonical.volumeValue
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact Φ.symplectic t ζ _ _


end Hamiltonian.LocalEvolution

end AOCM
