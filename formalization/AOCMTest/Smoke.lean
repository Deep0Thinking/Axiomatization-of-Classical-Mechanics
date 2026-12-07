/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM

/-!
# Public-interface smoke checks

These examples exercise manifold, universe, motion and force interfaces.
The separate `AOCMChecks` target audits the whole library's trust dependencies.
-/

@[expose] public section

open scoped Manifold ContDiff Topology
open AOCM

noncomputable section

example (Q : ConfigurationManifold) (t : ℝ) (q : Q.Carrier) (v_q : Q.Velocity q) :
    Q.EvolutionSpace := Q.state t q v_q

example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (Γ : SecondOrderField D)
    (z : D.Point) : TangentSpace Q.evolutionModel z := Γ.toFun z

example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (Γ : SecondOrderField D)
    (z : D.Point) : mfderiv Q.evolutionModel Q.model D.configuration z (Γ.toFun z) =
      D.velocity z := Γ.configuration_component z

example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (I : TimeInterval)
    (γ : AdmissibleHistory D I) : ContMDiff 𝓘(ℝ, ℝ) Q.evolutionModel 1 γ.stateHistory :=
  γ.stateHistory_contMDiff

example : Examples.circle.Carrier := (1 : Circle)

example (t : TimeInterval.all.Point) :
    (Examples.stationaryHistory Examples.circle TimeInterval.all (1 : Circle)).history.velocity t
      = 0 := Examples.stationaryHistory_velocity _ _ _ _

example (frequency : ℝ) : ContDiff ℝ 1 (Coordinates.field (Examples.oscillatorAcceleration frequency)) :=
  Coordinates.field_contDiff ((Examples.oscillatorAcceleration_smooth frequency).of_le (by simp))

-- The new results apply to arbitrary configuration manifolds and open time intervals.
example (M : MechanicalModel) (I : TimeInterval) (η : NormalizedIntegralCurve M I) :
    ∃! γ : Motion M I, γ.admissibleHistory.stateHistory = η.curve :=
  existsUnique_motion_of_normalizedIntegralCurve η

example (M : MechanicalModel) (z₀ : M.domain.Point) :
    ∃! p : (I : TimeInterval) × Motion M I, p.2.HasInitialState z₀ ∧ p.2.IsMaximal :=
  existsUnique_maximal_motion M z₀

-- Check that the bundled model preserves the configuration manifold's universe.
example (Q : ConfigurationManifold.{1}) (D : EvolutionDomain Q) (Γ : SecondOrderField D) :
    ∃ (I : TimeInterval) (γ : Motion (MechanicalModel.mk Q D Γ) I),
      γ.HasInitialState (Classical.choice (inferInstance : Nonempty D.Point)) :=
  exists_motion_through (MechanicalModel.mk Q D Γ) _

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} (Γ₁ Γ₂ : SecondOrderField D)
    (h : ∀ (I : TimeInterval) (γ : AdmissibleHistory D I), γ.IsMotion Γ₁ ↔ γ.IsMotion Γ₂) :
    Γ₁ = Γ₂ := (SecondOrderField.eq_iff_same_motions Γ₁ Γ₂).mpr h

-- Exact finite-endpoint statement, on the admitted state manifold rather than just Q.
example (M : MechanicalModel) (I : TimeInterval) (γ : Motion M I) (hmax : γ.IsMaximal)
    (hI : BddAbove (I.openSet : Set ℝ)) (K : Set M.domain.Point) (hK : IsCompact K) :
    ¬ ∃ c < sSup (I.openSet : Set ℝ), ∀ t : I.Point, c < t.val →
      γ.admissibleHistory.stateHistory t ∈ K :=
  γ.not_remain_compact_near_sup hmax hI hK

example (I : TimeInterval) (ξ : IntervalCoordinates.History I ℝ) :
    (∀ t, IntervalCoordinates.acceleration ξ t = 0) ↔
      ∀ t, IntervalCoordinates.acceleration (IntervalCoordinates.expHistory ξ) t =
        (IntervalCoordinates.velocity (IntervalCoordinates.expHistory ξ) t) ^ 2 / Real.exp (ξ t) :=
  IntervalCoordinates.exponential_free_iff ξ

example (M : MechanicalModel) (hM : M.IsComplete) (z₀ : M.domain.Point) :
    ∃ γ : Motion M TimeInterval.all, γ.HasInitialState z₀ :=
  M.isComplete_iff_global_motions.mp hM z₀

-- The chart construction applies to the circle's genuine manifold structure.
example : ConfigurationChart Examples.circle := ConfigurationChart.centeredAt (1 : Circle)

example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (φ : ConfigurationChart Q)
    (z : D.Point) (hz : D.configuration z ∈ φ.chart.source) :
    Function.Injective (mfderiv Q.evolutionModel 𝓘(ℝ, Coordinates.State Q.ModelSpace)
      (φ.stateChart D) z) := φ.stateChart_derivative_injective D z hz

-- C¹ acceleration is unique on exactly the coordinate image, with no extension required.
example (Q : ConfigurationManifold) (D : EvolutionDomain Q) (φ : ConfigurationChart Q)
    (Γ : SecondOrderField D) :
    ∃! a : ContMDiffMap 𝓘(ℝ, Coordinates.State Q.ModelSpace) 𝓘(ℝ, Q.ModelSpace)
        (φ.coordinateDomain (D := D)) Q.ModelSpace 1,
      ∀ (z : D.Point) (hz : D.configuration z ∈ φ.chart.source),
        φ.stateDerivative z (Γ.toFun z) =
          (1, ((φ.stateChart D z).2.2, a (φ.coordinateState z hz))) :=
  φ.existsUnique_acceleration Γ

-- Check the full motion equivalence on a non-Euclidean configuration manifold.
example (D : EvolutionDomain Examples.circle) (Γ : SecondOrderField D)
    (I : TimeInterval) (γ : AdmissibleHistory D I) (φ : ConfigurationChart Examples.circle)
    (hγ : ∀ t, γ.history t ∈ φ.chart.source) :
    γ.IsMotion Γ ↔ ∀ t : I.Point,
      IntervalCoordinates.acceleration (φ.coordinateHistory γ hγ) t =
        φ.acceleration Γ (φ.coordinateState (γ.stateHistory t) (hγ t)) :=
  φ.isMotion_iff_coordinate_equation Γ γ hγ

-- Coordinate accelerations construct model fields, including dimension zero.
example (n : ℕ) : MechanicalModel := Cartesian.model n (fun _ => 0) contDiff_const

example : Blowup.motion.HasInitialState Blowup.initialState := Blowup.motion_initialState

example : Blowup.motion.IsMaximal := Blowup.motion_maximal

example : (MaximalMotion.interval Blowup.model Blowup.initialState).openSet =
    Blowup.interval.openSet := Blowup.maximal_interval

example : ¬ Blowup.model.IsComplete := Blowup.not_complete

-- This existential has no assumed model, field, motion or nonextension premise.
example : ∃ M : MechanicalModel.{0}, M.domain.openSet = ⊤ ∧
    ContMDiff M.configuration.evolutionModel M.configuration.evolutionModel.tangent ∞
      (fun z => (⟨z, M.law.toFun z⟩ : TangentBundle M.configuration.evolutionModel M.domain.Point)) ∧
    ¬ M.IsComplete := Blowup.exists_smooth_incomplete_model

-- Covariance uses the actual first and second derivatives of the chart transition.
example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (φ ψ : ConfigurationChart Q) (Γ : SecondOrderField D) (z : D.Point)
    (hφ : D.configuration z ∈ φ.chart.source) (hψ : D.configuration z ∈ ψ.chart.source) :
    ψ.acceleration Γ (ψ.coordinateState z hψ) =
      fderiv ℝ (φ.transition ψ) (φ.chart (D.configuration z))
        (φ.acceleration Γ (φ.coordinateState z hφ)) +
      fderiv ℝ (fderiv ℝ (φ.transition ψ)) (φ.chart (D.configuration z))
        (φ.stateChart D z).2.2 (φ.stateChart D z).2.2 :=
  φ.acceleration_transform ψ Γ z hφ hψ

example {Q : ConfigurationManifold} {D : EvolutionDomain Q}
    (A : CoordinateLawCover D) (hA : A.Compatible) :
    ∃! Γ : SecondOrderField D, ∀ i, (A.chart i).acceleration Γ = A.acceleration i :=
  A.existsUnique_law hA

-- The atlas construction and round trip work for genuine non-Euclidean configurations.
example (D : EvolutionDomain Examples.circle) (Γ : SecondOrderField D) :
    (CoordinateLawCover.ofLaw Γ).law (CoordinateLawCover.ofLaw_compatible Γ) = Γ :=
  CoordinateLawCover.ofLaw_reconstruct Γ

-- Also check reconstruction of a concrete, already constructed mechanical law.
example : (CoordinateLawCover.ofLaw Blowup.model.law).law
    (CoordinateLawCover.ofLaw_compatible Blowup.model.law) = Blowup.model.law :=
  CoordinateLawCover.ofLaw_reconstruct Blowup.model.law

-- The metric is additional data on the actual tangent bundle; its inverse is proved.
example (Q : ConfigurationManifold) (g : MassMetric Q) (q : Q.Carrier) (f : Q.Covector q) :
    g.flat q (g.sharp q f) = f := g.flat_sharp q f

example (g : MassMetric Examples.circle) (q : Circle) (v : Examples.circle.Velocity q) :
    g.sharp q (g.flat q v) = v := g.sharp_flat q v

example (Q : ConfigurationManifold) (conn conn' : ReferenceConnection Q)
    (q : Q.Carrier) (u v : Q.Velocity q) :
    conn.difference conn' q u v = conn.difference conn' q v u :=
  conn.difference_symmetric conn' q u v

-- Actual zero laws exist on arbitrary domains, including the circle and dimension zero.
example (D : EvolutionDomain Examples.circle) : GeneralizedForceLaw D :=
  GeneralizedForceLaw.zero D

example : GeneralizedForceLaw (Examples.fullDomain (Examples.cartesian 0)) :=
  GeneralizedForceLaw.zero _

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} {I : TimeInterval}
    (F : GeneralizedForceLaw D) (γ : AdmissibleHistory D I) : ForceHistory γ.history :=
  F.alongHistory γ

-- The model also preserves the universe of the configuration manifold.
example (Q : ConfigurationManifold.{1}) (D : EvolutionDomain Q) (g : MassMetric Q)
    (conn : ReferenceConnection Q) (F : GeneralizedForceLaw D) : NewtonianModel.{1} :=
  ⟨Q, D, g, conn, F⟩

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} (g : MassMetric Q) (z : D.Point) :
    g.kineticEnergy D z = 0 ↔ D.velocity z = 0 := g.kineticEnergy_eq_zero_iff z

example {Q : ConfigurationManifold} {D : EvolutionDomain Q} (F : GeneralizedForceLaw D) :
    ContMDiff Q.evolutionModel 𝓘(ℝ, ℝ) 1 F.power := F.power_contMDiff

-- The coefficients belong to the supplied connection in an actual local tangent frame.
example {Q : ConfigurationManifold} (conn : ReferenceConnection Q)
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin Q.dim) ℝ Q.ModelSpace) (i j k : Fin Q.dim) :
    ContMDiffOn Q.model 𝓘(ℝ, ℝ) ∞ (conn.coefficient e b i j k) e.baseSet :=
  conn.coefficient_smooth e b i j k

-- Restriction is smooth as a map into the real tangent bundle, not a product replacement.
example {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {I : TimeInterval}
    (γ : ConfigurationHistory Q I) (Y : VectorField Q)
    (hY : ContMDiff Q.model Q.model.tangent ∞
      (fun q => (⟨q, Y q⟩ : Q.KinematicState))) :
    ContMDiff 𝓘(ℝ, ℝ) Q.model.tangent 1
      (fun t => (⟨γ t, conn.cov Y (γ t) (γ.velocity t)⟩ : Q.KinematicState)) :=
  conn.restriction_contMDiff γ Y hY

-- Extension independence on the circle needs neither an injective history nor nonzero velocity.
example (conn : ReferenceConnection Examples.circle) {I : TimeInterval}
    (γ : ConfigurationHistory Examples.circle I) (Y Z : VectorField Examples.circle) (t : I.Point)
    (hY : MDifferentiableAt Examples.circle.model Examples.circle.model.tangent
      (fun q => (⟨q, Y q⟩ : Examples.circle.KinematicState)) (γ t))
    (hZ : MDifferentiableAt Examples.circle.model Examples.circle.model.tangent
      (fun q => (⟨q, Z q⟩ : Examples.circle.KinematicState)) (γ t))
    (h : ∀ᶠ s in 𝓝 t, Y (γ s) = Z (γ s)) :
    conn.cov Y (γ t) (γ.velocity t) = conn.cov Z (γ t) (γ.velocity t) :=
  conn.cov_eq_of_agree_alongHistory γ Y Z t hY hZ h

-- The derivative of a restricted ambient field vanishes along a stationary history.
example (Q : ConfigurationManifold) (conn : ReferenceConnection Q) (I : TimeInterval)
    (q : Q.Carrier) (Y : VectorField Q) (t : I.Point) :
    conn.cov Y q ((Examples.stationaryHistory Q I q).history.velocity t) = 0 := by
  rw [Examples.stationaryHistory_velocity]
  exact (conn.cov Y q).map_zero

-- Covariant acceleration has the correct dependent fiber and is continuous on the circle.
example (conn : ReferenceConnection Examples.circle) {I : TimeInterval}
    (γ : ConfigurationHistory Examples.circle I) (t : I.Point) : Examples.circle.Velocity (γ t) :=
  conn.acceleration γ t

example (conn : ReferenceConnection Examples.circle) {I : TimeInterval}
    (γ : ConfigurationHistory Examples.circle I) :
    Continuous (fun t => (⟨γ t, conn.acceleration γ t⟩ : Examples.circle.KinematicState)) :=
  conn.acceleration_continuous γ

-- The intrinsic operation can be evaluated in any supplied compatible tangent frame.
example {Q : ConfigurationManifold} (conn : ReferenceConnection Q) {I : TimeInterval}
    {γ : ConfigurationHistory Q I} (W : C1HistoryField γ)
    (e : TangentTrivialization Q) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin Q.dim) ℝ Q.ModelSpace) (t : I.Point) (ht : γ t ∈ e.baseSet) :
    conn.along W t = conn.localAlong e b W.toFun t := conn.along_eq_local e b W t ht

-- A genuinely time-varying tangent family can have nonzero derivative at a fixed base point.
example (conn : ReferenceConnection Examples.circle) (I : TimeInterval)
    (q : Circle) (v : Examples.circle.Velocity q) (t : I.Point) :
    conn.along (Examples.scaledStationaryField Examples.circle I q v) t = v :=
  Examples.scaledStationaryField_along Examples.circle I q conn v t

-- Chart coefficients are derived and smooth on the coordinate domain, also on the circle.
example (φ : ConfigurationChart Examples.circle) (conn : ReferenceConnection Examples.circle)
    (i j k : Fin Examples.circle.dim) :
    ContMDiffOn 𝓘(ℝ, Examples.circle.ModelSpace) 𝓘(ℝ, ℝ) ∞
      (φ.connectionCoefficient conn i j k) φ.chart.target :=
  φ.connectionCoefficient_smooth conn i j k

-- At a turning point the quadratic connection term vanishes; no nonzero-velocity premise.
set_option backward.isDefEq.respectTransparency false in
example (φ : ConfigurationChart Examples.circle) (conn : ReferenceConnection Examples.circle)
    {I : TimeInterval} (γ : ConfigurationHistory Examples.circle I)
    (hγ : ∀ t, γ t ∈ φ.chart.source) (t : I.Point) (hv : γ.velocity t = 0)
    (k : Fin Examples.circle.dim) :
    (show Examples.circle.ModelSpace from
      mfderiv Examples.circle.model 𝓘(ℝ, Examples.circle.ModelSpace) φ.chart (γ t)
        (conn.acceleration γ t)) k =
      IntervalCoordinates.acceleration (γ.inCoordinates φ.chart φ.smooth_two hγ) t k := by
  have hv' : IntervalCoordinates.velocity (γ.inCoordinates φ.chart φ.smooth_two hγ) t = 0 := by
    rw [γ.inCoordinates_velocity, hv, map_zero]
  rw [φ.history_acceleration_components γ hγ conn t k, hv']
  simp

-- The state-dependent acceleration remains a C¹ family on a non-Euclidean manifold.
example (D : EvolutionDomain Examples.circle) (Γ : SecondOrderField D)
    (conn : ReferenceConnection Examples.circle) :
    ContMDiff Examples.circle.evolutionModel Examples.circle.model.tangent 1
      (fun z => (⟨D.configuration z, conn.lawAcceleration Γ z⟩ : Examples.circle.KinematicState)) :=
  conn.lawAcceleration_contMDiff Γ

-- Restriction also works on the constructed incomplete model, without assuming global motion.
example (conn : ReferenceConnection Blowup.model.configuration) (t : Blowup.interval.Point) :
    conn.lawAcceleration Blowup.model.law (Blowup.motion.admissibleHistory.stateHistory t) =
      conn.acceleration Blowup.motion.admissibleHistory.history t :=
  conn.lawAcceleration_on_motion Blowup.model.law Blowup.motion.admissibleHistory
    Blowup.motion.equation t

-- The associated force has the correct cotangent fiber and proved regularity.
example (D : EvolutionDomain Examples.circle) (g : MassMetric Examples.circle)
    (conn : ReferenceConnection Examples.circle) (Γ : SecondOrderField D) : GeneralizedForceLaw D :=
  g.associatedForce conn Γ

-- The model construction preserves the supplied manifold's universe and admitted domain.
example (P : NewtonianModel.{1}) : MechanicalModel.{1} := P.model

example (P : NewtonianModel) : P.model.domain = P.domain := rfl

-- Converting to force and back recovers the existing incomplete model's law.
example (g : MassMetric Blowup.model.configuration) (conn : ReferenceConnection Blowup.model.configuration) :
    g.lawOfForce conn (g.associatedForce conn Blowup.model.law) = Blowup.model.law :=
  g.lawOfForce_associatedForce conn Blowup.model.law

-- On the circle, zero prescribed force means zero covariant acceleration, including the converse.
example (D : EvolutionDomain Examples.circle) (g : MassMetric Examples.circle)
    (conn : ReferenceConnection Examples.circle) {I : TimeInterval} (γ : AdmissibleHistory D I) :
    γ.IsMotion (g.lawOfForce conn (GeneralizedForceLaw.zero D)) ↔
      ∀ t : I.Point, conn.acceleration γ.history t = 0 := by
  rw [g.isMotion_iff_Newton]
  apply forall_congr'
  intro t
  change g.flat (γ.history t) (conn.acceleration γ.history t) = 0 ↔ conn.acceleration γ.history t = 0
  constructor
  · intro h
    apply g.flat_injective (γ.history t)
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

