/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Geometry.Connection.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# The intrinsic Koszul covariant derivative

Tensoriality in the direction and test fields constructs an actual bilinear
map. Index raising gives a covariant derivative, with its additivity and
Leibniz rule proved from the metric differential and Lie-bracket identities.
Its torsion vanishes and it satisfies the metric product rule. Smoothness is
proved separately in KoszulRegularity; no connection is assumed in this construction.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AOCM.MassMetric
variable {Q : ConfigurationManifold} (g : MassMetric Q)

/-- The scalar metric pairing of two tangent vector fields. -/
def pairing (X Y : VectorField Q) : Q.Carrier → ℝ := fun q => g.form q (X q) (Y q)

/-- Metric pairing is linear in the first field. -/
@[simp] theorem pairing_smul_left (f : Q.Carrier → ℝ) (X Y : VectorField Q) :
    g.pairing (f • X) Y = f * g.pairing X Y := by funext q; simp [pairing]
/-- Metric pairing is linear in the second field. -/
@[simp] theorem pairing_smul_right (f : Q.Carrier → ℝ) (X Y : VectorField Q) :
    g.pairing X (f • Y) = f * g.pairing X Y := by funext q; simp [pairing]
/-- Metric pairing distributes over addition in the first field. -/
@[simp] theorem pairing_add_left (X Y Z : VectorField Q) :
    g.pairing (X + Y) Z = g.pairing X Z + g.pairing Y Z := by funext q; simp [pairing]
/-- Metric pairing distributes over addition in the second field. -/
@[simp] theorem pairing_add_right (X Y Z : VectorField Q) :
    g.pairing X (Y + Z) = g.pairing X Y + g.pairing X Z := by funext q; simp [pairing]
/-- Metric pairing is symmetric. -/
theorem pairing_symm (X Y : VectorField Q) : g.pairing X Y = g.pairing Y X := by
  funext q; exact g.symmetric q _ _

/-- Differentiable tangent fields have a differentiable scalar metric pairing. -/
theorem pairing_mdifferentiableAt {X Y : VectorField Q} {q : Q.Carrier}
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
    MDifferentiableAt Q.model 𝓘(ℝ, ℝ) (g.pairing X Y) q := by
  have h := ((g.regular.mdifferentiable (by simp) q).clm_bundle_apply hX).clm_bundle_apply hY
  exact ((mdifferentiableAt_totalSpace Q.model _).mp h).2

/-- The Koszul expression, with direction, differentiated field and test field in that order. -/
def koszul (X Y Z : VectorField Q) (q : Q.Carrier) : ℝ :=
  (1 / 2 : ℝ) * (
    mvfderiv Q.model (g.pairing Y Z) q (X q) +
    mvfderiv Q.model (g.pairing X Z) q (Y q) -
    mvfderiv Q.model (g.pairing X Y) q (Z q) -
    g.form q (X q) (_root_.VectorField.mlieBracket Q.model Y Z q) +
    g.form q (Y q) (_root_.VectorField.mlieBracket Q.model Z X q) +
    g.form q (Z q) (_root_.VectorField.mlieBracket Q.model X Y q))

/-- The Koszul expression is tensorial in the direction field. -/
theorem koszul_tensorial_left (Y Z : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    TensorialAt Q.model Q.ModelSpace (fun X => g.koszul X Y Z q) q where
  smul := by
    intro f X hf hX
    simp only [koszul, pairing_smul_left, Pi.smul_apply',
      _root_.VectorField.mlieBracket_smul_right hf hX,
      _root_.VectorField.mlieBracket_smul_left hf hX,
      mvfderiv_mul hf (g.pairing_mdifferentiableAt hX hZ),
      mvfderiv_mul hf (g.pairing_mdifferentiableAt hX hY),
      map_smul, map_add, smul_apply, add_apply,
      smul_eq_mul]
    simp only [pairing]
    rw [g.symmetric q (Y q) (X q), g.symmetric q (Z q) (X q)]
    ring
  add := by
    intro X W hX hW
    simp only [koszul, pairing_add_left, Pi.add_apply,
      _root_.VectorField.mlieBracket_add_right hX hW,
      _root_.VectorField.mlieBracket_add_left hX hW,
      mvfderiv_add (g.pairing_mdifferentiableAt hX hZ) (g.pairing_mdifferentiableAt hW hZ),
      mvfderiv_add (g.pairing_mdifferentiableAt hX hY) (g.pairing_mdifferentiableAt hW hY),
      map_add, add_apply]
    ring

/-- The Koszul expression is tensorial in the test field. -/
theorem koszul_tensorial_right (X Y : VectorField Q) (q : Q.Carrier)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
    TensorialAt Q.model Q.ModelSpace (fun Z => g.koszul X Y Z q) q where
  smul := by
    intro f Z hf hZ
    simp only [koszul, pairing_smul_right, Pi.smul_apply',
      _root_.VectorField.mlieBracket_smul_right hf hZ,
      _root_.VectorField.mlieBracket_smul_left hf hZ,
      mvfderiv_mul hf (g.pairing_mdifferentiableAt hY hZ),
      mvfderiv_mul hf (g.pairing_mdifferentiableAt hX hZ),
      map_smul, map_add, smul_apply, add_apply,
      smul_eq_mul]
    simp only [pairing]
    rw [g.symmetric q (Y q) (Z q)]
    ring
  add := by
    intro Z W hZ hW
    simp only [koszul, pairing_add_right, Pi.add_apply,
      _root_.VectorField.mlieBracket_add_right hZ hW,
      _root_.VectorField.mlieBracket_add_left hZ hW,
      mvfderiv_add (g.pairing_mdifferentiableAt hY hZ) (g.pairing_mdifferentiableAt hY hW),
      mvfderiv_add (g.pairing_mdifferentiableAt hX hZ) (g.pairing_mdifferentiableAt hX hW),
      map_add, add_apply]
    ring



/-- The Koszul expression is additive in the differentiated field. -/
theorem koszul_add_middle (X Y W Z : VectorField Q) (q : Q.Carrier)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hW : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, W r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    g.koszul X (Y + W) Z q = g.koszul X Y Z q + g.koszul X W Z q := by
  simp only [koszul, pairing_add_left, pairing_add_right, Pi.add_apply,
    _root_.VectorField.mlieBracket_add_left hY hW,
    _root_.VectorField.mlieBracket_add_right hY hW,
    mvfderiv_add (g.pairing_mdifferentiableAt hY hZ) (g.pairing_mdifferentiableAt hW hZ),
    mvfderiv_add (g.pairing_mdifferentiableAt hX hY) (g.pairing_mdifferentiableAt hX hW),
    map_add, add_apply]
  ring

/-- The Koszul expression has the required connection Leibniz rule. -/
theorem koszul_smul_middle (f : Q.Carrier → ℝ) (X Y Z : VectorField Q) (q : Q.Carrier)
    (hf : MDifferentiableAt Q.model 𝓘(ℝ, ℝ) f q)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    g.koszul X (f • Y) Z q = f q * g.koszul X Y Z q +
      mvfderiv Q.model f q (X q) * g.form q (Y q) (Z q) := by
  simp only [koszul, pairing_smul_left, pairing_smul_right, Pi.smul_apply',
    _root_.VectorField.mlieBracket_smul_left hf hY,
    _root_.VectorField.mlieBracket_smul_right hf hY,
    mvfderiv_mul hf (g.pairing_mdifferentiableAt hY hZ),
    mvfderiv_mul hf (g.pairing_mdifferentiableAt hX hY),
    map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
  simp only [pairing]
  rw [g.symmetric q (Z q) (Y q)]
  ring

/-- Antisymmetrizing the Koszul expression gives the Lie bracket. -/
theorem koszul_torsion (X Y Z : VectorField Q) (q : Q.Carrier) :
    g.koszul X Y Z q - g.koszul Y X Z q =
      g.form q (_root_.VectorField.mlieBracket Q.model X Y q) (Z q) := by
  simp only [koszul]
  rw [g.pairing_symm Y X,
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Y) (W := X),
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Z) (W := X),
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Z) (W := Y)]
  simp only [Pi.neg_apply, map_neg]
  rw [g.symmetric q (Z q)]
  ring

/-- Symmetrizing the two metric slots gives the derivative of their pairing. -/
theorem koszul_metric (X Y Z : VectorField Q) (q : Q.Carrier) :
    g.koszul X Y Z q + g.koszul X Z Y q =
      mvfderiv Q.model (g.pairing Y Z) q (X q) := by
  simp only [koszul]
  rw [g.pairing_symm Z Y,
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Z) (W := Y),
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Z) (W := X),
    _root_.VectorField.mlieBracket_swap (I := Q.model) (V := Y) (W := X)]
  simp only [Pi.neg_apply, map_neg]
  ring

/-- The metric-dual connection at differentiable fields, constructed by tensoriality. -/
def koszulCovariantAt (Y : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
    Q.Velocity q →L[ℝ] Q.Velocity q :=
  (g.sharp q).comp (TensorialAt.mkHom₂ (fun X Z => g.koszul X Y Z q) q
    (fun Z hZ => g.koszul_tensorial_left Y Z q hY hZ)
    (fun X hX => g.koszul_tensorial_right X Y q hX hY))

/-- Testing against a differentiable field recovers the original Koszul formula. -/
theorem koszulCovariantAt_pairing (X Y Z : VectorField Q) (q : Q.Carrier)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    g.form q (g.koszulCovariantAt Y q hY (X q)) (Z q) = g.koszul X Y Z q := by
  change g.flat q (g.sharp q _) (Z q) = _
  rw [g.flat_sharp]
  exact TensorialAt.mkHom₂_apply _ _ hX hZ



/-- The connection operator is total; only its values on differentiable fields matter. -/
def koszulDerivativeValue (Y : VectorField Q) (q : Q.Carrier) :
    Q.Velocity q →L[ℝ] Q.Velocity q := by
  classical
  exact if hY : MDifferentiableAt Q.model Q.model.tangent
    (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q then g.koszulCovariantAt Y q hY else 0

theorem koszulDerivativeValue_pairing (X Y Z : VectorField Q) (q : Q.Carrier)
    (hX : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q) :
    g.form q (g.koszulDerivativeValue Y q (X q)) (Z q) = g.koszul X Y Z q := by
  classical
  rw [koszulDerivativeValue, dite_eq_left hY]
  exact g.koszulCovariantAt_pairing X Y Z q hX hY hZ

/-- The Koszul formula defines an actual covariant derivative. -/
def koszulDerivative :
    CovariantDerivative Q.model Q.ModelSpace (TangentSpace Q.model : Q.Carrier → Type _) where
  toFun := g.koszulDerivativeValue
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Y W q hY hW _
      ext u
      apply g.flat_injective q
      ext v
      let X := FiberBundle.extend Q.ModelSpace u
      let Z := FiberBundle.extend Q.ModelSpace v
      have hX := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u
      have hZ := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace v
      have he (Y : VectorField Q) (hY : MDifferentiableAt Q.model Q.model.tangent
          (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
          g.form q (g.koszulDerivativeValue Y q u) v = g.koszul X Y Z q := by
        simpa only [X, Z, FiberBundle.extend_apply_self] using
          g.koszulDerivativeValue_pairing X Y Z q hX hY hZ
      change g.form q (g.koszulDerivativeValue (Y + W) q u) v =
        g.form q (g.koszulDerivativeValue Y q u + g.koszulDerivativeValue W q u) v
      simp only [map_add, add_apply, he _ (mdifferentiableAt_add_section hY hW), he Y hY, he W hW]
      exact g.koszul_add_middle X Y W Z q hX hY hW hZ
    · intro Y f q hY hf _
      ext u
      apply g.flat_injective q
      ext v
      let X := FiberBundle.extend Q.ModelSpace u
      let Z := FiberBundle.extend Q.ModelSpace v
      have hX := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u
      have hZ := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace v
      have he (Y : VectorField Q) (hY : MDifferentiableAt Q.model Q.model.tangent
          (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
          g.form q (g.koszulDerivativeValue Y q u) v = g.koszul X Y Z q := by
        simpa only [X, Z, FiberBundle.extend_apply_self] using
          g.koszulDerivativeValue_pairing X Y Z q hX hY hZ
      change g.form q (g.koszulDerivativeValue (f • Y) q u) v =
        g.form q (f q • g.koszulDerivativeValue Y q u +
          mvfderiv Q.model f q u • Y q) v
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
        he _ (hf.smul_section hY), he Y hY]
      simpa only [X, Z, FiberBundle.extend_apply_self] using
        g.koszul_smul_middle f X Y Z q hf hX hY hZ

/-- The constructed covariant derivative has zero torsion. -/
theorem koszulDerivative_torsion : g.koszulDerivative.torsion = 0 := by
  apply g.koszulDerivative.torsion_eq_zero_iff.mpr
  intro X Y q hX hY
  apply g.flat_injective q
  ext v
  let Z := FiberBundle.extend Q.ModelSpace v
  have hZ := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace v
  have h1 := g.koszulDerivativeValue_pairing X Y Z q hX hY hZ
  have h2 := g.koszulDerivativeValue_pairing Y X Z q hY hX hZ
  have h := g.koszul_torsion X Y Z q
  simp only [Z, FiberBundle.extend_apply_self] at h1 h2 h
  change g.form q (g.koszulDerivativeValue Y q (X q) -
    g.koszulDerivativeValue X q (Y q)) v = _
  simp only [map_sub, sub_apply, h1, h2]
  exact h

/-- The constructed derivative satisfies the exact metric product rule. -/
theorem koszulDerivative_metric (Y Z : VectorField Q) (q : Q.Carrier)
    (hY : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q)
    (hZ : MDifferentiableAt Q.model Q.model.tangent (fun r => (⟨r, Z r⟩ : Q.KinematicState)) q)
    (u : Q.Velocity q) :
    mvfderiv Q.model (g.pairing Y Z) q u =
      g.form q (g.koszulDerivative Y q u) (Z q) +
        g.form q (Y q) (g.koszulDerivative Z q u) := by
  let X := FiberBundle.extend Q.ModelSpace u
  have hX := FiberBundle.mdifferentiableAt_extend Q.model Q.ModelSpace u
  have h1 := g.koszulDerivativeValue_pairing X Y Z q hX hY hZ
  have h2 := g.koszulDerivativeValue_pairing X Z Y q hX hZ hY
  have h := g.koszul_metric X Y Z q
  simp only [X, FiberBundle.extend_apply_self] at h1 h2 h
  change _ = g.form q (g.koszulDerivativeValue Y q u) (Z q) +
    g.form q (Y q) (g.koszulDerivativeValue Z q u)
  rw [g.symmetric q (Y q), h1, h2]
  exact h.symm



/-- Smooth local fields have a smooth scalar metric pairing. -/
theorem pairing_contMDiffAt {X Y : VectorField Q} {q : Q.Carrier}
    (hX : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, X r⟩ : Q.KinematicState)) q)
    (hY : ContMDiffAt Q.model Q.model.tangent ∞ (fun r => (⟨r, Y r⟩ : Q.KinematicState)) q) :
    ContMDiffAt Q.model 𝓘(ℝ, ℝ) ∞ (g.pairing X Y) q := by
  have h := ((g.regular q).clm_bundle_apply hX).clm_bundle_apply hY
  exact (Bundle.contMDiffAt_totalSpace.mp h).2

end AOCM.MassMetric

