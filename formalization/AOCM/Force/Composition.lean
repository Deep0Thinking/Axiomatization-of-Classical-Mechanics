/-
Copyright (c) 2026 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import AOCM.Force.Basic

/-!
# Addition and finite assembly of force laws

Forces are added in the cotangent fiber over the same configuration. The
regularity lemma retains the supplied differentiability order, including ∞.
-/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff

namespace AOCM

variable {Q : ConfigurationManifold} {D : EvolutionDomain Q} {n : ℕ∞ω}

/-- Addition of cotangent families preserves their common regularity. -/
theorem covector_add_regular
    (F G : (z : D.Point) → Q.Covector (D.configuration z))
    (hF : ContMDiff Q.evolutionModel Q.cotangentModel n
      (fun z => (⟨D.configuration z, F z⟩ : Q.CotangentBundle)))
    (hG : ContMDiff Q.evolutionModel Q.cotangentModel n
      (fun z => (⟨D.configuration z, G z⟩ : Q.CotangentBundle))) :
    ContMDiff Q.evolutionModel Q.cotangentModel n
      (fun z => (⟨D.configuration z, F z + G z⟩ : Q.CotangentBundle)) := by
  intro z
  have hf := (contMDiffAt_hom_bundle _).mp (hF z)
  have hg := (contMDiffAt_hom_bundle _).mp (hG z)
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨hf.1, ?_⟩
  convert! hf.2.add hg.2 using 1
  funext y
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, Pi.add_apply]

namespace GeneralizedForceLaw

/-- The sum of two independently supplied force laws on the same state domain. -/
def add (F G : GeneralizedForceLaw D) : GeneralizedForceLaw D :=
  ⟨fun z => F.toFun z + G.toFun z, covector_add_regular _ _ F.regular G.regular⟩

@[simp] theorem add_apply (F G : GeneralizedForceLaw D) (z : D.Point) :
    (F.add G).toFun z = F.toFun z + G.toFun z := rfl

/-- Finite assembly does not introduce any new force data or regularity assumption. -/
def sum {ι : Type*} (s : Finset ι) (F : ι → GeneralizedForceLaw D) :
    GeneralizedForceLaw D where
  toFun z := ∑ i ∈ s, (F i).toFun z
  regular := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (zero D).regular
    | @insert i s hi hs =>
      simpa only [Finset.sum_insert hi] using
        covector_add_regular _ _ (F i).regular hs

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → GeneralizedForceLaw D)
    (z : D.Point) : (sum s F).toFun z = ∑ i ∈ s, (F i).toFun z := rfl

end GeneralizedForceLaw
end AOCM
