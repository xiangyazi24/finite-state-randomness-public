module
public import Agafonov.Algthermo.Heads.RejoiningWordWeights
public import Agafonov.Algthermo.Heads.FiniteUniformLaw
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Uniform law for a resampled rejoining trajectory

For the erased-chain atom estimate of the restricted blind
separator (§2.3), adding the auxiliary branch bits preserves each
word event. The original input vector can therefore be revealed
before bounding its remaining independent branch choices.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

private def rejoiningVectorPair {A B : Type*} (n : ℕ) :
    (Fin n → A × B) ≃ (Fin n → A) × (Fin n → B) where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun p := fun i => (p.1 i,p.2 i)
  left_inv x := funext fun _ => rfl
  right_inv p := by cases p; rfl

private theorem indicatorSum_real_card {A : Type*} [Fintype A] (P : A → Prop) :
    (∑ a : A, if P a then (1 : ℝ) else 0) = ((Finset.univ.filter P).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

/-- The paired word and auxiliary bit sample gives every emitted word
event the same mass as ordinary independent input words. -/
theorem rejoiningWordList_uniform_event {W Q : Type*} [DecidableEq W] [Fintype W] [Nonempty W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (step : Q → W → Q) (u v : Q → W) (hne : ∀ s, u s ≠ v s)
    (s : Q) (n : ℕ) (test : List W → Prop) :
    (finiteUniformLaw (Fin n → W)).prod (finiteUniformLaw (Fin n → Fin 2))
      {p | test (rejoiningWordList step u v s (List.ofFn (fun i => (p.1 i,p.2 i))))} =
      finiteUniformLaw (Fin n → W) {w | test (List.ofFn w)} := by
  let P (w : Fin n → W) (b : Fin n → Fin 2) :=
    test (rejoiningWordList step u v s (List.ofFn (fun i => (w i,b i))))
  let T (w : Fin n → W) := test (List.ofFn w)
  apply finiteUniform_prod_transfer P T
  have H := rejoiningWordList_uniform_sum step u v hne s n (fun w => if test w then 1 else 0)
  have hleft : (∑ w : Fin n → W × Fin 2,
        if test (rejoiningWordList step u v s (List.ofFn w)) then (1 : ℝ) else 0) =
      ∑ a : Fin n → W, ∑ b : Fin n → Fin 2, if P a b then (1 : ℝ) else 0 := by
    rw [← (rejoiningVectorPair (A:=W) (B:=Fin 2) n).symm.sum_comp
      (fun w => if test (rejoiningWordList step u v s (List.ofFn w)) then (1 : ℝ) else 0),
      Fintype.sum_prod_type]
    rfl
  rw [hleft] at H
  change (∑ a : Fin n → W, ∑ b : Fin n → Fin 2, if P a b then (1 : ℝ) else 0) =
    (2 : ℝ)^n*(∑ a : Fin n → W, if T a then (1 : ℝ) else 0) at H
  simp only [indicatorSum_real_card] at H
  have H' : (∑ a : Fin n → W, (Finset.univ.filter (P a)).card) =
      2^n*(Finset.univ.filter T).card := by exact_mod_cast H
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact_mod_cast H'

/-- Restricting countably many fair roots to an initial vector gives
the ordinary uniform binary vector distribution. -/
theorem fairRoot_map_initialVector (n : ℕ) :
    (fairRootLaw ℕ).map (fun z (i : Fin n) => z i.val) = finiteUniformLaw (Fin n → Fin 2) := by
  let f (z : ℕ → Fin 2) (i : Fin n) := z i.val
  have hf : Measurable f := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  let : IsProbabilityMeasure ((fairRootLaw ℕ).map f) := inferInstance
  apply finiteUniform_eq_of_singletons
  intro u
  rw [Measure.map_apply hf (measurableSet_singleton u)]
  have he : f ⁻¹' {u} = {z | ∀ i : Fin n, z i.val = u i} := by
    ext z
    exact ⟨congrFun,funext⟩
  rw [he]
  have hmass := fairRoot_injective_mass (fun i : Fin n => i.val) u (fun _ _ h => Fin.ext h)
  simpa only [Fintype.card_fun,Fintype.card_fin,← ENNReal.inv_pow, Nat.cast_pow,Nat.cast_two] using hmass

end Agafonov.Algthermo.Heads
