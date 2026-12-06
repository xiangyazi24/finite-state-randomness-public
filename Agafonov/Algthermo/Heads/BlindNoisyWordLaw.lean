module
public import Agafonov.Algthermo.Heads.CausalEmissionLaw
public import Agafonov.Algthermo.BlindFeedback
@[expose] public section

/-!
# Exact finite likelihood of a guarded noisy-copy word

The restricted blind separator (§2.3) retains a fair raw bit
unless an independent copy coin passes and the pre-read test
requests a source bit. The conditional one-letter likelihood
is the normalized factor used in the source-center average.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Weight of one independent copy decision and fair raw bit. -/
def blindNoiseWeight (η : ℝ) (p : Bool × Fin 2) : ℝ := (if p.1 then η else 1-η)/2

/-- One causal target update whose optional source bit is
already known before the primitive pair is drawn. -/
def blindNoisyStep (choice : List (Fin 2) → Option (Fin 2)) (u : List (Fin 2))
    (p : Bool × Fin 2) : Fin 2 := if p.1 then (choice u).getD p.2 else p.2

/-- Normalized one-letter likelihood for a given pre-read
source choice. -/
def blindLikelihoodFactor (η : ℝ) (s : Option (Fin 2)) (b : Fin 2) : ℝ :=
  s.elim 1 (fun a => 1+η*bitSign a*bitSign b)

private theorem blindNoisyStep_row (η : ℝ) (choice : List (Fin 2) → Option (Fin 2))
    (u : List (Fin 2)) (b : Fin 2) :
    (∑ p : Bool × Fin 2, if blindNoisyStep choice u p = b then blindNoiseWeight η p else 0) =
      blindLikelihoodFactor η (choice u) b/2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fin.sum_univ_two]
  cases hs : choice u with
  | none =>
      fin_cases b <;> norm_num [blindNoisyStep,blindLikelihoodFactor,blindNoiseWeight,hs] <;> ring
  | some a =>
      fin_cases a <;> fin_cases b <;>
        norm_num [blindNoisyStep,blindLikelihoodFactor,blindNoiseWeight,bitSign,hs] <;> ring

/-- A prescribed target word under the noisy-copy experiment
has its fair mass times the product of pre-read likelihood ratios. -/
theorem blindNoisyWord_mass (η : ℝ) (choice : List (Fin 2) → Option (Fin 2))
    (w : List (Fin 2)) :
    (∑ v : Fin w.length → Bool × Fin 2, (∏ i, blindNoiseWeight η (v i))*
      (if causalEmitWord (blindNoisyStep choice) (finiteEmissionDraws v) w.length = w then 1 else 0)) =
      ((1/2 : ℝ)^w.length)*∏ i : Fin w.length,
        blindLikelihoodFactor η (choice (w.take i.val)) w[i.val] := by
  have H := causalEmitWord_mass (blindNoiseWeight η) (blindNoisyStep choice) w
  calc
    _ = ∏ i : Fin w.length, ∑ a : Bool × Fin 2,
        if blindNoisyStep choice (w.take i.val) a = w[i.val] then blindNoiseWeight η a else 0 := by
      have hD : (fun a b : Fin 2 => Classical.propDecidable (a = b)) = instDecidableEqFin 2 := by
        funext a b
        exact Subsingleton.elim _ _
      rw [hD] at H
      refine H.trans ?_
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      by_cases he : blindNoisyStep choice (w.take i.val) a = w[i.val]
      · simp only [ite_eq_left he]
      · simp only [ite_eq_right he]
    _ = _ := by
      simp only [blindNoisyStep_row,div_eq_mul_inv,Finset.prod_mul_distrib,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
      exact mul_comm _ _

end
end Agafonov.Algthermo.Heads
