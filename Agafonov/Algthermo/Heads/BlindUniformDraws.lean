module
public import Agafonov.Algthermo.Heads.BlindNoisyWordLaw
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

/-!
# Uniform primitive draws at a rational copy rate

For the stage concentration in the restricted blind separator
(§2.5), a uniform finite primitive records a fair bit and an
independent threshold coin. The emitted sign has the exact
predictable mean of the noisy-copy word law.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators Classical

noncomputable section

/-- Decode a uniform `2d`-letter primitive into a threshold
coin and a fair bit. -/
def blindUniformDraw {d : ℕ} (k : ℕ) (i : Fin (2*d)) : Bool × Fin 2 :=
  let p := (finProdFinEquiv : Fin 2 × Fin d ≃ Fin (2*d)).symm i
  (decide (p.2.val < k),p.1)

private theorem threshold_card {d k : ℕ} (hk : k ≤ d) :
    ((Finset.univ : Finset (Fin d)).filter (fun i => i.val < k)).card = k := by
  let f (i : Fin k) : Fin d := ⟨i.val,i.isLt.trans_le hk⟩
  have H : (Finset.univ.image f : Finset (Fin d)) = Finset.univ.filter (fun i => i.val < k) := by
    ext i
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun a : Fin d => a.val) h
  rw [← H,Finset.card_image_of_injective _ hf,
    Finset.card_univ,Fintype.card_fin]

/-- Finite summation over the uniform primitive gives the
expected multiplicities of the two copy-coin outcomes. -/
theorem blindUniformDraw_sum {d k : ℕ} (hk : k ≤ d) (f : Bool × Fin 2 → ℝ) :
    (∑ i : Fin (2*d), f (blindUniformDraw k i)) =
      ∑ b : Fin 2, ((k : ℝ)*f (true,b)+((d-k : ℕ) : ℝ)*f (false,b)) := by
  rw [← (finProdFinEquiv : Fin 2 × Fin d ≃ Fin (2*d)).sum_comp
    (fun i => f (blindUniformDraw k i)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have he (j : Fin d) : f (blindUniformDraw k (finProdFinEquiv (b,j))) =
      if j.val < k then f (true,b) else f (false,b) := by
    by_cases hj : j.val < k <;> simp [blindUniformDraw,hj]
  simp_rw [he]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,threshold_card hk]
  have H := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun i => i.val < k)
  rw [threshold_card hk,Finset.card_univ,Fintype.card_fin] at H
  have he' : ((Finset.univ : Finset (Fin d)).filter (fun i => ¬ i.val < k)).card = d-k := by omega
  rw [he']

/-- The rational weighted primitive law is the pushforward of
a uniform `2d`-letter draw. -/
theorem blindUniformDraw_weightedSum {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (f : Bool × Fin 2 → ℝ) :
    (∑ i : Fin (2*d), f (blindUniformDraw k i))/(2*(d : ℝ)) =
      ∑ b : Bool × Fin 2, blindNoiseWeight ((k : ℝ)/d) b*f b := by
  rw [blindUniformDraw_sum hk,Finset.sum_div,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_bool,Nat.cast_sub hk]
  simp only [blindNoiseWeight,Bool.false_eq_true,ite_false,ite_true]
  field_simp [(Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne']

/-- The signed mean is zero when no source bit was requested
and equals its sign times the copy probability otherwise. -/
def blindNoisySignMean (η : ℝ) (s : Option (Fin 2)) : ℝ := s.elim 0 (fun a => η*bitSign a)

/-- The actual emitted sign has zero centered increment under
a fresh uniform primitive, for every deterministic past. -/
theorem blindUniformDraw_centered {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (choice : List (Fin 2) → Option (Fin 2)) (u : List (Fin 2)) :
    (∑ i : Fin (2*d), (bitSign (blindNoisyStep choice u (blindUniformDraw k i))-
      blindNoisySignMean ((k : ℝ)/d) (choice u))) = 0 := by
  rw [blindUniformDraw_sum hk
    (fun p => bitSign (blindNoisyStep choice u p) -
      blindNoisySignMean ((k : ℝ)/d) (choice u)),Fin.sum_univ_two]
  have hd' : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [Nat.cast_sub hk]
  cases H : choice u with
  | none => norm_num [blindNoisyStep,blindNoisySignMean,bitSign,H]; ring
  | some a =>
      fin_cases a <;> norm_num [blindNoisyStep,blindNoisySignMean,bitSign,H] <;>
        field_simp [hd'] <;> ring

end
end Agafonov.Algthermo.Heads
