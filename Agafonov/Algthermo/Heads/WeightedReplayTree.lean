module
public import Agafonov.Algthermo.SelectorExitBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.ENNReal.BigOperators
@[expose] public section

/-!
# The capital mean on a weighted replay tree

The finite-window argument for the adaptive three-head separation
(§7) wagers only when the next letter is fair in the local view.
At each other node the two extension weights merely sum to the
parent weight. A factor of one at those nodes preserves the mean.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators ENNReal

/-- The multiplier on consecutive words splits at the reached history. -/
theorem causalWordMultiplier_append (f : List (Fin 2) → Fin 2 → ℝ)
    (p u v : List (Fin 2)) :
    causalWordMultiplier f p (u++v) =
      causalWordMultiplier f p u*causalWordMultiplier f (p++u) v := by
  induction u generalizing p with
  | nil => simp [causalWordMultiplier]
  | cons b u ih =>
    simp only [List.cons_append,causalWordMultiplier,ih,List.append_assoc,List.nil_append,mul_assoc]

/-- A replay of bounded length uses only factors whose histories are
strictly shorter than that bound. -/
theorem causalWordMultiplier_congr_upto (f g : List (Fin 2) → Fin 2 → ℝ) (N : ℕ)
    (he : ∀ u a, u.length < N → f u a = g u a) (u w : List (Fin 2))
    (hlen : u.length+w.length ≤ N) :
    causalWordMultiplier f u w = causalWordMultiplier g u w := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih =>
    rw [causalWordMultiplier,causalWordMultiplier,he u a]
    · rw [ih]
      simp only [List.length_append,List.length_nil,List.length_cons] at hlen ⊢
      omega
    · simp only [List.length_cons] at hlen
      omega

/-- The mean of a nonnegative product along a finite binary replay
tree equals the root weight when every weighted row preserves mass. -/
theorem weightedReplayTree_mean
    (M : (n : ℕ) → (Fin n → Fin 2) → ℝ≥0∞) (f : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ w b, 0 ≤ f w b)
    (hrow : ∀ n (w : Fin n → Fin 2),
      (∑ b, M (n+1) (Fin.snoc w b)*ENNReal.ofReal (f (List.ofFn w) b)) = M n w)
    (n : ℕ) :
    (∑ w : Fin n → Fin 2, M n w*ENNReal.ofReal (causalWordMultiplier f [] (List.ofFn w))) =
      M 0 Fin.elim0 := by
  have hsnoc (v w : List (Fin 2)) (b : Fin 2) :
      causalWordMultiplier f v (w++[b]) =
        causalWordMultiplier f v w * f (v++w) b := by
    rw [causalWordMultiplier_append]
    simp only [causalWordMultiplier,mul_one]
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin 2)]
    · simp [causalWordMultiplier]
    · intro b _ hb
      exact (hb (Subsingleton.elim _ _)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  | succ n ih =>
    let F (w : Fin (n+1) → Fin 2) :=
      M (n+1) w*ENNReal.ofReal (causalWordMultiplier f [] (List.ofFn w))
    change (∑ w, F w) = _
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp F,Fintype.sum_prod_type,
      Finset.sum_comm,← ih]
    change (∑ w : Fin n → Fin 2, ∑ b : Fin 2, F (Fin.snoc w b)) = _
    refine Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n → Fin 2))) rfl ?_
    intro w _
    have hword (b : Fin 2) : List.ofFn (Fin.snoc w b) = List.ofFn w++[b] := by
      rw [List.ofFn_succ_last]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
    simp only [F,hword,hsnoc,List.nil_append,
      ENNReal.ofReal_mul (causalWordMultiplier_nonneg f hf _ _)]
    calc
      _ = (∑ b : Fin 2, M (n+1) (Fin.snoc w b)*ENNReal.ofReal (f (List.ofFn w) b)) *
          ENNReal.ofReal (causalWordMultiplier f [] (List.ofFn w)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        ac_rfl
      _ = _ := by rw [hrow]

/-- The weighted Markov bound from the same tree, with no additional
assumption on the root weight. -/
theorem weightedReplayTree_tail
    (M : (n : ℕ) → (Fin n → Fin 2) → ℝ≥0∞) (f : List (Fin 2) → Fin 2 → ℝ)
    (hf : ∀ w b, 0 ≤ f w b)
    (hrow : ∀ n (w : Fin n → Fin 2),
      (∑ b, M (n+1) (Fin.snoc w b)*ENNReal.ofReal (f (List.ofFn w) b)) = M n w)
    (n : ℕ) (T : ℝ) (hT : 0 < T) :
    (∑ w : Fin n → Fin 2, if T ≤ causalWordMultiplier f [] (List.ofFn w) then M n w else 0) ≤
      M 0 Fin.elim0 * ENNReal.ofReal (1/T) := by
  classical
  rw [← weightedReplayTree_mean M f hf hrow n,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  by_cases h : T ≤ causalWordMultiplier f [] (List.ofFn w)
  · rw [ite_eq_left h,mul_assoc,← ENNReal.ofReal_mul (causalWordMultiplier_nonneg f hf _ _)]
    have hh : 1 ≤ causalWordMultiplier f [] (List.ofFn w)*(1/T) := by
      rw [one_div,← div_eq_mul_inv]
      exact (one_le_div hT).2 h
    simpa only [ENNReal.ofReal_one,mul_one] using mul_le_mul_right (ENNReal.ofReal_le_ofReal hh) (M n w)
  · simp [h]

end Agafonov.Algthermo.Heads
