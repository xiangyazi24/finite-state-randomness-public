-- Agafonov/YaoRivest/PatternCounting.lean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Counting patterns in the head hierarchy

Yao and Rivest (1978), "k+1 heads are better than k", Theorem 1,
lower bound: P6 (the strict configuration-pattern count) and
P7 (the missed-coordinate pigeonhole and the exponential cutoff).
Patterns record configuration values, with no time indices.
-/

namespace Agafonov.YaoRivest

open Filter Topology

/-- Two-step pigeonhole: if there are more letters than patterns, two different tuples
have the same pattern and differ only at the coordinate missed by that pattern.
Yao and Rivest (1978), Theorem 1, P7. -/
theorem exists_same_pattern_differ_at_miss {X P : Type*} [Fintype X] [DecidableEq X]
    [Fintype P] (b : ℕ) (pat : (Fin b → X) → P) (miss : P → Fin b)
    (h : Fintype.card P < Fintype.card X) :
    ∃ f g : Fin b → X, pat f = pat g ∧ f (miss (pat f)) ≠ g (miss (pat f)) ∧
      ∀ j, j ≠ miss (pat f) → f j = g j := by
  cases b with
  | zero =>
      exact Fin.elim0 (miss (pat (fun i => Fin.elim0 i)))
  | succ b =>
      let F : (Fin (b + 1) → X) → P × (Fin b → X) :=
        fun f => (pat f, fun i => f ((miss (pat f)).succAbove i))
      have hX : 0 < Fintype.card X :=
        lt_of_le_of_lt (Nat.zero_le _) h
      have hsize : Fintype.card (P × (Fin b → X)) <
          Fintype.card (Fin (b + 1) → X) := by
        calc
          _ = Fintype.card P * Fintype.card X ^ b := by
            rw [Fintype.card_prod, Fintype.card_pi_const]
          _ < Fintype.card X * Fintype.card X ^ b :=
            Nat.mul_lt_mul_of_pos_right h (pow_pos hX b)
          _ = _ := by
            rw [Fintype.card_pi_const, pow_succ, Nat.mul_comm (Fintype.card X ^ b)]
      obtain ⟨f, g, hfg, hne⟩ :=
        Function.not_injective_iff.mp (Fintype.not_injective_of_card_lt F hsize)
      have hpat : pat f = pat g := congrArg Prod.fst hfg
      have he :
          (fun i : Fin b => f ((miss (pat f)).succAbove i)) =
            (fun i : Fin b => g ((miss (pat g)).succAbove i)) :=
        congrArg Prod.snd hfg
      rw [← hpat] at he
      have haway : ∀ j, j ≠ miss (pat f) → f j = g j := by
        intro j hj
        rcases Fin.eq_self_or_eq_succAbove (miss (pat f)) j with hsame | ⟨i, hi⟩
        · exact (hj hsame).elim
        · rw [hi]
          exact congrFun he i
      refine ⟨f, g, hpat, ?_, haway⟩
      intro hsame
      apply hne
      funext j
      by_cases hj : j = miss (pat f)
      · rw [hj]
        exact hsame
      · exact haway j hj

/-- A fixed natural coefficient times a fixed power of the read length
is eventually smaller than the binary exponential (P7). -/
private theorem exists_monomial_cutoff (a d : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ a * n ^ d < 2 ^ n := by
  have hlim : Tendsto (fun n : ℕ =>
      (a : ℝ) * ((n : ℝ) ^ d / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt d
        (by norm_num : (1 : ℝ) < 2)).const_mul (a : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (a : ℝ) * ((n : ℝ) ^ d / (2 : ℝ) ^ n) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hn, hpos⟩ := (hsmall.and (eventually_ge_atTop (1 : ℕ))).exists
  have hratio : (a : ℝ) * (n : ℝ) ^ d / (2 : ℝ) ^ n < 1 := by
    rw [mul_div_assoc]
    exact hn
  have hreal := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n)).mp hratio
  rw [one_mul] at hreal
  refine ⟨n, hpos, ?_⟩
  exact_mod_cast hreal

/-- The number of cells in the configuration bound is at most a
constant times the positive slice length (P7). -/
private theorem cutoff_cell_bound (b n : ℕ) (hn : 1 ≤ n) :
    2 * b * (n + 1) + 1 ≤ ((2 * b + 1) * 2) * n := by
  calc
    _ ≤ (2 * b + 1) * (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ (2 * b + 1) * (2 * n) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Exponential beats the polynomial cutoff: for all parameters some tape-slice length n
satisfies the strict inequality used for the pigeonhole.
Yao and Rivest (1978), Theorem 1, P7. -/
theorem exists_cutoff (s k b T : ℕ) :
    ∃ n : ℕ, (s * (2 * b * (n + 1) + 1) ^ k) ^ T < 2 ^ n := by
  let D := (2 * b + 1) * 2
  let A := (s * D ^ k) ^ T
  obtain ⟨n, hn, hsmall⟩ := exists_monomial_cutoff A (k * T)
  have hbase : 2 * b * (n + 1) + 1 ≤ D * n :=
    cutoff_cell_bound b n hn
  have hfactor : s * (D * n) ^ k = (s * D ^ k) * n ^ k := by
    rw [mul_pow, Nat.mul_assoc]
  refine ⟨n, lt_of_le_of_lt ?_ hsmall⟩
  calc
    _ ≤ (s * (D * n) ^ k) ^ T :=
      Nat.pow_le_pow_left
        (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hbase k)) T
    _ = ((s * D ^ k) * n ^ k) ^ T :=
      congrArg (fun a : ℕ => a ^ T) hfactor
    _ = A * n ^ (k * T) := by
      change ((s * D ^ k) * n ^ k) ^ T = (s * D ^ k) ^ T * n ^ (k * T)
      rw [mul_pow, pow_mul]

/-- Enumerate all words of length at most the given bound.
The next layer consists of the empty word and all one-letter
extensions of the preceding layer (P6). -/
private def boundedWords (A : Type*) [Fintype A] [DecidableEq A] :
    ℕ → Finset (List A)
  | 0 => {[]}
  | m + 1 =>
      insert [] (((Finset.univ : Finset A).product (boundedWords A m)).image
        (fun p => p.1 :: p.2))

/-- Every word within the length bound occurs in the enumeration (P6). -/
private theorem mem_boundedWords_of_length_le {A : Type*}
    [Fintype A] [DecidableEq A] (m : ℕ) (l : List A) (h : l.length ≤ m) :
    l ∈ boundedWords A m := by
  induction m generalizing l with
  | zero =>
      have hl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      subst l
      exact Finset.mem_singleton_self _
  | succ m ih =>
      cases l with
      | nil =>
          exact Finset.mem_insert_self _ _
      | cons a l =>
          have hl : l.length ≤ m := Nat.le_of_succ_le_succ h
          change a :: l ∈ insert []
            (((Finset.univ : Finset A).product (boundedWords A m)).image
              (fun p => p.1 :: p.2))
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(a, l), Finset.mem_product.mpr ⟨Finset.mem_univ a, ih l hl⟩, rfl⟩)

/-- For an alphabet with at least two letters, the number of words
of length at most m is strictly below the number of words of length
m+1. The inductive bound is the finite geometric sum estimate (P6). -/
private theorem boundedWords_card_lt {A : Type*}
    [Fintype A] [DecidableEq A] (hA : 2 ≤ Fintype.card A) (m : ℕ) :
    (boundedWords A m).card < Fintype.card A ^ (m + 1) := by
  induction m with
  | zero =>
      simp only [boundedWords, Finset.card_singleton, zero_add, pow_one]
      omega
  | succ m ih =>
      let S := (Finset.univ : Finset A).product (boundedWords A m)
      let f : A × List A → List A := fun p => p.1 :: p.2
      have hcard : (boundedWords A (m + 1)).card ≤
          Fintype.card A * (boundedWords A m).card + 1 := by
        change (insert [] (S.image f)).card ≤ _
        calc
          _ ≤ (S.image f).card + 1 := Finset.card_insert_le _ _
          _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = _ := by
            change ((Finset.univ : Finset A) ×ˢ boundedWords A m).card + 1 = _
            rw [Finset.card_product, Finset.card_univ]
      have hmul : Fintype.card A * ((boundedWords A m).card + 1) ≤
          Fintype.card A * Fintype.card A ^ (m + 1) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ih)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      calc
        _ ≤ Fintype.card A * (boundedWords A m).card + 1 := hcard
        _ < Fintype.card A * Fintype.card A ^ (m + 1) := by omega
        _ = Fintype.card A ^ (m + 1 + 1) := by
          exact (pow_succ' _ _).symm

/-- Number of patterns: lists over a finite type with at least two elements whose head is a
fixed element and whose length is between 1 and T number fewer than card ^ T.
Yao and Rivest (1978), Theorem 1, P6. -/
theorem card_patterns_lt {Cf : Type*} [Fintype Cf] [DecidableEq Cf] (c0 : Cf)
    (hC : 2 ≤ Fintype.card Cf) (T : ℕ) (hT : 1 ≤ T) :
    {l : List Cf | l.length ≤ T ∧ l.head? = some c0}.Finite ∧
    Set.ncard {l : List Cf | l.length ≤ T ∧ l.head? = some c0} < Fintype.card Cf ^ T := by
  cases T with
  | zero => omega
  | succ m =>
      let S : Finset (List Cf) := (boundedWords Cf m).image (List.cons c0)
      have hsub : {l : List Cf | l.length ≤ m + 1 ∧ l.head? = some c0} ⊆
          (S : Set (List Cf)) := by
        intro l hl
        change l.length ≤ m + 1 ∧ l.head? = some c0 at hl
        change l ∈ S
        cases l with
        | nil => simp at hl
        | cons a l =>
            have ha : a = c0 := Option.some.inj hl.2
            subst a
            have hlen : l.length ≤ m := Nat.le_of_succ_le_succ hl.1
            change c0 :: l ∈ (boundedWords Cf m).image (List.cons c0)
            exact Finset.mem_image.mpr
              ⟨l, mem_boundedWords_of_length_le m l hlen, rfl⟩
      refine ⟨S.finite_toSet.subset hsub, ?_⟩
      calc
        _ ≤ (S : Set (List Cf)).ncard := Set.ncard_le_ncard hsub S.finite_toSet
        _ = S.card := Set.ncard_coe_finset S
        _ ≤ (boundedWords Cf m).card := Finset.card_image_le
        _ < Fintype.card Cf ^ (m + 1) := boundedWords_card_lt hC m

end Agafonov.YaoRivest

#print axioms Agafonov.YaoRivest.exists_same_pattern_differ_at_miss
#print axioms Agafonov.YaoRivest.exists_cutoff
#print axioms Agafonov.YaoRivest.card_patterns_lt
