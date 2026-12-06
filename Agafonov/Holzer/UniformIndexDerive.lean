module
public import Agafonov.Holzer.UniformIndexEncoding
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

open scoped BigOperators

namespace Agafonov.Holzer

/-- The seven two-coordinate arithmetic operations supplied by primitive head programs (Holzer, Theorem 8). -/
def HolzerIndexedPrimitiveStatement : Prop :=
  LIndexed 2 (fun a => a 0 + a 1) ∧
  LIndexed 2 (fun a => a 0 * a 1) ∧
  LIndexed 2 (fun a => a 0 - a 1) ∧
  LIndexed 2 (fun a => a 0 / a 1) ∧
  LIndexed 2 (fun a => a 0 % a 1) ∧
  LIndexed 2 (fun a => if a 0 < a 1 then 1 else 0) ∧
  LIndexed 2 (fun a => if a 0 = a 1 then 1 else 0)

/-- Constants are available from the basic indexed-function supplier (Holzer, Lemma 7). -/
theorem holzerIndexed_const (hb : HolzerIndexedBasicStatement) (r c : ℕ) :
    LIndexed r (fun _ => c) :=
  hb.1 r c

/-- Coordinate projections are available from the basic indexed-function supplier (Holzer, Lemma 7). -/
theorem holzerIndexed_coord (hb : HolzerIndexedBasicStatement) (r : ℕ)
    (i : Fin r) : LIndexed r (fun a => a i) :=
  hb.2 r i

private def holzerIndexedPair {r : ℕ} (f g : (Fin r → ℕ) → ℕ) :
    Fin 2 → (Fin r → ℕ) → ℕ :=
  fun i => if i.val = 0 then f else g

private theorem holzerIndexed_composePair {r : ℕ}
    (hc : HolzerIndexedCompositionStatement)
    {F : (Fin 2 → ℕ) → ℕ} (hF : LIndexed 2 F)
    (f g : (Fin r → ℕ) → ℕ) (hf : LIndexed r f) (hg : LIndexed r g) :
    LIndexed r (fun a => F (fun i => holzerIndexedPair f g i a)) := by
  have hpair : ∀ i : Fin 2, LIndexed r (holzerIndexedPair f g i) := by
    intro i
    by_cases hi : i.val = 0
    · simpa [holzerIndexedPair, hi] using hf
    · simpa [holzerIndexedPair, hi] using hg
  exact hc r 2 F (holzerIndexedPair f g) hF hpair

/-- Binary arithmetic follows by composing each primitive two-coordinate operation with the pair of input functions (Holzer, Theorem 8). -/
theorem holzerIndexedBinary_of_primitive
    (hp : HolzerIndexedPrimitiveStatement)
    (hc : HolzerIndexedCompositionStatement) :
    HolzerIndexedBinaryArithmeticStatement := by
  rcases hp with ⟨hadd, hmul, hsub, hdiv, hmod, hlt, heq⟩
  intro r f g hf hg
  have hadd' := holzerIndexed_composePair hc hadd f g hf hg
  have hmul' := holzerIndexed_composePair hc hmul f g hf hg
  have hsub' := holzerIndexed_composePair hc hsub f g hf hg
  have hdiv' := holzerIndexed_composePair hc hdiv f g hf hg
  have hmod' := holzerIndexed_composePair hc hmod f g hf hg
  have hlt' := holzerIndexed_composePair hc hlt f g hf hg
  have heq' := holzerIndexed_composePair hc heq f g hf hg
  have haddEq :
      (fun a => (fun x : Fin 2 → ℕ => x 0 + x 1)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => f a + g a) := by
    funext a
    change holzerIndexedPair f g 0 a + holzerIndexedPair f g 1 a = _
    simp [holzerIndexedPair]
  have hmulEq :
      (fun a => (fun x : Fin 2 → ℕ => x 0 * x 1)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => f a * g a) := by
    funext a
    change holzerIndexedPair f g 0 a * holzerIndexedPair f g 1 a = _
    simp [holzerIndexedPair]
  have hsubEq :
      (fun a => (fun x : Fin 2 → ℕ => x 0 - x 1)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => f a - g a) := by
    funext a
    change holzerIndexedPair f g 0 a - holzerIndexedPair f g 1 a = _
    simp [holzerIndexedPair]
  have hdivEq :
      (fun a => (fun x : Fin 2 → ℕ => x 0 / x 1)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => f a / g a) := by
    funext a
    change holzerIndexedPair f g 0 a / holzerIndexedPair f g 1 a = _
    simp [holzerIndexedPair]
  have hmodEq :
      (fun a => (fun x : Fin 2 → ℕ => x 0 % x 1)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => f a % g a) := by
    funext a
    change holzerIndexedPair f g 0 a % holzerIndexedPair f g 1 a = _
    simp [holzerIndexedPair]
  have hltEq :
      (fun a => (fun x : Fin 2 → ℕ => if x 0 < x 1 then 1 else 0)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => if f a < g a then 1 else 0) := by
    funext a
    change (if holzerIndexedPair f g 0 a < holzerIndexedPair f g 1 a
      then 1 else 0) = _
    simp [holzerIndexedPair]
  have heqEq :
      (fun a => (fun x : Fin 2 → ℕ => if x 0 = x 1 then 1 else 0)
        (fun i => holzerIndexedPair f g i a)) =
      (fun a => if f a = g a then 1 else 0) := by
    funext a
    change (if holzerIndexedPair f g 0 a = holzerIndexedPair f g 1 a
      then 1 else 0) = _
    simp [holzerIndexedPair]
  exact ⟨by rw [← haddEq]; exact hadd',
    by rw [← hmulEq]; exact hmul',
    by rw [← hsubEq]; exact hsub',
    by rw [← hdivEq]; exact hdiv',
    by rw [← hmodEq]; exact hmod',
    by rw [← hltEq]; exact hlt',
    by rw [← heqEq]; exact heq'⟩

/-- Finite sums of indexed functions are indexed, by induction on the number of summands (Holzer, Theorem 8). -/
theorem holzerIndexed_sum (hb : HolzerIndexedBasicStatement)
    (hbin : HolzerIndexedBinaryArithmeticStatement) {r s : ℕ}
    (h : Fin s → (Fin r → ℕ) → ℕ) (hh : ∀ i, LIndexed r (h i)) :
    LIndexed r (fun a => ∑ i, h i a) := by
  induction s with
  | zero =>
      have hzero : (fun a => ∑ i : Fin 0, h i a) = (fun _ => 0) := by
        funext a
        simp
      rw [hzero]
      exact holzerIndexed_const hb r 0
  | succ s ih =>
      have hpre : LIndexed r (fun a => ∑ i : Fin s, h i.castSucc a) :=
        ih (fun i => h i.castSucc) (fun i => hh i.castSucc)
      have hlast : LIndexed r (fun a => h (Fin.last s) a) :=
        hh (Fin.last s)
      have hadd := hbin r (fun a => ∑ i : Fin s, h i.castSucc a)
        (fun a => h (Fin.last s) a) hpre hlast
      have hsumEq :
          (fun a => ∑ i : Fin (s + 1), h i a) =
            (fun a => (∑ i : Fin s, h i.castSucc a) + h (Fin.last s) a) := by
        funext a
        rw [Fin.sum_univ_castSucc]
      rw [hsumEq]
      exact hadd.1

private theorem holzerIndexDispatch_sum_identity {r s : ℕ}
    (tag : (Fin r → ℕ) → ℕ) (g : Fin s → (Fin r → ℕ) → ℕ)
    (fallback : (Fin r → ℕ) → ℕ) (a : Fin r → ℕ) :
    holzerIndexDispatch tag g fallback a =
      (∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a) +
        (if s ≤ tag a then fallback a else 0) := by
  classical
  unfold holzerIndexDispatch
  by_cases ht : tag a < s
  · simp only [dite_eq_left ht]
    have hsum :
        (∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a) =
          (if tag a = (⟨tag a, ht⟩ : Fin s).val then 1 else 0) *
            g (⟨tag a, ht⟩ : Fin s) a := by
      rw [Finset.sum_eq_single (⟨tag a, ht⟩ : Fin s)]
      · intro i _hi hne
        have hneq : tag a ≠ i.val := by
          intro heq
          exact hne (Fin.ext heq.symm)
        simp [hneq]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hsum]
    have hnotle : ¬ s ≤ tag a := by omega
    simp [hnotle]
  · simp only [dite_eq_right ht]
    have hsum :
        (∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a) = 0 := by
      apply Finset.sum_eq_zero
      intro i _hi
      have hneq : tag a ≠ i.val := by
        intro heq
        exact ht (by omega)
      simp [hneq]
    rw [hsum]
    have hle : s ≤ tag a := by omega
    simp [hle]

private theorem holzerIndexDispatch_fallback_identity {r s : ℕ}
    (tag : (Fin r → ℕ) → ℕ) (fallback : (Fin r → ℕ) → ℕ)
    (a : Fin r → ℕ) :
    (if s ≤ tag a then fallback a else 0) =
      (1 - (if tag a < s then 1 else 0)) * fallback a := by
  by_cases ht : tag a < s
  · have hnotle : ¬ s ≤ tag a := by omega
    simp [ht, hnotle]
  · have hle : s ≤ tag a := by omega
    simp [ht, hle]

/-- Finite dispatch is assembled from equality indicators, products, sums and the default branch (Holzer, Theorem 8). -/
theorem holzerIndexedDispatch_of_arithmetic (hb : HolzerIndexedBasicStatement)
    (hbin : HolzerIndexedBinaryArithmeticStatement) :
    HolzerIndexedDispatchStatement := by
  intro r s tag g fallback htag hg hf
  have hindicator (i : Fin s) :
      LIndexed r (fun a => if tag a = i.val then 1 else 0) := by
    have heq := hbin r tag (fun _ => i.val) htag (holzerIndexed_const hb r i.val)
    exact heq.2.2.2.2.2.2
  have hterm (i : Fin s) :
      LIndexed r (fun a => (if tag a = i.val then 1 else 0) * g i a) := by
    exact (hbin r (fun a => if tag a = i.val then 1 else 0)
      (g i) (hindicator i) (hg i)).2.1
  have hsum : LIndexed r
      (fun a => ∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a) :=
    holzerIndexed_sum hb hbin
      (fun i a => (if tag a = i.val then 1 else 0) * g i a) hterm
  have hlt : LIndexed r (fun a => if tag a < s then 1 else 0) := by
    have h := hbin r tag (fun _ => s) htag (holzerIndexed_const hb r s)
    exact h.2.2.2.2.2.1
  have hcomplement : LIndexed r
      (fun a => 1 - (if tag a < s then 1 else 0)) := by
    exact (hbin r (fun _ => 1) (fun a => if tag a < s then 1 else 0)
      (holzerIndexed_const hb r 1) hlt).2.2.1
  have hgate : LIndexed r
      (fun a => (1 - (if tag a < s then 1 else 0)) * fallback a) := by
    exact (hbin r (fun a => 1 - (if tag a < s then 1 else 0))
      fallback hcomplement hf).2.1
  have hadd := hbin r
    (fun a => ∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a)
    (fun a => (1 - (if tag a < s then 1 else 0)) * fallback a) hsum hgate
  have hfun :
      (fun a => holzerIndexDispatch tag g fallback a) =
        (fun a =>
          (∑ i : Fin s, (if tag a = i.val then 1 else 0) * g i a) +
            ((1 - (if tag a < s then 1 else 0)) * fallback a)) := by
    funext a
    show holzerIndexDispatch tag g fallback a = _
    rw [holzerIndexDispatch_sum_identity, holzerIndexDispatch_fallback_identity]
  have h := hadd.1
  rw [← hfun] at h
  exact h

/-- The complete indexed-arithmetic closure follows from the basic, primitive, composition and search suppliers (Holzer, Theorem 8). -/
theorem holzerIndexedArithmetic_of_suppliers
    (hb : HolzerIndexedBasicStatement) (hp : HolzerIndexedPrimitiveStatement)
    (hc : HolzerIndexedCompositionStatement) (hs : HolzerIndexedSearchStatement) :
    HolzerIndexedArithmeticStatement := by
  let hbin := holzerIndexedBinary_of_primitive hp hc
  exact ⟨hb, hbin, hc, holzerIndexedDispatch_of_arithmetic hb hbin, hs⟩

end Agafonov.Holzer

