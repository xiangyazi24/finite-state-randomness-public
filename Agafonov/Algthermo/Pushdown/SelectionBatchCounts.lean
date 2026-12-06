module
public import Agafonov.Algthermo.Pushdown.SelectionMacroBatch
public import Agafonov.Algthermo.LexStageCounts
public import Agafonov.Kamae1973.TypicalWordExpectation
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-! Complete macro batches enumerate the same multiset as all binary words
of the corresponding length. Summing internal occurrence counts therefore
gives the exact uniform expectation, regardless of the enumeration order.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.ContextFreeSelection
open Agafonov.Kamae1973
open scoped BigOperators Classical

noncomputable section

private theorem batch_flatMap_sum {A : Type} (l : List A) (g : A → List ℝ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Any statistic on the binary forward words sums to the complete
binary-word sum. This identity also establishes enumeration multiplicity. -/
theorem macroBatch_binary_sum (j : ℕ) (f : Word → ℝ) :
    ((macroBatch j).map fun l => f (macroWord l)).sum =
      ∑ b : Fin (3*j) → Bit, f (List.ofFn b) := by
  induction j generalizing f with
  | zero => simp [macroBatch, selectionBatchWords, macroWord]
  | succ j ih =>
    change ((macroAlphabet.flatMap fun a => (macroBatch j).map (List.cons a)).map
      (fun l => f (macroWord l))).sum = _
    rw [List.map_flatMap, batch_flatMap_sum]
    calc
      _ = (macroAlphabet.map fun a =>
          ∑ b : Fin (3*j) → Bit, f (List.ofFn a ++ List.ofFn b)).sum := by
        congr 1
        apply List.map_congr_left
        intro a _
        rw [List.map_map]
        exact ih (fun v => f (List.ofFn a ++ v))
      _ = ∑ a : Macro, ∑ b : Fin (3*j) → Bit, f (List.ofFn a ++ List.ofFn b) :=
        macroAlphabet_sum _
      _ = ∑ b : Fin (3+3*j) → Bit, f (List.ofFn b) := by
        calc
          _ = ∑ p : Macro × (Fin (3*j) → Bit), f (List.ofFn p.1 ++ List.ofFn p.2) := by
            rw [Fintype.sum_prod_type]
          _ = _ := by
            simpa only [List.ofFn_fin_append] using
              (Fintype.sum_equiv (Fin.appendEquiv (α := Bit) 3 (3*j))
                (fun p : Macro × (Fin (3*j) → Bit) => f (List.ofFn (Fin.append p.1 p.2)))
                (fun b : Fin (3+3*j) → Bit => f (List.ofFn b)) (fun _ => rfl))
      _ = _ := by rw [show 3+3*j = 3*(j+1) by omega]

/-- A contained padded-window count reads exactly the corresponding
take/drop slice. -/
theorem contained_finiteWordWindow (v : Word) (u r : ℕ) (h : u+r ≤ v.length) :
    finiteWordWindow v u r = (v.drop u).take r := by
  apply List.ext_getElem
  · simp [finiteWordWindow, List.length_take, List.length_drop,
      Nat.min_eq_left (show r ≤ v.length-u by omega)]
  · intro i hi hj
    have hir : i < r := by simpa only [finiteWordWindow, List.length_ofFn] using hi
    have hi' : u+i < v.length := by omega
    simp only [finiteWordWindow, List.getElem_ofFn, List.getElem_take, List.getElem_drop,
      List.getElem?_eq_getElem hi', Option.getD_some]

/-- The previously established uniform internal-count identity applies
to the finite-list internal windows used for reflected stages. -/
theorem finiteWordStartCount_ofFn (L r : ℕ) (u : Fin L → Bit) (w : Fin r → Bit)
    (hr : r ≤ L) :
    finiteWordStartCount (List.ofFn u) (L+1-r) (List.ofFn w) =
      internalOccurrenceCount u w := by
  unfold internalOccurrenceCount finiteWordStartCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [List.length_ofFn]
  change (∑ a ∈ Finset.range (L+1-r),
    if finiteWordWindow (List.ofFn u) a r = List.ofFn w then 1 else 0) =
      ∑ a : Fin (L+1-r),
        if ((List.ofFn u).drop a.val).take r = List.ofFn w then 1 else 0
  rw [Fin.sum_univ_eq_sum_range
    (fun a : ℕ => if ((List.ofFn u).drop a).take r = List.ofFn w then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro a ha
  have har : a+r ≤ L := by have := Finset.mem_range.mp ha; omega
  rw [contained_finiteWordWindow _ _ _ (by simpa using har)]

/-- Uniform binary words: the occurrence count after summing over all
length-L words is exactly the available number of slots times 2^L/2^r. -/
theorem uniform_internal_count_scaled (L : ℕ) (w : Word) (hw : w.length ≤ L) :
    (2 : ℝ)^w.length *
      (∑ b : Fin L → Bit,
        (finiteWordStartCount (List.ofFn b) (L+1-w.length) w : ℝ)) =
      ((L+1-w.length : ℕ) : ℝ)*(2 : ℝ)^L := by
  let r := w.length
  let v : Fin r → Bit := fun i => w.get i
  have hv : List.ofFn v = w := List.ofFn_get w
  have H := finiteExpectation_internalOccurrenceCount fairLaw hw v
  unfold finiteExpectation bernoulliWordLaw at H
  simp only [LetterDistribution.uniform_wordMass, List.length_ofFn, Nat.cast_ofNat] at H
  rw [← Finset.mul_sum] at H
  have hsum : (∑ b : Fin L → Bit,
      (finiteWordStartCount (List.ofFn b) (L+1-w.length) w : ℝ)) =
      ∑ b : Fin L → Bit, (internalOccurrenceCount b v : ℝ) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [← finiteWordStartCount_ofFn L r b v hw, hv]
  rw [hsum]
  have hL : (2 : ℝ)^L ≠ 0 := pow_ne_zero _ (by norm_num)
  have hr : (2 : ℝ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
  change (2 : ℝ)^r * (∑ b : Fin L → Bit, (internalOccurrenceCount b v : ℝ)) =
    ((L+1-r : ℕ) : ℝ)*(2 : ℝ)^L
  field_simp [hL, hr] at H
  linarith only [H]

private theorem batch_sum_cast {A : Type} (l : List A) (f : A → ℕ) :
    ((l.map f).sum : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Interior slots in the forward half of each reflected stage. -/
def macroBatchForwardCount (j : ℕ) (w : Word) : ℕ :=
  ((macroBatch j).map fun l =>
    finiteWordStartCount (macroWord l) (3*j+1-w.length) w).sum

/-- The complete forward batch has the exact scaled uniform internal count. -/
theorem macroBatch_forward_count (j : ℕ) (w : Word) (hw : w.length ≤ 3*j) :
    2^w.length * macroBatchForwardCount j w = (3*j+1-w.length)*8^j := by
  have h := uniform_internal_count_scaled (3*j) w hw
  rw [← macroBatch_binary_sum j
    (fun v => (finiteWordStartCount v (3*j+1-w.length) w : ℝ)), ← batch_sum_cast] at h
  have hp : (2 : ℝ)^(3*j) = (8 : ℝ)^j := by rw [pow_mul]; norm_num
  rw [hp] at h
  exact_mod_cast h

/-- The complete reversed batch has the same uniform internal count. -/
theorem macroBatch_reverse_count (j : ℕ) (w : Word) (hw : w.length ≤ 3*j) :
    2^w.length * ((macroBatch j).map fun l =>
        finiteWordStartCount (macroWord l).reverse (3*j+1-w.length) w).sum =
      (3*j+1-w.length)*8^j := by
  have he : ((macroBatch j).map fun l =>
        finiteWordStartCount (macroWord l).reverse (3*j+1-w.length) w).sum =
      macroBatchForwardCount j w.reverse := by
    unfold macroBatchForwardCount
    simp only [List.length_reverse]
    congr 1
    apply List.map_congr_left
    intro l hl
    have hlen : (macroWord l).length = 3*j := by
      rw [macroWord_length, macroBatch_wordLength j l hl]
    have h := finiteWordStartCount_reverse (macroWord l) w (3*j+1-w.length)
      (by rw [hlen]) (hw.trans_eq hlen.symm)
    rw [hlen, Nat.sub_self,
      show finiteWordStartCount (macroWord l) 0 w.reverse = 0 by
        simp [finiteWordStartCount], Nat.add_zero] at h
    exact h
  rw [he]
  simpa only [List.length_reverse] using macroBatch_forward_count j w.reverse (by simpa using hw)

end
end Agafonov.Algthermo.Pushdown
