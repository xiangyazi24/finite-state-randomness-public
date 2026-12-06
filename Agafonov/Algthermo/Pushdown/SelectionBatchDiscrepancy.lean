module
public import Agafonov.Algthermo.Pushdown.SelectionBatchCounts
public import Agafonov.Algthermo.Pushdown.SelectionBatchSchedule
public import Agafonov.Algthermo.CutMirrorNormality
@[expose] public section

/-! At most one short boundary portion of each half-word is not determined
by its within-word counts. Thus the complete-batch discrepancy is uniformly
bounded by a constant times the number of words, even when the window
extends outside the batch.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.ContextFreeSelection
open scoped BigOperators Classical

noncomputable section

/-- Agreement on a finite word determines all starts wholly inside it. -/
theorem tape_interior_count (x : Tape) (v w : Word) (a n : ℕ)
    (h : ∀ i < v.length, x (a+i) = (v[i]?).getD 0)
    (hn : n+w.length ≤ v.length+1) :
    cutSegmentCount x w a n = finiteWordStartCount v n w := by
  unfold cutSegmentCount finiteWordStartCount
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t < n := Finset.mem_range.mp ht
  have hword : prefixList (fun z => x (a+t+z)) w.length =
      finiteWordWindow v t w.length := by
    unfold prefixList finiteWordWindow
    congr 1
    funext i
    have hi := i.isLt
    change x (a+t+i.val) = _
    rw [Nat.add_assoc, h _ (by omega)]
  simp [blockIndicator, hword]

/-- On a complete half-word, the only extra starts are the final r-1
positions. They contribute at most one each. -/
theorem tape_word_count_bounds (x : Tape) (v w : Word) (a : ℕ)
    (hw : 0 < w.length) (hv : w.length ≤ v.length)
    (hread : ∀ i < v.length, x (a+i) = (v[i]?).getD 0) :
    let I := finiteWordStartCount v (v.length+1-w.length) w
    I ≤ cutSegmentCount x w a v.length ∧
      cutSegmentCount x w a v.length ≤ I+(w.length-1) := by
  let n := v.length+1-w.length
  have hsplit : n+(w.length-1) = v.length := by dsimp [n]; omega
  have hi := tape_interior_count x v w a n hread (by dsimp [n]; omega)
  have hsum := cutSegmentCount_add x w a n (w.length-1)
  rw [hsplit, hi] at hsum
  have hbound := cutSegmentCount_le_length x w (a+n) (w.length-1)
  change finiteWordStartCount v n w ≤ cutSegmentCount x w a v.length ∧
    cutSegmentCount x w a v.length ≤ finiteWordStartCount v n w + (w.length-1)
  rw [hsum]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hbound _⟩

/-- The sum of interior counts of equal-width words controls the count on
their concatenation, with a boundary charge per word. -/
theorem tape_word_list_count_bounds (x : Tape) (w : Word) (k : ℕ)
    (hw : 0 < w.length) (hr : w.length ≤ k) (vs : List Word)
    (hwidth : ∀ v ∈ vs, v.length = k) (a : ℕ)
    (hread : ∀ i < (vs.flatMap id).length,
      x (a+i) = ((vs.flatMap id)[i]?).getD 0) :
    let I := (vs.map fun v => finiteWordStartCount v (k+1-w.length) w).sum
    I ≤ cutSegmentCount x w a (vs.flatMap id).length ∧
      cutSegmentCount x w a (vs.flatMap id).length ≤ I+vs.length*(w.length-1) := by
  induction vs generalizing a with
  | nil => simp [cutSegmentCount]
  | cons v vs ih =>
    have hv : v.length = k := hwidth v (by simp)
    have hvs : ∀ u ∈ vs, u.length = k :=
      fun u hu => hwidth u (by simp [hu])
    have hvread : ∀ i < v.length, x (a+i) = (v[i]?).getD 0 := by
      intro i hi
      have H := hread i (by
        simp only [List.flatMap_cons, id_eq, List.length_append]
        omega)
      simpa only [List.flatMap_cons, id_eq, List.getElem?_append_left hi] using H
    have hvsread : ∀ i < (vs.flatMap id).length,
        x (a+v.length+i) = ((vs.flatMap id)[i]?).getD 0 := by
      intro i hi
      have H := hread (v.length+i) (by
        simp only [List.flatMap_cons, id_eq, List.length_append]
        omega)
      rw [List.flatMap_cons, id_eq, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at H
      simpa only [Nat.add_assoc] using H
    have hhead := tape_word_count_bounds x v w a hw (hr.trans_eq hv.symm) hvread
    rw [hv] at hhead
    have htail := ih hvs (a+v.length) hvsread
    dsimp only at hhead htail ⊢
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, id_eq,
      List.length_append, List.length_cons, Nat.succ_mul, cutSegmentCount_add]
    rw [hv] at htail ⊢
    omega

/-- The two halves of each reflected word in their actual batch order. -/
def macroBatchHalves (j : ℕ) : List Word :=
  (macroBatch j).flatMap fun l => [macroWord l, (macroWord l).reverse]

theorem macroBatchHalves_flatten (j : ℕ) :
    (macroBatchHalves j).flatMap id = macroBatchWord j := by
  unfold macroBatchHalves macroBatchWord
  generalize macroBatch j = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.flatMap_append, id_eq, List.flatMap_nil,
      List.append_nil, ih, stageWord, List.append_assoc]

theorem macroBatchHalves_length (j : ℕ) :
    (macroBatchHalves j).length = 2*8^j := by
  unfold macroBatchHalves
  have H : ∀ ls : List (List Macro),
      (ls.flatMap fun l => [macroWord l, (macroWord l).reverse]).length =
        2*ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  rw [H, macroBatch_length]

theorem macroBatchHalves_width (j : ℕ) (v : Word) (hv : v ∈ macroBatchHalves j) :
    v.length = 3*j := by
  obtain ⟨l,hl,hv'⟩ := List.mem_flatMap.mp hv
  have hlen : (macroWord l).length = 3*j := by
    rw [macroWord_length, macroBatch_wordLength j l hl]
  simp at hv'
  rcases hv' with rfl | rfl
  · exact hlen
  · simpa only [List.length_reverse] using hlen

private theorem macroBatchHalves_sum (j : ℕ) (f : Word → ℕ) :
    ((macroBatchHalves j).map f).sum =
      ((macroBatch j).map (fun l => f (macroWord l))).sum +
        ((macroBatch j).map (fun l => f (macroWord l).reverse)).sum := by
  unfold macroBatchHalves
  generalize macroBatch j = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    omega

/-- The exact uniform scaled count over all internal starts of both halves. -/
theorem macroBatchHalves_internal (j : ℕ) (w : Word) (hw : w.length ≤ 3*j) :
    2^w.length * ((macroBatchHalves j).map
      (fun v => finiteWordStartCount v (3*j+1-w.length) w)).sum =
      2*8^j*(3*j+1-w.length) := by
  rw [macroBatchHalves_sum, Nat.mul_add]
  change 2^w.length*macroBatchForwardCount j w +
    2^w.length*((macroBatch j).map (fun l =>
      finiteWordStartCount (macroWord l).reverse (3*j+1-w.length) w)).sum = _
  rw [macroBatch_forward_count j w hw, macroBatch_reverse_count j w hw]
  ring

/-- Uniform discrepancy constant for a fixed test word. -/
def macroBatchError (w : Word) : ℕ := 2*(2^w.length*w.length)

/-- Every complete reflected macro batch has the claimed uniform occurrence
discrepancy in any matching tape segment, with arbitrary continuation. -/
theorem macroBatchWord_discrepancy (x : Tape) (w : Word) (a j : ℕ)
    (hread : ∀ i < (macroBatchWord j).length,
      x (a+i) = ((macroBatchWord j)[i]?).getD 0) :
    2^w.length*cutSegmentCount x w a (macroBatchWord j).length ≤
        (macroBatchWord j).length+macroBatchError w*8^j ∧
    (macroBatchWord j).length ≤
        2^w.length*cutSegmentCount x w a (macroBatchWord j).length+
          macroBatchError w*8^j := by
  by_cases he : w.length = 0
  · have E : w = [] := List.length_eq_zero_iff.mp he
    subst w
    simp [cutSegmentCount, blockIndicator, prefixList, macroBatchError]
  have hw : 0 < w.length := Nat.pos_of_ne_zero he
  by_cases hr : w.length ≤ 3*j
  · let I := ((macroBatchHalves j).map
      (fun v => finiteWordStartCount v (3*j+1-w.length) w)).sum
    let C := cutSegmentCount x w a (macroBatchWord j).length
    let E := 2*8^j*(w.length-1)
    let S := 2*8^j*(3*j+1-w.length)
    have hc := tape_word_list_count_bounds x w (3*j) hw hr
      (macroBatchHalves j) (macroBatchHalves_width j) a
      (by simpa only [macroBatchHalves_flatten] using hread)
    rw [macroBatchHalves_flatten, macroBatchHalves_length] at hc
    change I ≤ C ∧ C ≤ I+E at hc
    have hI : 2^w.length*I = S := macroBatchHalves_internal j w hr
    have hL : S+E = (macroBatchWord j).length := by
      rw [macroBatchWord_length]
      dsimp only [S,E]
      rw [← Nat.mul_add, show 3*j+1-w.length+(w.length-1)=3*j by omega]
      ring
    have hE : 2^w.length*E ≤ macroBatchError w*8^j := by
      calc
        _ ≤ 2^w.length*(2*8^j*w.length) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = _ := by unfold macroBatchError; ring
    have he' : E ≤ 2^w.length*E :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hupper := Nat.mul_le_mul_left (2^w.length) hc.2
    rw [Nat.mul_add, hI] at hupper
    have hlower := Nat.mul_le_mul_left (2^w.length) hc.1
    rw [hI] at hlower
    change 2^w.length*C ≤ (macroBatchWord j).length+macroBatchError w*8^j ∧
      (macroBatchWord j).length ≤ 2^w.length*C+macroBatchError w*8^j
    omega
  · have hlen : (macroBatchWord j).length ≤ (2*w.length)*8^j := by
      rw [macroBatchWord_length]
      exact Nat.mul_le_mul_right _ (by omega)
    have hbound := cutSegmentCount_le_length x w a (macroBatchWord j).length
    have H : 2^w.length*(macroBatchWord j).length ≤ macroBatchError w*8^j := by
      calc
        _ ≤ 2^w.length*((2*w.length)*8^j) := Nat.mul_le_mul_left _ hlen
        _ = _ := by unfold macroBatchError; ring
    have H' := (Nat.mul_le_mul_left (2^w.length) hbound).trans H
    have hl := (Nat.le_mul_of_pos_left (macroBatchWord j).length
      (Nat.two_pow_pos w.length)).trans H
    omega

end
end Agafonov.Algthermo.Pushdown
