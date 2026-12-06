module
public import Agafonov.Algthermo.Pushdown.SelectionBatchReward
public import Agafonov.Algthermo.MirrorSelectionCounts
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! Exact averages of the reflected-macro selection rewards over complete
batches. The cancellation of the selected excess uses a coordinate flip,
and the pop reward has at most one successful letter at every stack.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.ContextFreeSelection
open scoped BigOperators Classical

noncomputable section

/-- Enumerate every length-three macro once. -/
def macroAlphabet : List Macro := List.ofFn (Fintype.equivFin Macro).symm

/-- Enumerate every word of the specified macro length once. -/
def macroBatch (j : ℕ) : List (List Macro) := selectionBatchWords macroAlphabet j

theorem macroAlphabet_card : Fintype.card Macro = 8 := by
  norm_num [Macro, MirrorMacroBlock, Bit, Fintype.card_fun]

theorem macroAlphabet_length : macroAlphabet.length = 8 := by
  rw [macroAlphabet, List.length_ofFn, macroAlphabet_card]

theorem macroBatch_length (j : ℕ) : (macroBatch j).length = 8 ^ j := by
  rw [macroBatch, selectionBatchWords_length, macroAlphabet_length]

/-- Every listed word has the advertised length. -/
theorem macroBatch_wordLength (j : ℕ) (w : List Macro) (hw : w ∈ macroBatch j) :
    w.length = j := by
  induction j generalizing w with
  | zero =>
    simp [macroBatch, selectionBatchWords] at hw
    simp [hw]
  | succ j ih =>
    change w ∈ macroAlphabet.flatMap (fun a => (macroBatch j).map (List.cons a)) at hw
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    simp only [List.length_cons, ih v hv]

/-- Translate the alphabet list sum to a sum over the finite alphabet. -/
theorem macroAlphabet_sum (f : Macro → ℝ) :
    (macroAlphabet.map f).sum = ∑ a : Macro, f a := by
  rw [macroAlphabet, List.map_ofFn, List.sum_ofFn]
  exact Fintype.sum_equiv (Fintype.equivFin Macro).symm _ _ (fun _ => rfl)

/-- Toggle one bit without changing any other coordinate. -/
def macroFlip (i : Fin 3) (a : Macro) : Macro :=
  fun j => if j = i then (a j).rev else a j

theorem macroFlip_involutive (i : Fin 3) : Function.Involutive (macroFlip i) := by
  intro a
  funext j
  by_cases h : j = i <;> simp [macroFlip, h, Fin.rev_rev]

/-- The uniform alphabet has four zero bits at each specified coordinate. -/
theorem macroCoordinateZero_sum (i : Fin 3) :
    (∑ a : Macro, if a i = 0 then (1 : ℝ) else 0) = 4 := by
  let f : Macro → ℝ := fun a => if a i = 0 then 1 else 0
  let e : Macro ≃ Macro := (macroFlip_involutive i).toPerm
  have he : (∑ a : Macro, f a) = ∑ a : Macro, f (e a) :=
    (Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)).symm
  have hpair (a : Macro) : f a + f (e a) = 1 := by
    change f a + f (macroFlip i a) = 1
    simp only [f, macroFlip]
    have hb : a i = 0 ∨ a i = 1 := by
      have h := (a i).isLt
      have h' : (a i).val = 0 ∨ (a i).val = 1 := by omega
      exact h'.imp Fin.ext Fin.ext
    rcases hb with hb | hb <;> rw [hb] <;> norm_num [Fin.rev]
  have hs : (∑ a : Macro, f a) + (∑ a : Macro, f (e a)) = 8 := by
    rw [← Finset.sum_add_distrib]
    simp only [hpair, Finset.sum_const, Finset.card_univ, macroAlphabet_card]
    norm_num
  change (∑ a : Macro, f a) = 4
  linarith only [hs, he]

/-- State change of one completed macro. -/
def macroRewardStep (s : List Macro) (a : Macro) : List Macro :=
  (mirrorMacroStep macroWordReverse a s).1

/-- Count the pop (rather than the change in stack height). -/
def macroPopReward (s : List Macro) (a : Macro) : ℝ :=
  ((mirrorMacroStep macroWordReverse a s).2.toNat : ℝ)

/-- The reward for a selected first bit is its zero-minus-one excess. -/
def macroExcessReward (s : List Macro) (a : Macro) : ℝ :=
  if keepStack s then 2 * (if a 0 = 0 then 1 else 0) - 1 else 0

/-- The last-bit-zero indicator is independent of the stack. -/
def macroEndReward (_ : List Macro) (a : Macro) : ℝ :=
  if a (2 : Fin 3) = 0 then 1 else 0

theorem macroPopReward_mean (s : List Macro) :
    (macroAlphabet.map (macroPopReward s)).sum ≤ (macroAlphabet.length : ℝ) * (1/8) := by
  rw [macroAlphabet_sum, macroAlphabet_length]
  norm_num
  cases s with
  | nil => simp [macroPopReward, mirrorMacroStep]
  | cons b t =>
    have h (a : Macro) : macroPopReward (b :: t) a =
        if a = macroWordReverse b then 1 else 0 := by
      have E : b = macroWordReverse a ↔ a = macroWordReverse b := by
        constructor
        · intro ha
          rw [ha, macroWordReverse_involutive]
        · intro ha
          rw [ha, macroWordReverse_involutive]
      by_cases ha : a = macroWordReverse b
      · have hb : some b = (some (macroWordReverse a) : Option Macro) := congrArg some (E.mpr ha)
        simp only [ite_eq_left ha]
        calc
          _ = (Bool.true.toNat : ℝ) :=
            congrArg (fun p : List Macro × Bool => (p.2.toNat : ℝ)) (ite_eq_left hb)
          _ = 1 := by norm_num
      · have hn : (some b : Option Macro) ≠ some (macroWordReverse a) :=
          fun hb => ha (E.mp (Option.some.inj hb))
        simp only [ite_eq_right ha]
        calc
          _ = (Bool.false.toNat : ℝ) :=
            congrArg (fun p : List Macro × Bool => (p.2.toNat : ℝ)) (ite_eq_right hn)
          _ = 0 := by norm_num
    simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]

theorem macroExcessReward_mean (s : List Macro) :
    (macroAlphabet.map (macroExcessReward s)).sum = (macroAlphabet.length : ℝ) * 0 := by
  rw [macroAlphabet_sum, macroAlphabet_length]
  by_cases hs : keepStack s = true
  · simp only [macroExcessReward, hs, ite_true, Finset.sum_sub_distrib,
      ← Finset.mul_sum, macroCoordinateZero_sum, Finset.sum_const, Finset.card_univ,
      macroAlphabet_card]
    norm_num
  · have hfalse : keepStack s = false := Bool.eq_false_of_not_eq_true hs
    simp [macroExcessReward, hfalse]

theorem macroEndReward_mean (s : List Macro) :
    (macroAlphabet.map (macroEndReward s)).sum = (macroAlphabet.length : ℝ) * (1/2) := by
  rw [macroAlphabet_sum, macroAlphabet_length]
  change (∑ a : Macro, if a (2 : Fin 3) = 0 then (1 : ℝ) else 0) = _
  rw [macroCoordinateZero_sum]
  norm_num

theorem macroPopReward_path (s l : List Macro) :
    selectionBatchReward macroRewardStep macroPopReward s l = (macroPops s l : ℝ) := by
  induction l generalizing s with
  | nil => simp [selectionBatchReward, macroPops]
  | cons a l ih =>
    rw [selectionBatchReward, ih, macroPops_cons, Nat.cast_add]
    rfl

/-- The bit emitted before a macro read has the indicated excess. -/
theorem macroExcessReward_emitted (s : List Macro) (a : Macro) :
    macroExcessReward s a = (excess (emitted s a) : ℝ) := by
  by_cases hs : keepStack s = true
  · by_cases ha : a 0 = 0 <;> norm_num [macroExcessReward, emitted, hs, excess, ha]
  · simp [macroExcessReward, emitted, hs, excess]

theorem macroExcessReward_path (s l : List Macro) :
    selectionBatchReward macroRewardStep macroExcessReward s l =
      (excess (macroSelected s l) : ℝ) := by
  induction l generalizing s with
  | nil => simp [selectionBatchReward, macroSelected, excess]
  | cons a l ih =>
    rw [selectionBatchReward, ih, macroExcessReward_emitted]
    unfold macroRewardStep
    rw [macroSelected, excess_append, Int.cast_add]

theorem macroEndReward_path (s l : List Macro) :
    selectionBatchReward macroRewardStep macroEndReward s l = (endsZero l : ℝ) := by
  induction l generalizing s with
  | nil => simp [selectionBatchReward, endsZero]
  | cons a l ih =>
    rw [selectionBatchReward, ih]
    by_cases h : a (2 : Fin 3) = 0 <;>
      simp [macroEndReward, endsZero, h, add_comm]

/-- At most one eighth of the forward reads, in aggregate, are pops. -/
theorem macroBatch_pops (j : ℕ) :
    ((macroBatch j).map (fun w => (macroPops [] w : ℝ))).sum ≤
      (8 : ℝ)^j * (j : ℝ) / 8 := by
  have h := selectionBatchReward_sum_le macroAlphabet macroRewardStep macroPopReward
    (1/8) macroPopReward_mean j []
  have hm : selectionBatchReward macroRewardStep macroPopReward [] =
      fun w => (macroPops [] w : ℝ) := funext (macroPopReward_path [])
  rw [← macroBatch, hm, macroAlphabet_length] at h
  convert h using 1; ring

/-- The aggregate selected excess on the forward half is zero. -/
theorem macroBatch_firstExcess (j : ℕ) :
    ((macroBatch j).map firstExcess).sum = 0 := by
  have h := selectionBatchReward_sum_eq macroAlphabet macroRewardStep macroExcessReward
    0 macroExcessReward_mean j []
  have hm : selectionBatchReward macroRewardStep macroExcessReward [] =
      firstExcess := funext (macroExcessReward_path [])
  rw [← macroBatch, hm, mul_zero] at h
  exact h

/-- Exactly half the forward macros end in zero across the whole batch. -/
theorem macroBatch_endsZero (j : ℕ) :
    ((macroBatch j).map (fun w => (endsZero w : ℝ))).sum =
      (8 : ℝ)^j * (j : ℝ) / 2 := by
  have h := selectionBatchReward_sum_eq macroAlphabet macroRewardStep macroEndReward
    (1/2) macroEndReward_mean j []
  have hm : selectionBatchReward macroRewardStep macroEndReward [] =
      fun w => (endsZero w : ℝ) := funext (macroEndReward_path [])
  rw [← macroBatch, hm, macroAlphabet_length] at h
  convert h using 1; ring

/-- Total selected length in a complete reflected batch. -/
def macroBatchSelectedLength (j : ℕ) : ℝ :=
  ((macroBatch j).map (fun w => ((stageOutput w).length : ℝ))).sum

/-- Total selected zeros in a complete reflected batch. -/
def macroBatchSelectedZeros (j : ℕ) : ℝ :=
  ((macroBatch j).map (fun w => ((stageOutput w).count 0 : ℝ))).sum

/-- The complete batch has uniformly bounded stage lengths. -/
theorem macroBatch_selectedLength_le (j : ℕ) :
    macroBatchSelectedLength j ≤ 2 * (j : ℝ) * (8 : ℝ)^j := by
  unfold macroBatchSelectedLength
  calc
    _ ≤ ((macroBatch j).map fun _ => 2 * (j : ℝ)).sum := by
      apply List.sum_le_sum
      intro w hw
      have h := (stage_selection_counts w).2.1
      rw [macroBatch_wordLength j w hw] at h
      exact_mod_cast h
    _ = _ := by
      rw [show (macroBatch j).map (fun _ => 2 * (j:ℝ)) = List.replicate (macroBatch j).length (2 * (j:ℝ)) from List.map_const]
      rw [List.sum_replicate, macroBatch_length]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- Every complete reflected batch selects at least three eighths of a bit
per forward macro, and its selected zeros have relative frequency at least
nine sixteenths. No per-word good-event assumption is needed. -/
theorem macroBatch_selection_rates (j : ℕ) :
    (3/8 : ℝ) * (j : ℝ) * (8 : ℝ)^j ≤ macroBatchSelectedLength j ∧
    9 * macroBatchSelectedLength j ≤ 16 * macroBatchSelectedZeros j := by
  have hp := macroBatch_pops j
  have he := macroBatch_endsZero j
  have hd := macroBatch_firstExcess j
  have hm := macroBatch_selectedLength_le j
  have h0 : ((macroBatch j).map (fun w => (endsZero w : ℝ))).sum ≤
      macroBatchSelectedLength j + ((macroBatch j).map (fun w => (macroPops [] w : ℝ))).sum := by
    unfold macroBatchSelectedLength
    rw [← List.sum_map_add]
    apply List.sum_le_sum
    intro w _
    exact_mod_cast (stage_selection_counts w).1
  have h1 : ((macroBatch j).map (fun w => (endsZero w : ℝ))).sum +
      ((macroBatch j).map firstExcess).sum + macroBatchSelectedLength j ≤
      2 * macroBatchSelectedZeros j +
        2 * ((macroBatch j).map (fun w => (macroPops [] w : ℝ))).sum := by
    unfold macroBatchSelectedZeros macroBatchSelectedLength
    rw [← List.sum_map_add, ← List.sum_map_add, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left, ← List.sum_map_add]
    apply List.sum_le_sum
    intro w _
    have h := (stage_selection_counts w).2.2
    have h' : ((endsZero w : ℤ) : ℝ) + (excess (macroSelected [] w) : ℝ) -
        2 * ((macroPops [] w : ℤ) : ℝ) ≤ (excess (stageOutput w) : ℝ) := by
      exact_mod_cast h
    push_cast [excess] at h'
    unfold firstExcess
    unfold excess
    push_cast
    linarith only [h']
  constructor <;> linarith only [hp, he, hd, hm, h0, h1]

end
end Agafonov.Algthermo.Pushdown
