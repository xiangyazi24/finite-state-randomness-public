module
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Complete finite batches and exact bounds on the sum of path rewards
over all words in a batch.

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

/-- Enumerate words with multiplicity from a finite list of letters. -/
def selectionBatchWords {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun a => (selectionBatchWords alphabet k).map (List.cons a)

/-- Add the rewards of the successive reads along a word. -/
def selectionBatchReward {Q A : Type} (step : Q → A → Q) (reward : Q → A → ℝ) :
    Q → List A → ℝ
  | _, [] => 0
  | q, a :: w => reward q a + selectionBatchReward step reward (step q a) w

private theorem sum_flatten_real {A : Type} (l : List A) (f : A → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_const_real {A : Type} (l : List A) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  rw [show (l.map fun _ : A => c) = List.replicate l.length c from List.map_const]
  simp

/-- The number of words in a full batch is the corresponding power. -/
theorem selectionBatchWords_length {A : Type} (alphabet : List A) (n : ℕ) :
    (selectionBatchWords alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [selectionBatchWords]
  | succ n ih =>
    rw [selectionBatchWords, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [show (alphabet.map fun _ : A => alphabet.length ^ n) =
      List.replicate alphabet.length (alphabet.length ^ n) from List.map_const]
    rw [List.sum_replicate_nat, pow_succ, Nat.mul_comm]

/-- If the sum of one-step rewards is at most the alphabet size times
a real constant, the batch sum is at most the same bound per step and word. -/
theorem selectionBatchReward_sum_le {Q A : Type}
    (alphabet : List A) (step : Q → A → Q) (reward : Q → A → ℝ) (c : ℝ)
    (h : ∀ q, (alphabet.map (reward q)).sum ≤ (alphabet.length : ℝ) * c)
    (n : ℕ) (q : Q) :
    ((selectionBatchWords alphabet n).map (selectionBatchReward step reward q)).sum ≤
      (alphabet.length : ℝ)^n * (n : ℝ) * c := by
  induction n generalizing q with
  | zero => simp [selectionBatchWords, selectionBatchReward]
  | succ n ih =>
    let w := selectionBatchWords alphabet n
    let B : ℝ := (alphabet.length : ℝ)^n
    have hB : 0 ≤ B := pow_nonneg (Nat.cast_nonneg _) _
    have hlen : (w.length : ℝ) = B := by
      simp [w, B, selectionBatchWords_length]
    rw [selectionBatchWords, List.map_flatMap, sum_flatten_real]
    change (alphabet.map fun a => ((w.map (List.cons a)).map
      (selectionBatchReward step reward q)).sum).sum ≤ _
    calc
      _ ≤ (alphabet.map fun a => B * reward q a + B*(n : ℝ)*c).sum := by
        apply List.sum_le_sum
        intro a _
        rw [List.map_map]
        change (w.map fun v => reward q a +
          selectionBatchReward step reward (step q a) v).sum ≤ _
        rw [List.sum_map_add, sum_const_real, hlen]
        exact add_le_add_right (ih (step q a)) _
      _ = B * (alphabet.map (reward q)).sum + (alphabet.length : ℝ)*(B*(n : ℝ)*c) := by
        rw [List.sum_map_add, List.sum_map_mul_left, sum_const_real]
      _ ≤ B * ((alphabet.length : ℝ)*c) + (alphabet.length : ℝ)*(B*(n : ℝ)*c) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (h q) hB) _
      _ = _ := by simp only [B, pow_succ, Nat.cast_succ]; ring


private theorem selectionBatchReward_neg {Q A : Type}
    (step : Q → A → Q) (reward : Q → A → ℝ) (q : Q) (w : List A) :
    selectionBatchReward step (fun q a => -reward q a) q w =
      -selectionBatchReward step reward q w := by
  induction w generalizing q with
  | nil => simp [selectionBatchReward]
  | cons a w ih => simp [selectionBatchReward, ih, add_comm]

private theorem sum_map_neg_real {A : Type} (l : List A) (f : A → ℝ) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  simpa only [neg_one_mul] using List.sum_map_mul_left l f (-1 : ℝ)

/-- A constant alphabet mean gives an exact complete-batch identity. -/
theorem selectionBatchReward_sum_eq {Q A : Type}
    (alphabet : List A) (step : Q → A → Q) (reward : Q → A → ℝ) (c : ℝ)
    (h : ∀ q, (alphabet.map (reward q)).sum = (alphabet.length : ℝ) * c)
    (n : ℕ) (q : Q) :
    ((selectionBatchWords alphabet n).map (selectionBatchReward step reward q)).sum =
      (alphabet.length : ℝ)^n * (n : ℝ) * c := by
  apply le_antisymm (selectionBatchReward_sum_le alphabet step reward c (fun q => (h q).le) n q)
  have hneg (q : Q) : (alphabet.map fun a => -reward q a).sum ≤
      (alphabet.length : ℝ) * (-c) := by
    rw [sum_map_neg_real, h, mul_neg]
  have hb := selectionBatchReward_sum_le alphabet step (fun q a => -reward q a)
    (-c) hneg n q
  have hm : (selectionBatchWords alphabet n).map (selectionBatchReward step (fun q a => -reward q a) q) =
      (selectionBatchWords alphabet n).map (fun w => -selectionBatchReward step reward q w) := by
    congr 1
    funext w
    exact selectionBatchReward_neg step reward q w
  rw [hm, sum_map_neg_real, mul_neg, neg_le_neg_iff] at hb
  exact hb

end Agafonov.Algthermo.Pushdown
