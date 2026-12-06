module
public import Agafonov.Algthermo.Heads.SelectorGapTails
@[expose] public section

/-!
# The discarded clock of a causal selector

The waiting estimates in *Selection-based multi-head Kamae–Weiss*
(§3.9.1) can be read on the independent discarded stream. A
physical interval containing only discarded cells consumes exactly
one contiguous word of that stream.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- The discarded count after a given physical prefix. -/
def selectorDiscardCount {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) : ℕ :=
  n-(S.select s (selectorCausalWord S s y z n)).length

/-- The discarded count increases by one exactly when the selector
discards the current physical letter. -/
theorem selectorDiscardCount_succ {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (n : ℕ) :
    selectorDiscardCount S s y z (n+1) = selectorDiscardCount S s y z n+
      if S.keep (S.run s (selectorCausalWord S s y z n)) then 0 else 1 := by
  let u := selectorCausalWord S s y z n
  let a := selectorCausalLetter S s y z u
  have hs : (S.select s u).length ≤ n :=
    (S.select_length_le s u).trans_eq (selectorCausalWord_length S s y z n)
  unfold selectorDiscardCount
  rw [selectorCausalWord,Selector.select_append,List.length_append]
  change n+1-((S.select s u).length+(S.select (S.run s u) [a]).length) =
    n-(S.select s u).length+(if S.keep (S.run s u) then 0 else 1)
  cases h : S.keep (S.run s u)
  · simp [Selector.select,h]
    omega
  · simp [Selector.select,h]

/-- The discarded clock is nondecreasing in physical time. -/
theorem selectorDiscardCount_mono {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) : Monotone (selectorDiscardCount S s y z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [selectorDiscardCount_succ]
  exact Nat.le_add_right _ _

/-- Every discarded count below the count at a cutoff has a
first physical time, and the count there is exactly the target. -/
theorem selectorDiscardCount_find {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (y z : ℕ → Fin 2) (d : ℕ) (hex : ∃ n, d ≤ selectorDiscardCount S s y z n) :
    selectorDiscardCount S s y z (Nat.find hex) = d := by
  let T := Nat.find hex
  have hT : d ≤ selectorDiscardCount S s y z T := Nat.find_spec hex
  cases h : T with
  | zero =>
    change selectorDiscardCount S s y z T = d
    rw [h] at hT ⊢
    change d ≤ 0 at hT
    change 0 = d
    omega
  | succ t =>
    have ht : selectorDiscardCount S s y z t < d :=
      lt_of_not_ge (Nat.find_min hex (show t < Nat.find hex by change t < T; omega))
    rw [h,selectorDiscardCount_succ] at hT
    change selectorDiscardCount S s y z T = d
    rw [h,selectorDiscardCount_succ]
    by_cases hb : S.keep (S.run s (selectorCausalWord S s y z t)) = true
    · rw [ite_eq_left hb] at hT ⊢
      omega
    · rw [ite_eq_right hb] at hT ⊢
      omega

/-- A physical span whose read states all discard is the word
starting at its discarded-clock offset. -/
theorem selectorDiscardWord_of_noRetain {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z : ℕ → Fin 2) (N m : ℕ)
    (h : ∀ i < m, S.keep (S.run s (selectorCausalWord S s y z (N+i))) = false) :
    selectorCausalWord S s y z (N+m) =
      selectorCausalWord S s y z N ++
        prefixList (fun j => z (selectorDiscardCount S s y z N+j)) m := by
  let u := selectorCausalWord S s y z N
  let k := (S.select s u).length
  let ys := fun i => y (k+i)
  let zs := fun i => z (N-k+i)
  have hstate (i : ℕ) (hi : i < m) :
      S.keep (S.run (S.run s u) (selectorCausalWord S (S.run s u) ys zs i)) = false := by
    have H := h i hi
    rw [selectorCausalWord_append_boundary,Selector.run_append] at H
    exact H
  rw [selectorCausalWord_append_boundary]
  exact congrArg (fun w => u++w) (selectorCausalWord_of_noRetain S (S.run s u) ys zs m hstate).1

/-- A span with no retentions increments the discarded clock at
each of its steps. -/
theorem selectorDiscardCount_add_of_noRetain {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z : ℕ → Fin 2) (N m : ℕ)
    (h : ∀ i < m, S.keep (S.run s (selectorCausalWord S s y z (N+i))) = false) :
    selectorDiscardCount S s y z (N+m) = selectorDiscardCount S s y z N+m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,selectorDiscardCount_succ,ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h m (Nat.lt_succ_self _)]
    rfl

end Agafonov.Algthermo.Heads
