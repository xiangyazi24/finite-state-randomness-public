module
public import Agafonov.Algthermo.Heads.RejoiningWordPaths
public import Agafonov.Algthermo.Heads.RejoiningWordLaw
@[expose] public section

/-!
# Vector and word descriptions of the rejoining resampling

The erased-chain atom estimate of the restricted blind separator
(§2.3) uses the word law to compare measures and the vector law
to count independent active bits. They follow the same state path.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

private theorem rejoiningBaseState_shift {W Q : Type*} (step : Q → W → Q)
    (s : Q) (w : ℕ → W) (i : ℕ) :
    rejoiningBaseState step (step s (w 0)) (fun n => w (n+1)) i =
      rejoiningBaseState step s w (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change step (rejoiningBaseState step (step s (w 0)) (fun n => w (n+1)) i) (w (i+1)) =
        step (rejoiningBaseState step s w (i+1)) (w (i+1))
      rw [ih]

/-- Enumerating the lengths of the original words and auxiliary signs
gives the same emitted list as the vector resampling. -/
theorem rejoiningWordList_eq_vector {W Q : Type*} [DecidableEq W]
    (step : Q → W → Q) (u v : Q → W) (s : Q) (w : ℕ → W) (b : ℕ → Fin 2) (n : ℕ) :
    rejoiningWordList step u v s (List.ofFn (fun i : Fin n => (w i.val,b i.val))) =
      List.ofFn (fun i : Fin n => rejoiningEmittedWord step u v s w b i.val) := by
  induction n generalizing s w b with
  | zero => rfl
  | succ n ih =>
      simp only [List.ofFn_succ,rejoiningWordList]
      congr 1
      have H := ih (step s (w 0)) (fun j => w (j+1)) (fun j => b (j+1))
      refine H.trans (congrArg List.ofFn ?_)
      funext i
      unfold rejoiningEmittedWord
      simp only [Fin.val_succ,rejoiningBaseState_shift]

/-- An additive displacement and a terminal contribution depending
only on the reached state. -/
def rejoiningPathWeight {W Q : Type*} (step : Q → W → Q) (wt : Q → W → ℤ)
    (terminal : Q → ℤ) : Q → List W → ℤ
  | s, [] => terminal s
  | s, a::w => wt s a+rejoiningPathWeight step wt terminal (step s a) w

/-- The additive path weight splits at the start of a fixed suffix. -/
theorem rejoiningPathWeight_append {W Q : Type*} (step : Q → W → Q) (wt : Q → W → ℤ)
    (terminal : Q → ℤ) (s : Q) (u v : List W) :
    rejoiningPathWeight step wt terminal s (u++v) =
      rejoiningPathWeight step wt (fun _ => 0) s u+
        rejoiningPathWeight step wt terminal (u.foldl step s) v := by
  induction u generalizing s with
  | nil => simp [rejoiningPathWeight]
  | cons b u ih =>
    simp only [List.cons_append,List.foldl_cons,rejoiningPathWeight,ih,add_assoc]

/-- A finite vector's path weight is its sum of transition weights
plus the contribution from the terminal state. -/
theorem rejoiningPathWeight_vector {W Q : Type*} (step : Q → W → Q) (wt : Q → W → ℤ)
    (terminal : Q → ℤ) (s : Q) (w : ℕ → W) (n : ℕ) :
    rejoiningPathWeight step wt terminal s (List.ofFn (fun i : Fin n => w i.val)) =
      (∑ i ∈ Finset.range n, wt (rejoiningBaseState step s w i) (w i)) +
        terminal (rejoiningBaseState step s w n) := by
  induction n generalizing s w with
  | zero => simp [rejoiningPathWeight,rejoiningBaseState]
  | succ n ih =>
      simp only [List.ofFn_succ,rejoiningPathWeight,Fin.val_succ,Fin.val_zero]
      have H := ih (step s (w 0)) (fun j => w (j+1))
      rw [H,Finset.sum_range_succ']
      simp only [rejoiningBaseState_shift,rejoiningBaseState,add_comm,add_left_comm]

end Agafonov.Algthermo.Heads
