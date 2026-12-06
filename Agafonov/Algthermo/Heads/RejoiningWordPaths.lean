module
public import Agafonov.Algthermo.Heads.RejoiningWordMix
@[expose] public section

/-!
# State paths and displacement under rejoining resampling

For the erased chain of the restricted blind separator (§2.3),
holding the original block words fixed also fixes the states
and the active indices. The accumulated displacement changes
by one common increment for each active branch bit equal to one.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

/-- Consecutive block states under the original words. -/
def rejoiningBaseState {W Q : Type*} (step : Q → W → Q) (s : Q) (w : ℕ → W) : ℕ → Q
  | 0 => s
  | i+1 => step (rejoiningBaseState step s w i) (w i)

/-- Resample an active block at the state determined by the original words. -/
def rejoiningEmittedWord {W Q : Type*} [DecidableEq W] (step : Q → W → Q)
    (u v : Q → W) (s : Q) (w : ℕ → W) (coin : ℕ → Fin 2) (i : ℕ) : W :=
  let q := rejoiningBaseState step s w i
  (rejoiningWordSwitch (u q) (v q) (w i,coin i)).1

/-- As the two replacement words rejoin, each emitted prefix has
the same exit state as the original prefix. -/
theorem rejoiningEmitted_state_eq {W Q : Type*} [DecidableEq W] (step : Q → W → Q)
    (u v : Q → W) (hjoin : ∀ q, step q (u q) = step q (v q))
    (s : Q) (w : ℕ → W) (coin : ℕ → Fin 2) (i : ℕ) :
    rejoiningBaseState step s (rejoiningEmittedWord step u v s w coin) i =
      rejoiningBaseState step s w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rejoiningBaseState,rejoiningBaseState,ih]
    exact rejoiningWord_exit step _ (hjoin _) (w i) (coin i)

/-- After the block skeleton is fixed, total displacement is a fixed
offset plus the common difference times the active one-bit count. -/
theorem rejoiningEmitted_displacement {W Q : Type*} [DecidableEq W]
    (step : Q → W → Q) (wt : Q → W → ℤ)
    (u v : Q → W) (hjoin : ∀ q, step q (u q) = step q (v q))
    (δ : ℤ) (hδ : ∀ q, wt q (v q)-wt q (u q) = δ)
    (s : Q) (w : ℕ → W) (coin : ℕ → Fin 2) (n : ℕ) :
    let state := rejoiningBaseState step s w
    let active := fun i => w i = u (state i) ∨ w i = v (state i)
    let base := fun i => if active i then wt (state i) (u (state i)) else wt (state i) (w i)
    let emit := rejoiningEmittedWord step u v s w coin
    (∑ i ∈ Finset.range n, wt (rejoiningBaseState step s emit i) (emit i)) =
      (∑ i ∈ Finset.range n, base i) +
        δ*(∑ i ∈ Finset.range n, if active i then ((coin i).val : ℤ) else 0) := by
  intro state active base emit
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rejoiningEmitted_state_eq step u v hjoin s w coin i]
  by_cases h : active i
  · simp only [base,ite_eq_left h]
    change wt (state i) (rejoiningWordSwitch (u (state i)) (v (state i)) (w i,coin i)).1 = _
    rw [rejoiningWord_weight (wt (state i)) h (coin i),hδ]
  · have hu : w i ≠ u (state i) := fun he => h (Or.inl he)
    have hv : w i ≠ v (state i) := fun he => h (Or.inr he)
    simp [base,active,hu,hv,emit,rejoiningEmittedWord,rejoiningWordSwitch,state] 

end Agafonov.Algthermo.Heads
