module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Mixing two rejoining finite words

The local-time estimate in the restricted blind separator (§2.3)
uses two words of the same length and exit state. An independent
fair bit can resample the choice whenever the original fair word
is one of the two. Swapping the original branch with that bit is
a permutation, so it preserves the uniform word law.
-/

namespace Agafonov.Algthermo.Heads

/-- The pair switch exchanges the branch encoded by an active word
with the extra fair bit and fixes every inactive input. -/
def rejoiningWordSwitch {W : Type*} [DecidableEq W] (u v : W) (p : W × Fin 2) : W × Fin 2 :=
  if p.1 = u then (if p.2 = 0 then u else v,0)
  else if p.1 = v then (if p.2 = 0 then u else v,1)
  else p

theorem rejoiningWordSwitch_involutive {W : Type*} [DecidableEq W]
    {u v : W} (h : u ≠ v) : Function.Involutive (rejoiningWordSwitch u v) := by
  rintro ⟨w,b⟩
  have h' : v ≠ u := Ne.symm h
  by_cases hu : w = u
  · subst w
    fin_cases b
    · simp [rejoiningWordSwitch]
    · simp [rejoiningWordSwitch,h']
  · by_cases hv : w = v
    · subst w
      fin_cases b <;> simp [rejoiningWordSwitch,h']
    · simp [rejoiningWordSwitch,hu,hv]

/-- The pair switch is a permutation of the original word and bit. -/
def rejoiningWordPermutation {W : Type*} [DecidableEq W]
    {u v : W} (h : u ≠ v) : W × Fin 2 ≃ W × Fin 2 :=
  (rejoiningWordSwitch_involutive h).toPerm _

/-- Summing any test of the emitted word gives the same value as
testing the original word, with one summand for each auxiliary bit. -/
theorem rejoiningWord_uniform_sum {W : Type*} [DecidableEq W] [Fintype W]
    {u v : W} (h : u ≠ v) (test : W → ℝ) :
    (∑ p : W × Fin 2, test (rejoiningWordSwitch u v p).1) = 2*∑ w : W, test w := by
  rw [show (∑ p : W × Fin 2, test (rejoiningWordSwitch u v p).1) =
    ∑ p : W × Fin 2, test p.1 from
      (rejoiningWordPermutation h).sum_comp (fun p => test p.1)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (∑ _ : Fin 2, test w) = 2*test w
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,two_nsmul,two_mul]

/-- At a fixed entrance the resampling does not alter the exit state.
This makes the entrance path independent of the branch bits. -/
theorem rejoiningWord_exit {W Q : Type*} [DecidableEq W]
    (run : Q → W → Q) (s : Q) {u v : W} (h : run s u = run s v) (w : W) (b : Fin 2) :
    run s (rejoiningWordSwitch u v (w,b)).1 = run s w := by
  by_cases hu : w = u
  · subst w
    fin_cases b <;> simp [rejoiningWordSwitch,h]
  · by_cases hv : w = v
    · subst w
      fin_cases b <;> simp [rejoiningWordSwitch,hu,h]
    · simp [rejoiningWordSwitch,hu,hv]

/-- At an active block, the emitted weight is the lower branch
weight plus the common signed difference times the branch indicator. -/
theorem rejoiningWord_weight {W : Type*} [DecidableEq W]
    (weight : W → ℤ) {u v w : W} (h : w = u ∨ w = v) (b : Fin 2) :
    weight (rejoiningWordSwitch u v (w,b)).1 =
      weight u + (weight v-weight u)*(b.val : ℤ) := by
  rcases h with rfl | rfl
  · fin_cases b <;> simp [rejoiningWordSwitch]
  · by_cases hv : w = u
    · rw [hv]
      fin_cases b <;> simp [rejoiningWordSwitch]
    · fin_cases b <;> simp [rejoiningWordSwitch,hv]

end Agafonov.Algthermo.Heads
