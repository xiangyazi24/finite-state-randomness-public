module
public import Agafonov.Algthermo.Heads.RejoiningWordMix
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite word law of the rejoining chain

The independent block words in the restricted blind separator
(§2.3) can be resampled with fresh auxiliary branch bits. A
finite rejoining calculation preserves the joint word law even
though the two active words depend on the entrance state.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators

/-- Emit resampled words while following the state path of the
original block words. -/
def rejoiningWordList {W Q : Type*} [DecidableEq W]
    (step : Q → W → Q) (u v : Q → W) : Q → List (W × Fin 2) → List W
  | _, [] => []
  | s, p::ps =>
      (rejoiningWordSwitch (u s) (v s) p).1 ::
        rejoiningWordList step u v (step s p.1) ps

/-- An arbitrary test of the emitted word has the same total over
the auxiliary product as a test of a uniformly chosen word, up
to the common multiplicity of the auxiliary bits. -/
theorem rejoiningWordList_uniform_sum {W Q : Type*} [DecidableEq W] [Fintype W]
    (step : Q → W → Q) (u v : Q → W)
    (hne : ∀ s, u s ≠ v s)
    (s : Q) (n : ℕ) (test : List W → ℝ) :
    (∑ w : Fin n → W × Fin 2, test (rejoiningWordList step u v s (List.ofFn w))) =
      (2 : ℝ)^n*∑ w : Fin n → W, test (List.ofFn w) := by
  classical
  induction n generalizing s test with
  | zero => simp [rejoiningWordList]
  | succ n ih =>
    let emit (p : W × Fin 2) := (rejoiningWordSwitch (u s) (v s) p).1
    let F (b : W) := ∑ w : Fin n → W, test (b :: List.ofFn w)
    have left :
        (∑ w : Fin (n+1) → W × Fin 2, test (rejoiningWordList step u v s (List.ofFn w))) =
          ∑ p : W × Fin 2, (2 : ℝ)^n*F (emit p) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => W × Fin 2)).sum_comp
        (fun w => test (rejoiningWordList step u v s (List.ofFn w))),Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro p _
      change (∑ w : Fin n → W × Fin 2,
        test (rejoiningWordList step u v s (List.ofFn (Fin.cons p w)))) = _
      simp only [List.ofFn_cons,rejoiningWordList]
      exact ih (step s p.1) (fun trail => test (emit p :: trail))
    have right : (∑ w : Fin (n+1) → W, test (List.ofFn w)) = ∑ b : W, F b := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => W)).sum_comp (fun w => test (List.ofFn w)),
        Fintype.sum_prod_type]
      change (∑ x : W, ∑ w : Fin n → W, test (List.ofFn (Fin.cons x w))) = _
      simp only [F,List.ofFn_cons]
    rw [left,right,← Finset.mul_sum,rejoiningWord_uniform_sum (hne s) F,pow_succ]
    ring

end Agafonov.Algthermo.Heads
