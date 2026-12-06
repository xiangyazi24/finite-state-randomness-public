module
public import Agafonov.MatrixNormality.UniformWordConcentration
public import Agafonov.Algthermo.NullKernelGroupLaw
public import Agafonov.AdaptiveMultihead
@[expose] public section

/-!
# Concentration for predictable sign weights

The front and rear balances in the restricted blind separator
(§2.4) test fair source signs with coefficients chosen from past
signs. The uniform finite-word Azuma bound applies to each
prescribed replay.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped BigOperators

noncomputable section

/-- A linear reward in signs whose coefficient at each step
depends on the previous signs. -/
def predictableSignReward (coeff : List (Fin 2) → ℝ) :
    List (Fin 2) → List (Fin 2) → ℝ
  | _, [] => 0
  | u, a::w => coeff u*kernelLetterSign a + predictableSignReward coeff (u++[a]) w

private theorem predictableSignReward_append (coeff : List (Fin 2) → ℝ) (u v w : List (Fin 2)) :
    predictableSignReward coeff u (v++w) = predictableSignReward coeff u v +
      predictableSignReward coeff (u++v) w := by
  induction v generalizing u with
  | nil => simp [predictableSignReward]
  | cons a v ih =>
    simp only [List.cons_append,predictableSignReward,ih,List.append_assoc,List.nil_append,add_assoc]

/-- Appending a letter adds its signed reward with the previous
word as the coefficient input. -/
theorem predictableSignReward_snoc (coeff : List (Fin 2) → ℝ)
    (w : List (Fin 2)) (a : Fin 2) :
    predictableSignReward coeff [] (w++[a]) =
      predictableSignReward coeff [] w+coeff w*kernelLetterSign a := by
  rw [predictableSignReward_append]
  simp [predictableSignReward]

/-- A bounded coefficient determined by the strictly earlier
fair letters has an equivalent table on finite prior words. -/
theorem predictableSignReward_of_prefix_coeff (f : (ℕ → Fin 2) → ℕ → ℝ)
    (hf : ∀ x n, |f x n| ≤ 1)
    (h : ∀ x y n, (∀ i < n, x i = y i) → f x n = f y n) :
    ∃ c : List (Fin 2) → ℝ, (∀ u, |c u| ≤ 1) ∧ ∀ x n,
      predictableSignReward c [] (prefixList x n) =
        ∑ i ∈ Finset.range n, f x i*kernelLetterSign (x i) := by
  let c (u : List (Fin 2)) := f (fun i => u[i]?.getD 0) u.length
  refine ⟨c,fun u => hf _ _,?_⟩
  intro x n
  induction n with
  | zero => simp [prefix_zero,predictableSignReward]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc',predictableSignReward_snoc,ih,Finset.sum_range_succ]
    have H : c (prefixList x n) = f x n := by
      unfold c
      rw [prefix_length]
      apply h
      intro i hi
      simp only [prefixList,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]
    rw [H]

/-- Reversing each coefficient reverses the entire predictable reward. -/
theorem predictableSignReward_neg (coeff : List (Fin 2) → ℝ) (u w : List (Fin 2)) :
    predictableSignReward (fun p => -coeff p) u w = -predictableSignReward coeff u w := by
  induction w generalizing u with
  | nil => simp [predictableSignReward]
  | cons a w ih => rw [predictableSignReward,predictableSignReward,ih]; ring

/-- Exponential upper tail for a predictable finite signed test
under the uniform binary word law. -/
theorem predictableSignReward_upper_tail (coeff : List (Fin 2) → ℝ)
    (hc : ∀ u, |coeff u| ≤ 1) (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b) :
    Agafonov.wordProb n (fun w => b < predictableSignReward coeff [] (List.ofFn w)) ≤
      Real.exp (-b^2/(2*(n : ℝ))) := by
  let D := predictableSignReward coeff []
  have hm : Agafonov.IsWordSupermartingale D := by
    intro w
    have he : (∑ a : Fin 2, D (w++[a])) = 2*D w := by
      rw [Fin.sum_univ_two]
      norm_num [D,predictableSignReward_snoc,kernelLetterSign]
      ring
    exact he.le
  have hi (w : List (Fin 2)) (a : Fin 2) : |D (w++[a])-D w| ≤ 1 := by
    dsimp only [D]
    rw [predictableSignReward_snoc,add_sub_cancel_left,abs_mul]
    have ha : |kernelLetterSign a| = 1 := by
      fin_cases a <;> norm_num [kernelLetterSign]
    simpa only [ha,mul_one] using hc w
  simpa [D,predictableSignReward,nsmul_eq_mul] using
    Agafonov.wordSupermartingale_azuma (by decide : 0 < 2) D hm (fun _ => 1)
      (fun _ => by norm_num) hi n hn b hb

end
end Agafonov.Algthermo.Heads
