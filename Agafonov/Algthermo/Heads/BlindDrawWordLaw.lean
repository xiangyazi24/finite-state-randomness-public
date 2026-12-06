module
public import Agafonov.Algthermo.Heads.BlindUniformDraws
public import Agafonov.Algthermo.Heads.BlindFiniteTargetLaw
public import Agafonov.Algthermo.Heads.FiniteUniformLaw
@[expose] public section

/-!
# Finite uniform draw words for the noisy target

The restricted separator (§2.3) uses a rational copy bias.
Independent uniform finite primitives realize its product
noise weights while supplying an ordinary fair raw target.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

private theorem finiteDrawWord_average {A B : Type*} [Fintype A] [Fintype B]
    (draw : A → B) (p : B → ℝ) (c : ℝ)
    (h : ∀ b, ∑ a : A, (if draw a = b then c else 0) = p b)
    (n : ℕ) (test : (Fin n → B) → ℝ) :
    (∑ a : Fin n → A, c^n*test (fun i => draw (a i))) =
      ∑ b : Fin n → B, (∏ i, p (b i))*test b := by
  let row (b : Fin n → B) (a : Fin n → A) := ∏ i, if draw (a i) = b i then c else 0
  have hrow (b : Fin n → B) : (∑ a : Fin n → A, row b a) = ∏ i, p (b i) := by
    let g (i : Fin n) (x : A) := if draw x = b i then c else 0
    change (∑ a : Fin n → A, ∏ i : Fin n, g i (a i)) = _
    rw [← Fintype.prod_sum g]
    simp only [g,h]
  have hfun (a : Fin n → A) (b : Fin n → B) :
      row b a = if (fun i => draw (a i)) = b then c^n else 0 := by
    by_cases he : (fun i => draw (a i)) = b
    · have H (i : Fin n) : draw (a i) = b i := congrFun he i
      simp only [row,H,ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    · obtain ⟨i,hi⟩ : ∃ i, draw (a i) ≠ b i := by
        by_contra! hAll
        exact he (funext hAll)
      rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  calc
    _ = ∑ a : Fin n → A, ∑ b : Fin n → B, row b a*test b := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [hfun,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    _ = ∑ b : Fin n → B, ∑ a : Fin n → A, row b a*test b := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_mul,hrow]

/-- The uniform primitive word realizes exactly the independent
weighted draw law on copied-target inputs. -/
theorem blindUniformDraw_word_average {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (n : ℕ)
    (test : (Fin n → Bool × Fin 2) → ℝ) :
    (∑ a : Fin n → Fin (2*d), (1/(2*(d : ℝ)))^n*test (fun i => blindUniformDraw k (a i))) =
      ∑ b : Fin n → Bool × Fin 2, (∏ i, blindNoiseWeight ((k : ℝ)/d) (b i))*test b := by
  apply finiteDrawWord_average
  intro b
  have H := blindUniformDraw_weightedSum hd hk (fun a => if a = b then 1 else 0)
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  rw [← H,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all

/-- For each prescribed entrance the target-only test has the
fair binary word probability under the independent finite
source and primitive vectors. -/
theorem blindUniformTarget_wordProb {L n d k : ℕ} (hL : 0 < L) (hd : 0 < d) (hk : k ≤ d)
    (slots : ℕ) (permit : List (Fin 2) → ℕ → Prop) (test : List (Fin 2) → Prop) :
    (∑ src : Fin L → Fin 2, ∑ a : Fin n → Fin (2*d), (1/(2*(d : ℝ)))^n*
      (if test (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src))
        (finiteEmissionDraws (fun i => blindUniformDraw k (a i))) n) then (1/2 : ℝ)^L else 0)) =
      Agafonov.wordProb n (fun a => test (List.ofFn a)) := by
  calc
    _ = ∑ src : Fin L → Fin 2, ∑ v : Fin n → Bool × Fin 2,
        (∏ i, blindNoiseWeight ((k : ℝ)/d) (v i))*
          (if test (causalEmitWord (blindNoisyStep (blindFiniteTargetChoice slots permit src))
            (finiteEmissionDraws v) n) then (1/2 : ℝ)^L else 0) := by
      apply Finset.sum_congr rfl
      intro src _
      exact blindUniformDraw_word_average hd hk n (fun v => if test (causalEmitWord
        (blindNoisyStep (blindFiniteTargetChoice slots permit src)) (finiteEmissionDraws v) n)
        then (1/2 : ℝ)^L else 0)
    _ = _ := blindFiniteTarget_wordProb hL slots n ((k : ℝ)/d) permit test

end
end Agafonov.Algthermo.Heads
