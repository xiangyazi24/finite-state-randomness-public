-- Agafonov/Algthermo/QuotaBlockLaw.lean
import Agafonov.Algthermo.QuotaTiming
import Agafonov.PositiveGambler

/-!
# Predictable selection with a prescribed block quota

The remaining number of selections is updated before passing to the
next letter. The proposed decision is a function of the old state.
The normalized block selects a uniform word of the prescribed length
under the uniform law on the entire leader word.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- Select from a complete block with a remaining quota. The selector
state advances on every letter, independently of the decision. -/
def quotaBlockSelect {α : Type*} {Q : Type*} (M : Selector α Q) :
    ℕ → Q → List α → List α
  | _, _, [] => []
  | k, s, a :: w =>
      if quotaDecision k 0 (w.length + 1) (M.keep s) = true then
        a :: quotaBlockSelect M (k - 1) (M.step s a) w
      else quotaBlockSelect M k (M.step s a) w

private theorem quotaBlockTake_pos (k n : ℕ) (p : Bool)
    (h : quotaDecision k 0 (n + 1) p = true) : 0 < k := by
  cases k with
  | zero => simp [quotaDecision] at h
  | succ k => exact Nat.succ_pos k

private theorem quotaBlockSkip_le (k n : ℕ) (p : Bool)
    (hk : k ≤ n + 1)
    (h : ¬ quotaDecision k 0 (n + 1) p = true) : k ≤ n := by
  by_cases he : k = n + 1
  · subst k
    simp [quotaDecision] at h
  · omega

/-- Every complete word, from every starting state, has the required
output length after quota normalization. -/
theorem quotaBlockSelect_length {α : Type*} {Q : Type*}
    (M : Selector α Q) (k : ℕ) (s : Q) (w : List α)
    (hk : k ≤ w.length) : (quotaBlockSelect M k s w).length = k := by
  induction w generalizing k s with
  | nil =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      rfl
  | cons a w ih =>
      have hkn : k ≤ w.length + 1 := hk
      by_cases h : quotaDecision k 0 (w.length + 1) (M.keep s) = true
      · have hp := quotaBlockTake_pos k w.length (M.keep s) h
        have htail : k - 1 ≤ w.length := by omega
        rw [quotaBlockSelect, if_pos h, List.length_cons,
          ih (k - 1) (M.step s a) htail]
        omega
      · rw [quotaBlockSelect, if_neg h]
        exact ih k (M.step s a) (quotaBlockSkip_le k w.length (M.keep s) hkn h)

/-- Normalization changes no selected letter when the original
proposal run already realizes the required block quota. -/
theorem quotaBlockSelect_agrees {α : Type*} {Q : Type*}
    (M : Selector α Q) (k : ℕ) (s : Q) (w : List α)
    (hq : (M.select s w).length = k) :
    quotaBlockSelect M k s w = M.select s w := by
  induction w generalizing k s with
  | nil => rfl
  | cons a w ih =>
      have hrest := M.select_length_le (M.step s a) w
      cases hp : M.keep s with
      | false =>
          have hlen : (M.select (M.step s a) w).length = k := by
            simpa [Selector.select, hp] using hq
          have hagree : quotaDecision k 0 (w.length + 1) (M.keep s) = M.keep s :=
            quotaDecisionAgrees k 0 (w.length + 1) (M.keep s)
              (by simp [hp])
              (by
                rw [hp]
                change k ≤ w.length
                omega)
              (Nat.succ_pos _)
          calc
            quotaBlockSelect M k s (a :: w) =
                quotaBlockSelect M k (M.step s a) w := by
              rw [quotaBlockSelect, hagree, hp]
              exact if_neg (by decide : ¬ (false = true))
            _ = M.select (M.step s a) w := ih k (M.step s a) hlen
            _ = M.select s (a :: w) := by simp [Selector.select, hp]
      | true =>
          have hlen : (M.select (M.step s a) w).length + 1 = k := by
            simpa [Selector.select, hp] using hq
          have ht : (M.select (M.step s a) w).length = k - 1 := by omega
          have hagree : quotaDecision k 0 (w.length + 1) (M.keep s) = M.keep s :=
            quotaDecisionAgrees k 0 (w.length + 1) (M.keep s)
              (by
                rw [hp]
                change 1 ≤ k
                omega)
              (by
                rw [hp]
                change k - 1 ≤ w.length
                omega)
              (Nat.succ_pos _)
          calc
            quotaBlockSelect M k s (a :: w) =
                a :: quotaBlockSelect M (k - 1) (M.step s a) w := by
              rw [quotaBlockSelect, hagree, hp]
              exact if_pos (show true = true from rfl)
            _ = a :: M.select (M.step s a) w :=
              congrArg (List.cons a) (ih (k - 1) (M.step s a) ht)
            _ = M.select s (a :: w) := by simp [Selector.select, hp]

/-- Every real test of the normalized output word has the same
unnormalized expectation as the uniform length-k law, multiplied
by the number of unused leader coordinates. This holds for every
initial state, not just states reached on a designated tape. -/
theorem quotaBlockSelect_sum {b : ℕ} {Q : Type*}
    (M : Selector (Fin b) Q) :
    ∀ n k, k ≤ n → ∀ (s : Q) (f : List (Fin b) → ℝ),
      (∑ w : Fin n → Fin b, f (quotaBlockSelect M k s (List.ofFn w))) =
        (b : ℝ) ^ (n - k) * ∑ v : Fin k → Fin b, f (List.ofFn v) := by
  classical
  intro n
  induction n with
  | zero =>
      intro k hk s f
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      simp [quotaBlockSelect]
  | succ n ih =>
      intro k hk s f
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin b)).sum_comp]
      simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]
      by_cases h : quotaDecision k 0 (n + 1) (M.keep s) = true
      · have hp := quotaBlockTake_pos k n (M.keep s) h
        cases k with
        | zero => omega
        | succ k =>
            have hkn : k ≤ n := by omega
            have hstep (a : Fin b) (w : Fin n → Fin b) :
                quotaBlockSelect M (k + 1) s (a :: List.ofFn w) =
                  a :: quotaBlockSelect M k (M.step s a) (List.ofFn w) := by
              rw [quotaBlockSelect, List.length_ofFn, if_pos h,
                show k + 1 - 1 = k by omega]
            have hsum :
                (∑ v : Fin (k + 1) → Fin b, f (List.ofFn v)) =
                  ∑ a : Fin b, ∑ v : Fin k → Fin b, f (a :: List.ofFn v) := by
              rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin b)).sum_comp]
              simp only [Fintype.sum_prod_type, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_cons]
            simp_rw [hstep]
            calc
              _ = ∑ a : Fin b, (b : ℝ) ^ (n - k) *
                    (∑ v : Fin k → Fin b, f (a :: List.ofFn v)) :=
                Finset.sum_congr rfl (fun a _ =>
                  ih k hkn (M.step s a) (fun u => f (a :: u)))
              _ = (b : ℝ) ^ (n - k) *
                    (∑ a : Fin b, ∑ v : Fin k → Fin b, f (a :: List.ofFn v)) := by
                rw [Finset.mul_sum]
              _ = _ := by
                rw [hsum, show n + 1 - (k + 1) = n - k by omega]
      · have hkn := quotaBlockSkip_le k n (M.keep s) hk h
        have hstep (a : Fin b) (w : Fin n → Fin b) :
            quotaBlockSelect M k s (a :: List.ofFn w) =
              quotaBlockSelect M k (M.step s a) (List.ofFn w) := by
          rw [quotaBlockSelect, List.length_ofFn, if_neg h]
        simp_rw [hstep]
        calc
          _ = ∑ _a : Fin b, (b : ℝ) ^ (n - k) *
                (∑ v : Fin k → Fin b, f (List.ofFn v)) :=
            Finset.sum_congr rfl (fun a _ => ih k hkn (M.step s a) f)
          _ = (b : ℝ) * ((b : ℝ) ^ (n - k) *
                (∑ v : Fin k → Fin b, f (List.ofFn v))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = _ := by
            rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
            ring

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaBlockSelect_length
#print axioms Agafonov.Algthermo.quotaBlockSelect_agrees
#print axioms Agafonov.Algthermo.quotaBlockSelect_sum
