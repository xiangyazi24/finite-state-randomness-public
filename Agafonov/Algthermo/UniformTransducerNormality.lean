-- Agafonov/Algthermo/UniformTransducerNormality.lean
import Agafonov.Algthermo.AffineCapitalDimension
import Agafonov.ExponentialWinner
import Mathlib.Data.Fintype.Prod

/-!
# Normality under uniform finite transduction

If every state sends the uniform letter law to the uniform output
letter law, the multiplier of a winning output gambler pulls back
to a fair multiplier. The product state reproduces the exact
capital at every macro boundary.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- A finite letter-to-letter transducer with a uniform pushforward
in every state maps normal streams to normal streams. The uniform
pushforward is given by its identity on real-valued letter tests. -/
theorem uniformTransducer_normal {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    {Q : Type} [Fintype Q]
    (step : Q → Fin A → Q) (emit : Q → Fin A → Fin B)
    (huniform : ∀ q (f : Fin B → ℝ),
      (∑ a : Fin A, f (emit q a)) =
        ((A : ℝ) / (B : ℝ)) * ∑ v : Fin B, f v)
    (x : ℕ → Fin A) (hx : IsNormal x) (s : ℕ → Q)
    (hstep : ∀ n, s (n + 1) = step (s n) (x n)) :
    IsNormal (fun n => emit (s n) (x n)) := by
  classical
  let y : ℕ → Fin B := fun n => emit (s n) (x n)
  change IsNormal y
  by_cases hy : IsNormal y
  · exact hy
  · exfalso
    obtain ⟨T, hT, G, c, hc, hgain⟩ :=
      exists_positive_exponential_winner hB y hy
    letI : Fintype T := hT
    have hBn : (B : ℝ) ≠ 0 := by
      exact_mod_cast (show B ≠ 0 by omega)
    let H : NonnegativeGambler (Fin A) (Q × T) :=
      { step := fun q a => (step q.1 a, G.step q.2 (emit q.1 a))
        start := (s 0, G.start)
        factor := fun q a => G.factor q.2 (emit q.1 a)
        factor_nonneg := fun q a => (G.factor_pos q.2 (emit q.1 a)).le
        fair := by
          intro q
          rw [huniform q.1 (G.factor q.2), G.fair]
          simp only [Fintype.card_fin]
          exact div_mul_cancel₀ _ hBn }
    have hstate (n : ℕ) :
        H.run H.start (prefixList x n) =
          (s n, G.run G.start (prefixList y n)) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [AdaptiveMultiheadGambler.prefixList_snoc' x n,
            AdaptiveMultiheadGambler.prefixList_snoc' y n]
          change List.foldl H.step H.start (prefixList x n ++ [x n]) =
            (s (n + 1), List.foldl G.step G.start (prefixList y n ++ [y n]))
          rw [List.foldl_append, List.foldl_append]
          change H.step (H.run H.start (prefixList x n)) (x n) =
            (s (n + 1), G.step (G.run G.start (prefixList y n)) (y n))
          rw [ih, hstep n]
    have hcapital (n : ℕ) :
        H.capital H.start (prefixList x n) =
          G.capital G.start (prefixList y n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [H.capital_prefix_succ, G.capital_prefix_succ, ih, hstate n]
    let D : ℕ → ℝ := fun n => H.capital H.start (prefixList x n)
    have hwin : ∀ N, ∃ n ≥ N, c ^ n < D n := by
      intro N
      obtain ⟨n, hn, hg⟩ := hgain N
      exact ⟨n, hn, by
        change c ^ n < H.capital H.start (prefixList x n)
        rw [hcapital n]
        exact hg⟩
    rcases H.schnorr_stimm_dichotomy hA x hx with
      ⟨N, hconst⟩ | ⟨d, hdpos, hdlt, N, hdecay⟩
    · have he (j : ℕ) : D (N + j) = D N := by
        induction j with
        | zero => rfl
        | succ j ih =>
            exact (hconst (N + j) (by omega)).symm.trans ih
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (D N) hc
      obtain ⟨n, hn, hgn⟩ := hwin (max N M)
      have hNn : N ≤ n := (le_max_left N M).trans hn
      have hMn : M ≤ n := (le_max_right N M).trans hn
      have hEq := he (n - N)
      rw [Nat.add_sub_of_le hNn] at hEq
      rw [hEq] at hgn
      exact (not_lt_of_ge (hM.le.trans (pow_le_pow_right₀ hc.le hMn))) hgn
    · have hd (n : ℕ) : d ^ n ≤ 1 := by
        induction n with
        | zero => simp
        | succ n ih =>
            calc
              d ^ (n + 1) = d ^ n * d := pow_succ _ _
              _ ≤ 1 * d := mul_le_mul_of_nonneg_right ih hdpos.le
              _ ≤ 1 := by simpa only [one_mul] using hdlt.le
      obtain ⟨n, hn, hgn⟩ := hwin N
      have hone : 1 ≤ c ^ n := by
        simpa only [pow_zero] using
          (pow_le_pow_right₀ hc.le (Nat.zero_le n))
      exact (lt_irrefl _) (hgn.trans_le ((hdecay n hn).trans
        ((hd n).trans hone)))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.uniformTransducer_normal
