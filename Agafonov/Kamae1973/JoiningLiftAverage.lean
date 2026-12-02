import Agafonov.Kamae1973.JoiningLiftConstruction
import Agafonov.Kamae1973.ErgodicApproximation

/-!
# Averages of window functions along a limit profile

Kamae (1973), proof of Theorem 2, §4.1 of the proof plan ("use of the given
marginal limit"): a function of the length-`L` windows of `β`, averaged over
the starts below `N`, converges along `S` to its mean under the limit law of
`β`. For the expected pair count of the conditional kernel this mean is
`(L + 1 - k) ν_k(w)` by `expectedPairWordCount_total`.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- A sum of a window function over the starts below `N` is the sum of its
values weighted by the window counts. -/
theorem sum_window_function_eq {C : Type*} [Fintype C] [DecidableEq C]
    (β : ℕ → C) (L N : ℕ) (f : (Fin L → C) → ℝ) :
    ∑ i ∈ Finset.range N, f (wordAt β i L) =
      ∑ c : Fin L → C, f c * (wordCount β (List.ofFn c) N : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise (Finset.range N) (fun i => wordAt β i L)
    (fun i => f (wordAt β i L))]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [wordCount_ofFn_eq_card]
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The average of a window function along `S` tends to its mean under the
limit law of `β` (Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem window_function_average_tendsto {C : Type*} [Fintype C] [DecidableEq C]
    (β : ℕ → C) (S : Set ℕ) (ρ : BlockFamily C) (hβ : IsLimitProfile β S ρ)
    (L : ℕ) (f : (Fin L → C) → ℝ) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f (wordAt β i L)) / (N : ℝ))
      (atTop ⊓ 𝓟 S) (𝓝 (∑ c : Fin L → C, f c * ρ.law L c)) := by
  have heq : (fun N : ℕ => (∑ i ∈ Finset.range N, f (wordAt β i L)) / (N : ℝ)) =
      fun N : ℕ => ∑ c : Fin L → C, f c * empiricalLaw β N L c := by
    funext N
    rw [sum_window_function_eq, Finset.sum_div]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    unfold empiricalLaw
    ring
  rw [heq]
  exact tendsto_finsetSum _ (fun c _ => (hβ.2 L c).const_mul (f c))

/-- The averaged expected pair count of the conditional kernel tends along `S`
to `(L + 1 - k) ν_k(w)` (Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem expectedPairWordCount_average_tendsto
    {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (ν : BlockFamily (A × C)) (β : ℕ → C) (S : Set ℕ)
    (hβ : IsLimitProfile β S (secondMarginal ν))
    (L : ℕ) {k : ℕ} (hkL : k ≤ L) (w : Fin k → A × C) :
    Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range N, expectedPairWordCount ν L (wordAt β i L) w) / (N : ℝ))
      (atTop ⊓ 𝓟 S) (𝓝 (((L + 1 - k : ℕ) : ℝ) * ν.law k w)) := by
  have h := window_function_average_tendsto β S (secondMarginal ν) hβ L
    (fun c => expectedPairWordCount ν L c w)
  rw [← expectedPairWordCount_total ν L hkL w]
  simpa only [mul_comm] using h

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.sum_window_function_eq
#print axioms Agafonov.Kamae1973.window_function_average_tendsto
#print axioms Agafonov.Kamae1973.expectedPairWordCount_average_tendsto
