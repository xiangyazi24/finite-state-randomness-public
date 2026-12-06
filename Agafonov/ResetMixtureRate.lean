module
public import Agafonov.LowerDivergenceScoreCover
public import Agafonov.BlockCapitalScore
@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal Classical
noncomputable section

/-- The empirical index after N superblocks of M microblocks is NM-1.
A uniform finite score cover and the reset charge give an eventual aligned rate. -/
theorem WeightedGambler.eventual_log_rate_of_reset_score_bound
    {b k J M : ℕ} {α : LetterDistribution b} {Q : Type*}
    (G : WeightedGambler α Q) (x : ℕ → Fin b)
    (β : Fin J → LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hk : 0 < k) (hM : 0 < M) {r a : ℝ}
    (hcharge : Real.log (J : ℝ) < (a-r) * (M : ℝ) * (k : ℝ) * Real.log 2)
    (hcover : ∀ᶠ n in atTop, ∃ j, a <
      (empiricalBlockLaw x k n).logScore (β j) (α.blockLaw k) / (k : ℝ))
    (hbound : ∀ (n : ℕ) (j : Fin J),
      -(n+1 : ℝ) * Real.log (J : ℝ) +
        (((n+1)*M : ℕ) : ℝ) * Real.log 2 *
          (empiricalBlockLaw x k ((n+1)*M-1)).logScore (β j) (α.blockLaw k) ≤
        Real.log (G.capital G.start (prefixList x ((n+1)*(M*k))))) :
    ∀ᶠ n in atTop, r <
      Real.log (G.capital G.start (prefixList x ((n+1)*(M*k)))) /
        ((((n+1)*(M*k) : ℕ) : ℝ) * Real.log 2) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcover
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  have hnM : n+1 ≤ (n+1)*M := Nat.le_mul_of_pos_right (n+1) hM
  obtain ⟨j, hj⟩ := hN ((n+1)*M-1) (by omega)
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  have hmp : (0 : ℝ) < M := by exact_mod_cast hM
  have hnp : (0 : ℝ) < n+1 := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscore := (lt_div_iff₀ hkp).mp hj
  have hc := mul_lt_mul_of_pos_left hcharge hnp
  have hs := mul_lt_mul_of_pos_left hscore (mul_pos (mul_pos hnp hmp) hl)
  have hb := hbound n j
  push_cast at hb ⊢
  apply (lt_div_iff₀ (mul_pos (mul_pos hnp (mul_pos hmp hkp)) hl)).mpr
  nlinarith

end
end Agafonov
