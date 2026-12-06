module
public import Agafonov.Algthermo.SelectorSourceRates
public import Agafonov.Algthermo.AdaptiveAlphabetBalance
public import Mathlib.Data.Nat.Sqrt
@[expose] public section

/-!
# Capital bounds on square blocks

For the shielding argument of *Selection-based multi-head Kamae–Weiss*
(§3.10.1), the block between `j²` and `(j+1)²` is long enough for summable
failure bounds and short enough to interpolate a capital rate bound at
every physical cutoff.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

private theorem upper_increment_iterate (u : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ n, u (n + 1) ≤ u n + B) (j d : ℕ) :
    u (j + d) ≤ u j + B * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hstep (j + d)
    rw [Nat.cast_succ]
    change u (j + d + 1) ≤ _
    linarith

/-- Eventual upper bounds on each square block, together with one upper
bound per step, imply an upper rate bound at every cutoff. -/
theorem squareBlocks_logRate (u : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hstep : ∀ n, u (n + 1) ≤ u n + B)
    (hblocks : ∀ a : ℝ, 0 < a → ∀ᶠ k : ℕ in atTop,
      u ((k + 1) * (k + 1)) ≤ u (k * k) + a * (2 * (k : ℝ) + 1)) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, u n / n < c := by
  intro c hc
  let a := c / 2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hblocks a ha)
  let C := max 0 (u (K*K) - a * (K : ℝ)^2)
  have hC : 0 ≤ C := le_max_left _ _
  have hsq (k : ℕ) (hk : K ≤ k) : u (k*k) ≤ C + a * (k : ℝ)^2 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero =>
      have H : u (K*K) - a * (K : ℝ)^2 ≤ C := le_max_right _ _
      simpa using sub_le_iff_le_add.mp H
    | succ j ih =>
      have h := hK (K+j) (Nat.le_add_right _ _)
      change u ((K+j+1)*(K+j+1)) ≤ C + a * ((K+j+1 : ℕ) : ℝ)^2
      have hI := ih (Nat.le_add_right _ _)
      push_cast at h hI ⊢
      nlinarith only [h, hI]
  obtain ⟨J, hJ⟩ := exists_nat_gt ((C + 2*B) / a)
  let T := max (max 1 K) J
  filter_upwards [eventually_ge_atTop (T*T)] with n hn
  let k := Nat.sqrt n
  have hTk : T ≤ k := Nat.le_sqrt.mpr hn
  have hk0 : 1 ≤ k := (le_max_left (1 : ℕ) K).trans ((le_max_left _ _).trans hTk)
  have hkK : K ≤ k := (le_max_right (1 : ℕ) K).trans ((le_max_left _ _).trans hTk)
  have hkJ : J ≤ k := (le_max_right _ _).trans hTk
  have hm : k*k ≤ n := Nat.sqrt_le n
  have hnext : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hdiff : n-k*k ≤ 2*k := by
    have he : (k+1)*(k+1) = k*k + 2*k + 1 := by ring
    rw [he] at hnext
    omega
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < k)) hm)
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk0
  have hJk : (J : ℝ) ≤ k := by exact_mod_cast hkJ
  have hmR : (k : ℝ)^2 ≤ n := by
    rw [pow_two]
    exact_mod_cast hm
  have hdiffR : ((n-k*k : ℕ) : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hdiff
  have hbase := upper_increment_iterate u B hstep (k*k) (n-k*k)
  rw [Nat.add_sub_of_le hm] at hbase
  have htail : C + B * ((n-k*k : ℕ) : ℝ) < a * (k : ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_left hdiffR hB
    have h2 := mul_le_mul_of_nonneg_left hkR hC
    have h3 := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp (hJ.trans_le hJk))
      (show 0 < (k : ℝ) by linarith)
    nlinarith only [h1, h2, h3]
  have hmain := mul_le_mul_of_nonneg_left hmR ha.le
  apply (div_lt_iff₀ hnR).mpr
  have hs := hsq k hkK
  dsimp [a] at htail hmain hs
  linarith only [hbase, htail, hmain, hs]

/-- To prove full adaptive dimension it suffices to estimate positive-table
log gains on square blocks, even though a winning gale may use other cutoffs. -/
theorem dimensionNormal_of_square_log_gains {h : ℕ} (hh : 0 < h) (x : ℕ → Fin 2)
    (hblocks : ∀ q (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) (h - 1)),
      (∀ s b, 0 < G.bet s b) → ∀ a : ℝ, 0 < a → ∀ᶠ k : ℕ in atTop,
        Real.log (G.finiteNormalizedCapital (prefixList x ((k+1)*(k+1)))) ≤
          Real.log (G.finiteNormalizedCapital (prefixList x (k*k))) + a * (2*(k : ℝ)+1)) :
    DimensionNormal h x := by
  apply dimensionNormal_of_logRate_bound (by decide) hh x
  intro q G hbet
  have hpos (s : Fin q) (b : Fin 2) : 0 < G.factor s b := by
    apply mul_pos (by norm_num [Fintype.card_fin])
    exact_mod_cast hbet s b
  refine squareBlocks_logRate _ (Real.log 2) (Real.log_nonneg (by norm_num)) ?_
    (hblocks q G hbet)
  intro n
  rw [AdaptiveMultiheadGambler.prefixList_snoc', G.finiteNormalizedCapital_snoc,
    G.finiteBetState_prefix, Real.log_mul
      (adaptiveTapeCapital_pos G x (fun _ => hpos _ _) n).ne' (hpos _ _).ne']
  apply add_le_add_right
  apply Real.log_le_log (hpos _ _)
  have h := Finset.single_le_sum (f := fun a => G.factor (G.betState x n) a)
    (fun a _ => G.factor_nonneg _ a) (Finset.mem_univ (x n))
  simpa only [G.sum_factor, Fintype.card_fin, Nat.cast_ofNat] using h

end Agafonov.Algthermo.Heads
