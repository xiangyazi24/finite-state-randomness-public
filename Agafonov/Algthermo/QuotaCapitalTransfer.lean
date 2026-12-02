import Agafonov.Algthermo.QuotaTiming
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic

namespace Agafonov.Algthermo

open Multihead Filter
open scoped Classical

noncomputable section

private theorem retained_attains_below (P : ℕ → Prop) (j : ℕ) :
    ∀ n, j ≤ retained P n → ∃ t ≤ n, retained P t = j := by
  intro n
  induction n with
  | zero =>
      intro hj
      have hz : retained P 0 = 0 := by simp [retained]
      exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
      intro hj
      by_cases h : j ≤ retained P n
      · obtain ⟨t, ht, he⟩ := ih h
        exact ⟨t, by omega, he⟩
      · have hstep := (retainedIntervalBound P n 1).2
        exact ⟨n + 1, le_rfl, by omega⟩

/-- Every output prefix length is realized by a physical cutoff. -/
theorem quotaRetained_surjective (P : ℕ → Prop) (hq : HasQuota P) :
    Function.Surjective (retained P) := by
  intro j
  obtain ⟨n, hn⟩ := quotaRetainedUnbounded P hq j
  obtain ⟨t, _, ht⟩ := retained_attains_below P j n hn
  exact ⟨t, ht⟩

/-- A positive aligned quota gives a global affine upper bound on
physical time in terms of the retained rank. -/
theorem quotaRetained_linear (P : ℕ → Prop) (hq : HasQuota P) :
    ∃ N L : ℕ, 0 < L ∧ ∀ n, n ≤ N + L + retained P n * L := by
  obtain ⟨N, L, k, hk, hL, hw⟩ := quotaRetainedWindow P hq
  refine ⟨N, L, hL, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · let j := (n - N) / L
    have hcount : retained P N + j * k ≤ retained P n := (hw n hn).1
    have hjk : j ≤ j * k := by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left j (show 1 ≤ k by omega))
    have hj : j ≤ retained P n := by omega
    have htime : n - N < (j + 1) * L := by
      simpa [j, Nat.mul_comm] using (Nat.lt_mul_div_succ (n - N) hL)
    rw [Nat.succ_mul] at htime
    have hmul := Nat.mul_le_mul_right L hj
    omega
  · omega

/-- The retained count eventually dominates a positive linear function
with slope at most one. -/
theorem quotaRetained_positiveSlope (P : ℕ → Prop) (hq : HasQuota P) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ T : ℕ, ∀ n ≥ T,
      δ * (n : ℝ) ≤ (retained P n : ℝ) := by
  obtain ⟨N, L, hL, hlin⟩ := quotaRetained_linear P hq
  let d : ℝ := 2 * (L : ℝ)
  have hLreal : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show 1 ≤ L by omega)
  have hd : 0 < d := by
    dsimp only [d]
    exact mul_pos (by norm_num) (zero_lt_one.trans_le hLreal)
  have hdle : 1 ≤ d := by
    calc
      (1 : ℝ) ≤ 2 := by norm_num
      _ = 2 * 1 := by ring
      _ ≤ d := mul_le_mul_of_nonneg_left hLreal (by norm_num)
  have hinv : d⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hd).2 (by simpa only [one_mul] using hdle)
  refine ⟨d⁻¹, inv_pos.mpr hd, hinv, 2 * (N + L), ?_⟩
  intro n hn
  have hraw := hlin n
  have hbig : n ≤ 2 * (retained P n * L) := by omega
  have hcast : (n : ℝ) ≤ 2 * ((retained P n : ℝ) * (L : ℝ)) := by
    exact_mod_cast hbig
  calc
    d⁻¹ * (n : ℝ) = (n : ℝ) / d := by
      rw [div_eq_inv_mul]
    _ ≤ (retained P n : ℝ) := by
      apply (div_le_iff₀ hd).2
      calc
        (n : ℝ) ≤ 2 * ((retained P n : ℝ) * (L : ℝ)) := hcast
        _ = (retained P n : ℝ) * d := by dsimp only [d]; ring

/-- A capital-preserving lift transfers fair-parameter success whenever
all output ranks are attained. -/
theorem quotaSuccess_transfer {b q p h t : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) t)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin p) h)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hq : HasQuota P)
    (hcapital : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (hwin : Success G.finiteNormalizedCapital (output x P)) :
    Success H.finiteNormalizedCapital x := by
  intro B
  obtain ⟨j, hj⟩ := hwin B
  obtain ⟨n, hn⟩ := quotaRetained_surjective P hq j
  refine ⟨n, ?_⟩
  rw [hcapital n, hn]
  exact hj

/-- A successful output gale with a parameter below one gives a
successful input gale with a parameter still strictly below one.
This uses the physical-to-output density, not an equivalence of
adaptive randomness and full dimension. -/
theorem quotaGale_transfer {b q p h t : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) t)
    (H : AdaptiveMultiheadGambler (Fin b) (Fin p) h)
    (x : ℕ → Fin b) (P : ℕ → Prop) (hq : HasQuota P)
    (hcapital : ∀ n, H.finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital (prefixList (output x P) (retained P n)))
    (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) (hslt : s < 1)
    (hwin : Success (G.gale c s) (output x P)) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ Success (H.gale c u) x := by
  obtain ⟨δ, hδ, hδle, T, hT⟩ := quotaRetained_positiveSlope P hq
  let u : ℝ := 1 - (1 - s) * δ
  have hu : 0 ≤ u := by
    apply sub_nonneg.mpr
    calc
      (1 - s) * δ ≤ (1 - s) * 1 :=
        mul_le_mul_of_nonneg_left hδle (sub_nonneg.mpr hslt.le)
      _ = 1 - s := mul_one _
      _ ≤ 1 := sub_le_self _ hs
  have hult : u < 1 := sub_lt_self _ (mul_pos (sub_pos.mpr hslt) hδ)
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (show 1 ≤ b by omega)
  refine ⟨u, hu, hult, ?_⟩
  intro B
  obtain ⟨j, hj, hw⟩ :=
    (success_iff_limsupInfinite (G.gale c s) (output x P)).mp hwin
      B (retained P T + 1)
  obtain ⟨n, hn⟩ := quotaRetained_surjective P hq j
  have hTn : T ≤ n := by
    apply Nat.le_of_not_gt
    intro hbad
    have hm := retainedMonotone P hbad.le
    omega
  have hexp : (s - 1) * (retained P n : ℝ) ≤ (u - 1) * (n : ℝ) := by
    calc
      _ ≤ (s - 1) * (δ * (n : ℝ)) :=
        mul_le_mul_of_nonpos_left (hT n hTn) (sub_nonpos.mpr hslt.le)
      _ = _ := by dsimp only [u]; ring
  have hcompare :
      G.gale c s (prefixList (output x P) (retained P n)) ≤
        H.gale c u (prefixList x n) := by
    simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
      Fintype.card_fin, prefix_length, hcapital n]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hbR hexp)
      (mul_nonneg hc (G.finiteNormalizedCapital_nonneg _))
  refine ⟨n, ?_⟩
  apply le_trans _ hcompare
  rw [hn]
  exact hw

/-- The two adaptive conclusions follow from an exact finite-state
capital compiler with the stated number of heads. The compiler premise
is a machine-level identity, not a normality hypothesis. -/
theorem quotaAdaptiveCapitalTransfer {b g r : ℕ} (hb : 2 ≤ b)
    (hg : 0 < g) (hr : 0 < r) (x : ℕ → Fin b) (P : ℕ → Prop)
    (hq : HasQuota P)
    (hcompiler : ∀ q (G : AdaptiveMultiheadGambler (Fin b) (Fin q) (r - 1)),
      ∃ (p : ℕ) (H : AdaptiveMultiheadGambler (Fin b) (Fin p) (g * r - 1)),
        ∀ n, H.finiteNormalizedCapital (prefixList x n) =
          G.finiteNormalizedCapital (prefixList (output x P) (retained P n))) :
    (DimensionNormal (g * r) x → DimensionNormal r (output x P)) ∧
      (AdaptiveRandom (g * r) x → AdaptiveRandom r (output x P)) := by
  have hgr : 0 < g * r := Nat.mul_pos hg hr
  constructor
  · intro hx
    by_cases hy : DimensionNormal r (output x P)
    · exact hy
    · exfalso
      let y := output x P
      have hle : adim r {y} ≤ 1 := adim_le_one hb hr {y}
      have hlt : adim r {y} < 1 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exact (hy h).elim
      have hne : (adaptiveSuccessParameters r ({y} : Set (ℕ → Fin b))).Nonempty :=
        ⟨2, adaptiveParameters_above_one hb hr {y} (by norm_num)⟩
      change sInf (adaptiveSuccessParameters r ({y} : Set (ℕ → Fin b))) < 1 at hlt
      obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne hlt
      obtain ⟨_, hs0, q, _, G, c, hc, hsuccess⟩ := hs
      obtain ⟨p, H, hH⟩ := hcompiler q G
      obtain ⟨u, hu0, hult, hwin⟩ := quotaGale_transfer hb G H x P hq
        hH c s hc hs0 hslt (hsuccess y (by simp))
      have hp : 0 < p := by
        have h := H.start.isLt
        omega
      have hmem : u ∈ adaptiveSuccessParameters (g * r) {x} := by
        refine ⟨hgr, hu0, p, hp, H, c, hc, ?_⟩
        intro z hz
        have he : z = x := Set.mem_singleton_iff.mp hz
        rw [he]
        exact hwin
      have hbad := adim_le_of_mem hmem
      have he : adim (g * r) {x} = 1 := hx
      rw [he] at hbad
      exact (not_le_of_gt hult) hbad
  · intro hx q G hw
    obtain ⟨p, H, hH⟩ := hcompiler q G
    exact hx p H (quotaSuccess_transfer G H x P hq hH hw)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.quotaRetained_surjective
#print axioms Agafonov.Algthermo.quotaRetained_linear
#print axioms Agafonov.Algthermo.quotaRetained_positiveSlope
#print axioms Agafonov.Algthermo.quotaSuccess_transfer
#print axioms Agafonov.Algthermo.quotaGale_transfer
#print axioms Agafonov.Algthermo.quotaAdaptiveCapitalTransfer
