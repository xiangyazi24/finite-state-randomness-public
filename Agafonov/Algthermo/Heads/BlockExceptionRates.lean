module
public import Agafonov.Algthermo.SelectorSourceRates
public import Mathlib.Algebra.Order.Floor.Semiring
@[expose] public section

/-!
# Capital rates on a grid with exceptional blocks

The input-side arguments of *Selection-based multi-head Kamae–Weiss*
(§§3.7 and 3.9) use large gains only as an upper bound on exceptional
blocks. The length of their union and the length of the final
incomplete block are each negligible compared with the cutoff.
-/

namespace Agafonov.Algthermo.Heads

open Filter Topology
open scoped BigOperators Classical

private theorem incBound_iterate (u : ℕ → ℝ) (C : ℝ)
    (hstep : ∀ n, u (n+1) ≤ u n+C) (a b : ℕ) (hab : a ≤ b) :
    u b ≤ u a + C*((b-a : ℕ) : ℝ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hstep (a+d)
    rw [Nat.cast_succ]
    change u (a+d+1) ≤ _
    linarith only [ih (Nat.le_add_right a d),h]

private theorem exists_grid_interval {B : ℕ → ℕ} (hB : StrictMono B) {n : ℕ} (hn : B 0 ≤ n) :
    ∃ k, B k ≤ n ∧ n < B (k+1) := by
  have hex : ∃ k, n < B k := ⟨n+1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hB.id_le _)⟩
  let k := Nat.find hex
  have hk : n < B k := Nat.find_spec hex
  have hpos : 0 < k := by
    by_contra! h0
    have he : k=0 := by omega
    rw [he] at hk
    omega
  exact ⟨k-1, le_of_not_gt (Nat.find_min hex (by omega : k-1 < Nat.find hex)),
    by rwa [Nat.sub_add_cancel hpos]⟩

/-- Sublinear exception length and sublinear final block length allow
the small good-block log gain to pass to an upper rate at every prefix.
The grid and the exception predicate can depend on the tape. -/
theorem logRate_of_small_exception_length (u : ℕ → ℝ) (B : ℕ → ℕ) (hB : StrictMono B)
    (bad : ℕ → Prop) (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ n, u (n+1) ≤ u n + C)
    (hbad : Tendsto (fun k : ℕ =>
      (∑ i ∈ Finset.range k, if bad i then ((B (i+1)-B i : ℕ) : ℝ) else 0) / (B k : ℝ))
      atTop (𝓝 0))
    (hlength : Tendsto (fun k : ℕ => ((B (k+1)-B k : ℕ) : ℝ) / (B k : ℝ))
      atTop (𝓝 0))
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ¬ bad k →
      u (B (k+1)) ≤ u (B k) + ε*((B (k+1)-B k : ℕ) : ℝ)) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, u n / (n : ℝ) < c := by
  intro c hc
  let a := c/4
  let e := c/(8*(C+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  let len (k : ℕ) : ℝ := ((B (k+1)-B k : ℕ) : ℝ)
  let charged (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, if bad i then len i else 0
  have hc₀ (k : ℕ) : 0 ≤ charged k := by
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  have hlen (k : ℕ) : len k = (B (k+1) : ℝ) - B k :=
    Nat.cast_sub (hB.monotone (Nat.le_succ k))
  have hcb (k : ℕ) : charged (k+1) = charged k + if bad k then len k else 0 :=
    Finset.sum_range_succ _ k
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hgood a ha)
  let D := max 0 (u (B K))
  have hD : 0 ≤ D := le_max_left _ _
  have hs (k : ℕ) (hk : K ≤ k) : u (B k) ≤ D+a*(B k : ℝ)+C*charged k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hb := mul_nonneg hC (hc₀ K)
      have ha' := mul_nonneg ha.le (Nat.cast_nonneg (B K))
      linarith [le_max_right 0 (u (B K))]
    | succ d ih =>
      let k := K+d
      change u (B (k+1)) ≤ D+a*(B (k+1) : ℝ)+C*charged (k+1)
      have hmon : (B k : ℝ) ≤ B (k+1) := Nat.cast_le.mpr (hB.monotone (Nat.le_succ k))
      have had := mul_le_mul_of_nonneg_left hmon ha.le
      have hi : u (B k) ≤ D+a*(B k : ℝ)+C*charged k := ih (Nat.le_add_right K d)
      rw [hcb]
      by_cases hbk : bad k
      · rw [ite_eq_left hbk, hlen]
        have hb := incBound_iterate u C hstep (B k) (B (k+1)) (hB.monotone (Nat.le_succ k))
        change u (B (k+1)) ≤ u (B k)+C*len k at hb
        rw [hlen] at hb
        linarith
      · rw [ite_eq_right hbk, add_zero]
        have hb := hK k (Nat.le_add_right _ _) hbk
        change u (B (k+1)) ≤ u (B k)+a*len k at hb
        rw [hlen] at hb
        linarith
  have hsmall : ∀ᶠ k : ℕ in atTop,
      charged k / (B k : ℝ) < e ∧ len k / (B k : ℝ) < e := by
    filter_upwards [(tendsto_order.1 hbad).2 e he, (tendsto_order.1 hlength).2 e he] with k h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  let W := max (max K M) 1
  obtain ⟨A,hA⟩ := exists_nat_gt (D/a)
  filter_upwards [eventually_ge_atTop (max (B W) A)] with n hn
  have hnW : B W ≤ n := (le_max_left _ _).trans hn
  obtain ⟨k,hkn,hnk⟩ := exists_grid_interval hB ((hB.monotone (Nat.zero_le W)).trans hnW)
  have hkW : W ≤ k := by
    by_contra! H
    exact (not_le_of_gt hnk) ((hB.monotone (Nat.succ_le_of_lt H)).trans hnW)
  have hkK : K ≤ k := ((le_max_left K M).trans (le_max_left _ 1)).trans hkW
  have hkM : M ≤ k := ((le_max_right K M).trans (le_max_left _ 1)).trans hkW
  have hk1 : 0 < k := Nat.zero_lt_one.trans_le ((le_max_right _ _).trans hkW)
  have hkR : 0 < (B k : ℝ) := Nat.cast_pos.mpr (hk1.trans_le (hB.id_le k))
  have hnR : 0 < (n : ℝ) := hkR.trans_le (Nat.cast_le.mpr hkn)
  have hnN : (B k : ℝ) ≤ n := Nat.cast_le.mpr hkn
  obtain ⟨hcharge,hL⟩ := hM k hkM
  have hcharge' := (div_lt_iff₀ hkR).1 hcharge
  have hL' := (div_lt_iff₀ hkR).1 hL
  have hshort : ((n-B k : ℕ) : ℝ) ≤ len k := by
    dsimp [len]
    exact_mod_cast Nat.sub_le_sub_right hnk.le (B k)
  have hactual := incBound_iterate u C hstep (B k) n hkn
  have hcshort := mul_le_mul_of_nonneg_left hshort hC
  have hCsum := mul_le_mul_of_nonneg_left (add_le_add hcharge'.le hL'.le) hC
  have heC : C*(e+e) ≤ a := by
    dsimp [e,a]
    have hden : 0 < 8*(C+1) := by positivity
    apply (le_of_mul_le_mul_right ?_ hden)
    field_simp [hden.ne']
    nlinarith
  have hrate := mul_le_mul_of_nonneg_right heC hkR.le
  have hAr : (A : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
  have hconst := (div_lt_iff₀ ha).1 (hA.trans_le hAr)
  apply (div_lt_iff₀ hnR).2
  have H := hs k hkK
  have haN := mul_le_mul_of_nonneg_left hnN ha.le
  have hcN : a*(n : ℝ)+a*(n : ℝ)+a*(n : ℝ) < c*n := by
    dsimp [a]
    nlinarith only [mul_pos hc hnR]
  nlinarith only [hactual,hcshort,hCsum,hrate,hconst,H,haN,hcN]

end Agafonov.Algthermo.Heads
