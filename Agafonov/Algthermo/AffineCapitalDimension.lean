module
public import Agafonov.Algthermo.AffineGambling
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Capital and fixed-head predimension

Bounded normalized capital excludes success at parameters at most
one. A cofinal exponential capital gain implies success for a
strictly smaller nonnegative parameter.
-/

namespace Agafonov.Algthermo

open Filter Multihead
open scoped BigOperators

noncomputable section

/-- Express a gale at a physical length using normalized stream capital. -/
theorem gale_stream_value {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (c s : ℝ) (n : ℕ) :
    G.gale c s (prefixList x n) =
      (b : ℝ)^((s-1)*(n : ℝ))*(c*G.normalizedCapital x n) := by
  simp only [MultiheadGambler.gale,MultiheadGambler.finiteCapital,
    Fintype.card_fin,prefix_length,G.finiteNormalizedCapital_prefix]

/-- Bounded normalized capital is enough to preclude gale success
at every parameter at most one. -/
theorem not_success_of_bounded_capital {b t q k : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (H : BddAbove (Set.range (G.normalizedCapital x)))
    {c s : ℝ} (hc : 0 ≤ c) (hs : s ≤ 1) :
    ¬ Success (G.gale c s) x := by
  obtain ⟨C,hC⟩ := H
  have hbR : (1 : ℝ) ≤ b := by
    exact_mod_cast (show 1 ≤ b by omega)
  intro Hsuccess
  obtain ⟨n,hn⟩ := Hsuccess (c*C+1)
  have hscale : (b : ℝ)^((s-1)*(n : ℝ)) ≤ 1 := by
    have he : (s-1)*(n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (Nat.cast_nonneg _)
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hbR he
  have hbound : G.gale c s (prefixList x n) ≤ c*C := by
    rw [gale_stream_value]
    calc
      _ ≤ 1*(c*G.normalizedCapital x n) :=
        mul_le_mul_of_nonneg_right hscale
          (mul_nonneg hc (G.normalizedCapital_nonneg x n))
      _ = c*G.normalizedCapital x n := one_mul _
      _ ≤ c*C := mul_le_mul_of_nonneg_left (hC (Set.mem_range_self n)) hc
  have Hbad : c*C+1 ≤ c*C := hn.trans hbound
  exact (not_le_of_gt (lt_add_of_pos_right (c*C) zero_lt_one)) Hbad

/-- If every machine with the fixed head count has bounded normalized
capital, its singleton predimension is one. -/
theorem dimH_eq_one_of_bounded_capitals {b h : ℕ} (hb : 2 ≤ b)
    (hh : 0 < h) (x : ℕ → Fin b)
    (H : ∀ t q (G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1)),
      BddAbove (Set.range (G.normalizedCapital x))) :
    dimH h {x} = 1 := by
  apply le_antisymm (dimH_le_one hb hh {x})
  unfold dimH
  apply le_csInf (parameters_nonempty hb hh {x})
  intro s hs
  obtain ⟨_,_,t,q,_,_,G,c,hc,hSucc⟩ := hs
  by_cases hle : 1 ≤ s
  · exact hle
  · have hnot := not_success_of_bounded_capital hb G x (H t q G)
        hc (le_of_lt (lt_of_not_ge hle))
    exact (hnot (hSucc x (Set.mem_singleton x))).elim

/-- A sequence with cofinal exponential gain cannot be bounded above. -/
theorem exponentialGain_not_bddAbove {d : ℕ → ℝ}
    (H : ExponentialGain d) : ¬ BddAbove (Set.range d) := by
  obtain ⟨c,hc,hgain⟩ := H
  intro Hbound
  obtain ⟨C,hC⟩ := Hbound
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt hc)) (C+1)
  obtain ⟨n,hn,hpow⟩ := hgain N
  have Hbad : C+1 ≤ C := (hN n hn).trans (hpow.trans (hC (Set.mem_range_self n)))
  exact (not_le_of_gt (lt_add_of_pos_right C zero_lt_one)) Hbad

/-- An exponentially gaining fixed-head machine has a successful
gale at a nonnegative parameter strictly below one. -/
theorem exponentialGain_success_parameter {b t q k : ℕ} (hb : 2 ≤ b)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (H : ExponentialGain (G.normalizedCapital x)) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ Success (G.gale 1 s) x := by
  obtain ⟨c,hc,hgain⟩ := H
  have hbR : (1 : ℝ) < b := by
    exact_mod_cast (show 1 < b by omega)
  have hbpos : (0 : ℝ) < b := zero_lt_one.trans hbR
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hlb := Real.log_pos hbR
  have hlc := Real.log_pos hc
  let δ := min (1/2 : ℝ) (Real.log c/(2*Real.log b))
  have hdpos : 0 < δ := lt_min (by norm_num)
    (div_pos hlc (mul_pos (by norm_num) hlb))
  have hdle : δ ≤ (1/2 : ℝ) := min_le_left _ _
  have hdlog : δ*(2*Real.log b) ≤ Real.log c :=
    (le_div_iff₀ (mul_pos (by norm_num) hlb)).mp (min_le_right _ _)
  let s := 1-δ
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact sub_nonneg.mpr (hdle.trans (by norm_num))
  have hs1 : s < 1 := by
    dsimp [s]
    exact sub_lt_self 1 hdpos
  let z := (b : ℝ)^(s-1)
  have hz : 0 < z := Real.rpow_pos_of_pos hbpos _
  have he : 1 < z*c := by
    have Hlog : 0 < Real.log (z*c) := by
      rw [Real.log_mul hz.ne' hcpos.ne']
      change 0 < Real.log ((b : ℝ)^(s-1))+Real.log c
      rw [Real.log_rpow hbpos]
      dsimp [s]
      have hhalf : δ*Real.log b ≤ Real.log c/2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
        calc
          δ*Real.log b*2 = δ*(2*Real.log b) := by ring
          _ ≤ _ := hdlog
      have hh : 0 < Real.log c/2 := div_pos hlc (by norm_num)
      calc
        0 < Real.log c/2 := hh
        _ ≤ (1-δ-1)*Real.log b+Real.log c := by
          calc
            Real.log c/2 = Real.log c-Real.log c/2 := by ring
            _ ≤ Real.log c-δ*Real.log b := sub_le_sub_left hhalf _
            _ = _ := by ring
    rw [← Real.log_one] at Hlog
    exact (Real.log_lt_log_iff zero_lt_one (mul_pos hz hcpos)).mp Hlog
  refine ⟨s,hs0,hs1,?_⟩
  intro B
  obtain ⟨N,hN⟩ := (tendsto_atTop_atTop.mp
    (tendsto_pow_atTop_atTop_of_one_lt he)) B
  obtain ⟨n,hn,hpow⟩ := hgain N
  refine ⟨n,(hN n hn).trans ?_⟩
  rw [gale_stream_value,one_mul,Real.rpow_mul_natCast hbpos.le]
  change (z*c)^n ≤ z^n*G.normalizedCapital x n
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hz.le n)

/-- A cofinal exponential winner at the given head count forces
singleton predimension strictly below one. -/
theorem dimH_lt_one_of_exponentialGain {b h t q : ℕ} (hb : 2 ≤ b)
    (hh : 0 < h)
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) (h-1))
    (x : ℕ → Fin b) (H : ExponentialGain (G.normalizedCapital x)) :
    dimH h {x} < 1 := by
  obtain ⟨s,hs0,hs1,hSucc⟩ := exponentialGain_success_parameter hb G x H
  have hmem : s ∈ successParameters h {x} := by
    refine ⟨hh,hs0,t,q,?_,?_,G,1,zero_le_one,?_⟩
    · have Ht := G.startPosition.isLt
      omega
    · have Hq := G.startBet.isLt
      omega
    · intro y hy
      have E : y = x := Set.mem_singleton_iff.mp hy
      simpa only [E] using hSucc
  exact (dimH_le_of_mem hmem).trans_lt hs1

end
end Agafonov.Algthermo
