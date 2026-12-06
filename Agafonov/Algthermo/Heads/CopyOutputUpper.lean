module
public import Agafonov.Algthermo.Heads.CopyPredictionCapital
public import Agafonov.Algthermo.AdaptiveHeadPadding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Upper adaptive dimension of an ordered copy stream

The output of Theorem E in *Selection-based multi-head Kamae–Weiss*
(§3.7) has sublinear prediction mistakes on the odd ranks. By taking
the probability assigned to a prediction arbitrarily close to one,
the normalized log gain approaches half a bit per input letter.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead

/-- A rank-copy stream with a sublinear allowance of exceptional pairs
has adaptive dimension at most one half at every head count of at
least two. -/
theorem rankCopy_adim_le_half (x : ℕ → Fin 2) (F : ℕ → ℕ)
    (hzero : F 0 = 0)
    (hstep : ∀ i, F (i+1) = F i ∨ F (i+1) = F i+1)
    (hcopy : ∀ i, F (i+1) = F i → x (2*i+1) = x (2*(i-F i)))
    (hsparse : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop, (F i : ℝ) ≤ ε*i)
    {h : ℕ} (hh : 2 ≤ h) : adim h {x} ≤ 1/2 := by
  have htwo : adim 2 {x} ≤ 1/2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let s := 1/2 + ε
    have hs : (1/2 : ℝ) < s := by dsimp [s]; linarith
    have ht : (2 : ℝ)^(1-2*s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    obtain ⟨p,hpl,hpu⟩ := exists_rat_btwn ht
    have hpR : 0 < (p : ℝ) := (Real.rpow_pos_of_pos (by norm_num) _).trans hpl
    have hp : 0 ≤ p := by exact_mod_cast hpR.le
    have hp' : p ≤ 1 := by exact_mod_cast hpu.le
    obtain ⟨q,G,hG⟩ := rankCopy_prediction_capital p hp hp'
    let a : ℝ := 2*(p : ℝ)
    let b : ℝ := 2*(1-(p : ℝ))
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; linarith
    let D : ℝ := 2*(s-1)*Real.log 2 + Real.log a
    have hD : 0 < D := by
      have H := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) hpl
      rw [Real.log_rpow (by norm_num)] at H
      unfold D a
      rw [Real.log_mul (by norm_num) hpR.ne']
      linarith
    let c : ℝ := |Real.log b-Real.log a|+1
    have hc : 0 < c := by unfold c; positivity
    have hsparse' := hsparse (D/(2*c)) (div_pos hD (by positivity))
    have hmiss (i : ℕ) : rankCopyMisses x 0 i ≤ F i :=
      rankCopyMisses_le_exceptions x 0 F hzero hstep (by simpa only [Nat.zero_add] using hcopy) i
    have hlog (i : ℕ) :
        Real.log (G.gale 1 s (prefixList x (2*i+1))) =
          (s-1)*Real.log 2 + D*i +
            (rankCopyMisses x 0 i : ℝ)*(Real.log b-Real.log a) := by
      have hm : rankCopyMisses x 0 i ≤ i := rankCopyMisses_le x 0 i
      simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
        Fintype.card_fin, Nat.cast_ofNat, prefix_length, one_mul, hG, ← show a = 2*(p : ℝ) from rfl,
        ← show b = 2*(1-(p : ℝ)) from rfl]
      rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (mul_pos (pow_pos ha _) (pow_pos hb _)).ne',
        Real.log_mul (pow_pos ha _).ne' (pow_pos hb _).ne',
        Real.log_rpow (by norm_num), Real.log_pow, Real.log_pow, Nat.cast_sub hm]
      push_cast
      unfold D
      ring
    have hbound : ∀ᶠ i : ℕ in atTop,
        (s-1)*Real.log 2 + D/2*i ≤ Real.log (G.gale 1 s (prefixList x (2*i+1))) := by
      filter_upwards [hsparse'] with i hi
      have hm : (rankCopyMisses x 0 i : ℝ) ≤ D/(2*c)*i :=
        (Nat.cast_le.mpr (hmiss i)).trans hi
      have hk : -c ≤ Real.log b-Real.log a := by
        unfold c
        linarith [neg_abs_le (Real.log b-Real.log a)]
      have hz : (0 : ℝ) ≤ (rankCopyMisses x 0 i : ℝ) := by positivity
      have hprod := mul_le_mul_of_nonneg_left hk hz
      have hmc := mul_le_mul_of_nonneg_right hm hc.le
      have he : D/(2*c)*(i : ℝ)*c = D/2*i := by field_simp [hc.ne']
      rw [he] at hmc
      rw [hlog]
      linarith
    have hsuccess : Success (G.gale 1 s) x := by
      intro B
      obtain ⟨K,hK⟩ := eventually_atTop.mp hbound
      let A := max 1 B
      have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
      obtain ⟨N,hN⟩ := exists_nat_gt ((Real.log A-(s-1)*Real.log 2)/(D/2))
      let i := max K N
      have hi : (N : ℝ) ≤ i := Nat.cast_le.mpr (le_max_right _ _)
      have hbig := (div_lt_iff₀ (half_pos hD)).mp (hN.trans_le hi)
      have hlogA : Real.log A ≤ Real.log (G.gale 1 s (prefixList x (2*i+1))) := by
        exact (show Real.log A ≤ (s-1)*Real.log 2+D/2*i by linarith).trans (hK _ (le_max_left _ _))
      have hpos : 0 < G.gale 1 s (prefixList x (2*i+1)) := by
        simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
          Fintype.card_fin, Nat.cast_ofNat, one_mul, hG]
        exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (mul_pos (pow_pos ha _) (pow_pos hb _))
      exact ⟨2*i+1, (le_max_right _ _).trans ((Real.log_le_log_iff hA hpos).mp hlogA)⟩
    exact adim_le_of_mem ⟨by decide, by linarith, q, Nat.zero_lt_of_lt G.start.isLt, G,
      1, by norm_num, fun y hy => by rwa [Set.mem_singleton_iff.mp hy]⟩
  exact (adim_antitone_heads (by decide : 2 ≤ 2) (by decide : 0 < 2) hh {x}).trans htwo

end Agafonov.Algthermo.Heads
