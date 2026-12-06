module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Ordinary capital at padding endpoints

A successful finite-word mass can be observed at the preceding block
end at the cost of a fixed factor.  An endpoint bound on another tape
then transfers ordinary success at the rescaled exponent.

Corollary 4.4.
-/

namespace Agafonov.Algthermo.Pushdown

/-- Ordinary unbounded capital with cofinal witnesses. -/
def cofinalPrefixCapital (m : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ B < (2 : ℝ) ^ (s * (n : ℝ)) * m n

/-- Exact prefix-probability domination at block ends transfers
ordinary gale success to the new clock. -/
theorem cofinalPrefixCapital_of_endpoints
    (m μ : ℕ → ℝ) {s t : ℝ} {q p : ℕ}
    (hq : 0 < q) (hp : 0 < p) (hs : 0 ≤ s)
    (hnonneg : ∀ n, 0 ≤ m n) (hmono : Antitone m)
    (hscale : s * (q : ℝ) = t * (p : ℝ))
    (hend : ∀ k, m (q * k) ≤ μ (p * k))
    (hwin : cofinalPrefixCapital m s) : cofinalPrefixCapital μ t := by
  intro B N
  let C : ℝ := (2 : ℝ) ^ (s * (q : ℝ))
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨n, hn, hw⟩ := hwin (B * C) (q * N)
  let k := n / q
  have hk : N ≤ k := by
    apply (Nat.le_div_iff_mul_le hq).2
    simpa only [Nat.mul_comm] using hn
  have hkn : q*k ≤ n := Nat.mul_div_le n q
  have hnear : n ≤ q*k+q := by
    have hd := Nat.div_add_mod n q
    have hr := Nat.mod_lt n hq
    dsimp only [k]
    omega
  have hreal : (n : ℝ) ≤ (q*k : ℕ) + (q : ℝ) := by exact_mod_cast hnear
  have he : s * (n : ℝ) ≤ s * ((q*k : ℕ) : ℝ) + s * (q : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hreal hs
  have hexp : s * ((q*k : ℕ) : ℝ) = t * ((p*k : ℕ) : ℝ) := by
    push_cast
    rw [← mul_assoc, ← mul_assoc, hscale]
  have hc :
      (2 : ℝ) ^ (s * (n : ℝ)) * m n ≤
        ((2 : ℝ) ^ (t * ((p*k : ℕ) : ℝ)) * μ (p*k)) * C := by
    calc
      _ ≤ (2 : ℝ) ^ (s * ((q*k : ℕ) : ℝ) + s * (q : ℝ)) * m n :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (hnonneg n)
      _ ≤ (2 : ℝ) ^ (s * ((q*k : ℕ) : ℝ) + s * (q : ℝ)) * μ (p*k) :=
        mul_le_mul_of_nonneg_left ((hmono hkn).trans (hend k))
          (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        dsimp only [C]
        ring
  have hpN : N ≤ p*k :=
    hk.trans (by simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ p by omega))
  refine ⟨p*k, hpN, ?_⟩
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h hC.le)) (hw.trans_le hc)

end Agafonov.Algthermo.Pushdown
