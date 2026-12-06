module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Chebyshev bounds for channel increments

In the channel-rate argument of §4 of *Partition functions of finite-state
energies and loss of normality*, a linearly growing second moment makes
the probability of a linear-scale deviation tend to zero.
-/

namespace Agafonov.Algthermo.Energy

/-- The weight outside a deviation threshold is bounded by the second
moment divided by the squared threshold. -/
theorem discreteChebyshev {Ω : Type*} (q X : Ω → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : Summable (fun x => q x * (X x)^2)) {r : ℝ} (hr : 0 < r) :
    (∑' x, if r ≤ |X x| then q x else 0) ≤ (∑' x, q x * (X x)^2) / r^2 := by
  classical
  let g (x : Ω) := if r ≤ |X x| then q x else 0
  have h0 (x : Ω) : 0 ≤ g x := by
    unfold g
    split_ifs <;> first | exact hq x | exact le_rfl
  have hle (x : Ω) : g x ≤ (q x * (X x)^2) / r^2 := by
    unfold g
    split_ifs with hx
    · apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
      have hsq : r^2 ≤ (X x)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hr.le hx 2
      exact mul_le_mul_of_nonneg_left hsq (hq x)
    · exact div_nonneg (mul_nonneg (hq x) (sq_nonneg _)) (sq_nonneg _)
  have hdom := hs.div_const (r^2)
  have hg := hdom.of_nonneg_of_le h0 hle
  exact (hg.tsum_le_tsum hle hdom).trans_eq tsum_div_const

/-- An \(O(n)\) second moment bounds the \(n\)-scaled deviation
probability by a constant times \(1/n\). -/
theorem channelDeviation_le_inv_count {Ω : Type*} (q X : Ω → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : Summable (fun x => q x * (X x)^2)) (n : ℕ) (hn : 0 < n)
    (V ε : ℝ) (hε : 0 < ε) (hV : (∑' x, q x * (X x)^2) ≤ (n : ℝ) * V) :
    (∑' x, if ε * n ≤ |X x| then q x else 0) ≤ V / (ε^2 * n) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (ε * (n : ℝ))^2 := sq_pos_of_pos (mul_pos hε hnR)
  calc
    _ ≤ (∑' x, q x * (X x)^2) / (ε * (n : ℝ))^2 :=
      discreteChebyshev q X hq hs (mul_pos hε hnR)
    _ ≤ ((n : ℝ) * V) / (ε * (n : ℝ))^2 :=
      div_le_div_of_nonneg_right hV hden.le
    _ = _ := by field_simp

end Agafonov.Algthermo.Energy
