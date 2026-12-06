module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Adding short-block visibility with wide-span charges

For the restricted blind separator (§2.4), ordered source
center spans telescope. A short block uses its maximal replay
bound. Each wide span is charged by the block length, and the
sum of wide lengths is controlled by the total source span.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

private theorem sourceInterval_sum (s : ℕ → ℕ) (hs : Monotone s) (hs₀ : s 0 = 0)
    (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.Ico (s j) (s (j+1)), f i) =
      ∑ i ∈ Finset.range (s n), f i := by
  induction n with
  | zero => simp [hs₀]
  | succ n ih =>
      rw [Finset.sum_range_succ,ih,Finset.sum_range_add_sum_Ico _ (hs (Nat.le_succ n))]

/-- Each prefix can be partitioned into short or wide source
blocks. The short-block bound and total source span control
the absolute prefix sum without cancellation between blocks. -/
theorem blindVisibility_sum_of_spans (s c : ℕ → ℕ) (hs : Monotone s) (hc : Monotone c)
    (hs₀ : s 0 = 0) (n d R : ℕ) (hR : 0 < R) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hd : ∀ j < n, s (j+1)-s j ≤ d)
    (hshort : ∀ j < n, c (s (j+1))-c (s j) ≤ R →
      |∑ i ∈ Finset.Ico (s j) (s (j+1)), f i| ≤ τ) :
    |∑ i ∈ Finset.range (s n), f i| ≤ (n : ℝ)*τ+
      (d : ℝ)*((c (s n) : ℝ)-c 0)/(R : ℝ) := by
  let A := (Finset.range n).filter (fun j => R < c (s (j+1))-c (s j))
  let X (j : ℕ) := (c (s (j+1)) : ℝ)-c (s j)
  let Y (j : ℕ) := ∑ i ∈ Finset.Ico (s j) (s (j+1)), f i
  have hnon (j : ℕ) : 0 ≤ X j :=
    sub_nonneg.mpr (Nat.cast_le.mpr (hc (hs (Nat.le_succ j))))
  have htotal (m : ℕ) : (∑ j ∈ Finset.range m, X j) = (c (s m) : ℝ)-c 0 := by
    induction m with
    | zero => simp [hs₀]
    | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        unfold X
        linarith
  have hA : (A.card : ℝ)*(R : ℝ) ≤ (c (s n) : ℝ)-c 0 := by
    calc
      _ = ∑ _j ∈ A, (R : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ A, X j := Finset.sum_le_sum (fun j hj => by
        have hh := (Finset.mem_filter.mp hj).2.le
        have he : (R : ℝ) ≤ ((c (s (j+1))-c (s j) : ℕ) : ℝ) := Nat.cast_le.mpr hh
        rw [Nat.cast_sub (hc (hs (Nat.le_succ j)))] at he
        exact he)
      _ ≤ _ := by
        rw [← htotal n]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hnon j)
  have hy (j : ℕ) (hj : j ∈ Finset.range n) : |Y j| ≤ τ+(if j ∈ A then (d : ℝ) else 0) := by
    by_cases hjA : j ∈ A
    · rw [ite_eq_left hjA]
      calc
        _ ≤ ∑ i ∈ Finset.Ico (s j) (s (j+1)), |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Ico (s j) (s (j+1)), (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
          have H : ((s (j+1)-s j : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd j (Finset.mem_range.mp hj))
          linarith
    · rw [ite_eq_right hjA,add_zero]
      exact hshort j (Finset.mem_range.mp hj)
        (le_of_not_gt (fun h => hjA (Finset.mem_filter.mpr ⟨hj,h⟩)))
  rw [← sourceInterval_sum s hs hs₀ f n]
  calc
    _ ≤ ∑ j ∈ Finset.range n, |Y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, (τ+(if j ∈ A then (d : ℝ) else 0)) := Finset.sum_le_sum hy
    _ = (n : ℝ)*τ+(d : ℝ)*A.card := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      have hfilter : (Finset.range n).filter (fun j => j ∈ A) = A := by
        ext j
        simp only [Finset.mem_filter]
        exact and_iff_right_of_imp (fun h => (Finset.mem_filter.mp h).1)
      rw [hfilter]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (Nat.cast_pos.mpr hR)).2 hA) (Nat.cast_nonneg _))

end
end Agafonov.Algthermo.Heads
