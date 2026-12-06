module
public import Agafonov.Algthermo.NullKernelProgressions
@[expose] public section

/-!
# Full-block reindexing of stretched correlations

For item 7, Theorem 4, all residue classes of a stretch reproduce
one original correlation average, up to its last incomplete block.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- Partition the first `M*a` positions into blocks of size `a`. -/
theorem sum_stretch_full_blocks (u : ℕ → ℝ) (a M : ℕ) :
    (∑ t ∈ Finset.range M, ∑ c ∈ Finset.range a, u (a*t+c)) =
      ∑ n ∈ Finset.range (M*a), u n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih, Nat.mul_comm a M]

/-- A totalized stretch average on full blocks before the cutoff. -/
def fullStretchAverage (u : ℕ → ℝ) (a N : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (N/a), ∑ c ∈ Finset.range a, u (a*t+c)) / (N : ℝ)

/-- The excluded final block changes the average by at most its
length times the pointwise bound, divided by the sample cutoff. -/
theorem fullStretchAverage_error (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ t, |u t| ≤ C)
    {a : ℕ} (ha : 0 < a) (N : ℕ) :
    |scalarCesaro u N - fullStretchAverage u a N| ≤ (a : ℝ)*C / (N : ℝ) := by
  let T := (N/a)*a
  have hsplit : T + N%a = N := by
    dsimp [T]
    rw [Nat.mul_comm (N/a) a, Nat.div_add_mod]
  have H : (∑ n ∈ Finset.range N, u n) - ∑ n ∈ Finset.range T, u n =
      ∑ n ∈ Finset.range (N%a), u (T+n) := by
    nth_rw 1 [← hsplit]
    rw [Finset.sum_range_add, add_sub_cancel_left]
  have hbound : |∑ n ∈ Finset.range (N%a), u (T+n)| ≤ (a : ℝ)*C := by
    calc
      _ ≤ ∑ n ∈ Finset.range (N%a), |u (T+n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (N%a), C := Finset.sum_le_sum (fun n _ => hu (T+n))
      _ = ((N%a : ℕ) : ℝ)*C := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N ha).le) hC
  unfold scalarCesaro fullStretchAverage
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [sum_stretch_full_blocks, ← sub_div, H, abs_div, hNabs]
  exact div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)

/-- Reindex the full-block stretch as active windows in the original
sample space. -/
theorem fullStretchAverage_active (u : ℕ → ℝ) {a : ℕ} (ha : 0 < a) (N : ℕ) :
    fullStretchAverage u a N =
      (∑ t ∈ (Finset.range N).filter (fun t => a*(t+1) ≤ N),
        ∑ c ∈ Finset.range a, u (a*t+c)) / (N : ℝ) := by
  have H : (Finset.range N).filter (fun t => a*(t+1) ≤ N) = Finset.range (N/a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have hle : a*(t+1) ≤ N ↔ t < N/a := by
      rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le ha]
      omega
    exact ⟨fun ⟨_, ht⟩ => hle.mp ht, fun ht => ⟨ht.trans_le (Nat.div_le_self _ _), hle.mpr ht⟩⟩
  simp only [fullStretchAverage, H]

/-- Each positive integer stretch reproduces the same subsequential
correlation limit. -/
theorem fullStretchAverage_tendsto {u : ℕ → ℝ} {C δ : ℝ} (hC : 0 ≤ C)
    (hu : ∀ t, |u t| ≤ C) {a : ℕ} (ha : 0 < a) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hlim : Tendsto (scalarCesaro u ∘ N) atTop (𝓝 δ)) :
    Tendsto (fun j => fullStretchAverage u a (N j)) atTop (𝓝 δ) := by
  have hb : Tendsto (fun j => (a : ℝ)*C / (N j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hN
  have H : Tendsto (fun j => scalarCesaro u (N j) - fullStretchAverage u a (N j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hb.neg) hb
    · exact Eventually.of_forall fun j => (abs_le.mp (fullStretchAverage_error u hC hu ha (N j))).1
    · exact Eventually.of_forall fun j => (abs_le.mp (fullStretchAverage_error u hC hu ha (N j))).2
  simpa only [Function.comp_apply, sub_zero, sub_sub_cancel] using hlim.sub H

/-- A finite set of positive stretches contributes its cardinality
times the original correlation limit. -/
theorem fullStretchAverage_sum_tendsto {u : ℕ → ℝ} {C δ : ℝ} (hC : 0 ≤ C)
    (hu : ∀ t, |u t| ≤ C) (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hlim : Tendsto (scalarCesaro u ∘ N) atTop (𝓝 δ)) :
    Tendsto (fun j => ∑ a ∈ D, fullStretchAverage u a (N j)) atTop (𝓝 ((D.card : ℝ)*δ)) := by
  simpa using tendsto_finsetSum D (fun a ha => fullStretchAverage_tendsto hC hu (hD a ha) hN hlim)

end

end Agafonov.Algthermo.Order
