module
public import Agafonov.Algthermo.NullKernelProgressions
public import Agafonov.Algthermo.Affine.WindowVectors
@[expose] public section

/-!
# Scores of all active affine windows

Every block of offsets in a dilation row reconstructs a consecutive
physical interval. The active windows approximate R copies of the
original Cesàro score per dilation (KR, §6.2).
-/

namespace Agafonov.Algthermo.Affine

section
open Agafonov.Algthermo Filter Topology
noncomputable section

private theorem sum_range_blocks {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (n a : ℕ) :
    (∑ t ∈ Finset.range (n*a), f t) =
      ∑ j ∈ Finset.range n, ∑ s ∈ Finset.range a, f (j*a+s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem sum_Icc_succ_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ t ∈ Finset.Icc 1 n, f t) = ∑ t ∈ Finset.range n, f (t+1) := by
  symm
  refine Finset.sum_bij (fun t _ => t+1) ?_ ?_ ?_ ?_
  · exact fun t ht => Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp ht)⟩
  · intro t _ s _ h
    omega
  · intro t ht
    have H := Finset.mem_Icc.mp ht
    exact ⟨t-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro t _
    rfl

/-- Replicated affine-window scores can be summed as R consecutive
physical intervals. -/
theorem sum_dilation_window (g : ℕ → ℝ) (a R N : ℕ) :
    (∑ c ∈ Finset.range (a*R), ∑ n ∈ Finset.Icc 1 (N/a), g (a*n+c)) =
      ∑ k ∈ Finset.range R, ∑ t ∈ Finset.range ((N/a)*a), g (a*(k+1)+t) := by
  rw [Nat.mul_comm a R, sum_range_blocks]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [sum_Icc_succ_range]
  rw [Finset.sum_comm, sum_range_blocks]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ring

private theorem abs_prefix_sum_le (g : ℕ → ℝ) (C : ℝ) (hg : ∀ t, |g t| ≤ C) (N : ℕ) :
    |∑ t ∈ Finset.range N, g t| ≤ (N : ℝ) * C := by
  calc
    _ ≤ ∑ t ∈ Finset.range N, |g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range N, C := Finset.sum_le_sum fun t _ => hg t
    _ = _ := by simp [nsmul_eq_mul]

private theorem abs_prefix_shift_error (g : ℕ → ℝ) (C : ℝ) (hg : ∀ t, |g t| ≤ C)
    (N s : ℕ) :
    |(∑ t ∈ Finset.range N, g (s+t)) - ∑ t ∈ Finset.range N, g t| ≤ 2 * s * C := by
  have h₁ := Finset.sum_range_add g s N
  have h₂ := Finset.sum_range_add g N s
  rw [Nat.add_comm s N] at h₁
  have he :
      (∑ t ∈ Finset.range N, g (s+t)) - ∑ t ∈ Finset.range N, g t =
        (∑ t ∈ Finset.range s, g (N+t)) - ∑ t ∈ Finset.range s, g t := by linarith
  rw [he]
  refine (abs_sub _ _).trans ?_
  have h := add_le_add (abs_prefix_sum_le (fun t => g (N+t)) C (fun t => hg _) s)
    (abs_prefix_sum_le g C hg s)
  exact h.trans_eq (by ring)

private theorem abs_dilation_interval_error (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ t, |g t| ≤ C) {a : ℕ} (ha : 0 < a) (N s : ℕ) :
    |(∑ t ∈ Finset.range ((N/a)*a), g (s+t)) - ∑ t ∈ Finset.range N, g t| ≤
      (2 * (s : ℝ) + a) * C := by
  let B := (N/a)*a
  have hB : B + N%a = N := Nat.div_add_mod' N a
  have hs := Finset.sum_range_add g B (N%a)
  rw [hB] at hs
  have hgap :
      |(∑ t ∈ Finset.range B, g t) - ∑ t ∈ Finset.range N, g t| ≤ (a : ℝ) * C := by
    rw [hs, sub_add_cancel_left, abs_neg]
    exact (abs_prefix_sum_le (fun t => g (B+t)) C (fun t => hg _) (N%a)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N ha).le) hC)
  have he :
      (∑ t ∈ Finset.range B, g (s+t)) - ∑ t ∈ Finset.range N, g t =
        ((∑ t ∈ Finset.range B, g (s+t)) - ∑ t ∈ Finset.range B, g t) +
        ((∑ t ∈ Finset.range B, g t) - ∑ t ∈ Finset.range N, g t) := by ring
  rw [he]
  exact (abs_add_le _ _).trans
    ((add_le_add (abs_prefix_shift_error g C hg B s) hgap).trans_eq (by ring))

/-- The unnormalized replicated score differs from R times the
original score by a fixed bound independent of N. -/
theorem dilation_window_error (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ t, |g t| ≤ C) {a : ℕ} (ha : 0 < a) (R N : ℕ) :
    |(∑ c ∈ Finset.range (a*R), ∑ n ∈ Finset.Icc 1 (N/a), g (a*n+c)) -
      (R : ℝ) * ∑ t ∈ Finset.range N, g t| ≤
      (R : ℝ) * ((2 * ((a*R : ℕ) : ℝ) + a) * C) := by
  rw [sum_dilation_window]
  rw [show (R : ℝ) * (∑ t ∈ Finset.range N, g t) =
      ∑ _k ∈ Finset.range R, ∑ t ∈ Finset.range N, g t by simp [nsmul_eq_mul]]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range R,
        |(∑ t ∈ Finset.range ((N/a)*a), g (a*(k+1)+t)) - ∑ t ∈ Finset.range N, g t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range R, (2 * ((a*R : ℕ) : ℝ) + a) * C := by
      apply Finset.sum_le_sum
      intro k hk
      refine (abs_dilation_interval_error g C hC hg ha N (a*(k+1))).trans ?_
      have h : ((a*(k+1) : ℕ) : ℝ) ≤ ((a*R : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left a (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
      gcongr
    _ = _ := by simp [nsmul_eq_mul]

/-- The packed window score has the same all-horizon Cesàro behavior
as R times the original score, for each fixed dilation. -/
theorem dilation_window_error_tendsto (g : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hg : ∀ t, |g t| ≤ C) {a : ℕ} (ha : 0 < a) (R : ℕ) :
    Tendsto (fun N => ((∑ c ∈ Finset.range (a*R), ∑ n ∈ Finset.Icc 1 (N/a), g (a*n+c)) /
      (N : ℝ) - (R : ℝ) * scalarCesaro g N)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero (g := fun N : ℕ =>
    ((R : ℝ) * ((2 * ((a*R : ℕ) : ℝ) + a) * C)) / (N : ℝ))
    (fun _ => abs_nonneg _) ?_ ?_
  · intro N
    change |(∑ c ∈ Finset.range (a*R), ∑ n ∈ Finset.Icc 1 (N/a), g (a*n+c)) /
      (N : ℝ) - (R : ℝ) * scalarCesaro g N| ≤ _
    unfold scalarCesaro
    rw [← mul_div_assoc, ← sub_div, abs_div, show |(N : ℝ)| = (N : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg N)]
    exact div_le_div_of_nonneg_right (dilation_window_error g C hC hg ha R N)
      (Nat.cast_nonneg N)
  · exact tendsto_const_div_atTop_nhds_zero_nat
      ((R : ℝ) * ((2 * ((a*R : ℕ) : ℝ) + a) * C))

end

end

section
open Agafonov.Algthermo Filter Topology
noncomputable section

/-- The active affine-window scores divided by the sample size. -/
def packedWindowScore (g : ℕ → ℝ) (D : Finset ℕ) (R N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, ∑ s : WindowSlot D R,
    if s.1.val * n ≤ N then g (s.1.val * n + s.2.val) else 0) / (N : ℝ)

/-- The packed score is the sum of the per-dilation averages. -/
theorem packedWindowScore_eq_dilation_sum (g : ℕ → ℝ) (D : Finset ℕ)
    (hD : ∀ a ∈ D, 0 < a) (R N : ℕ) :
    packedWindowScore g D R N =
      ∑ a ∈ D, (∑ c ∈ Finset.range (a*R), ∑ n ∈ Finset.Icc 1 (N/a), g (a*n+c)) / (N : ℝ) := by
  classical
  unfold packedWindowScore
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_comm, Finset.sum_div]
  let score (a : ℕ) := (∑ n ∈ Finset.Icc 1 N, ∑ c : Fin (a*R),
    if a*n ≤ N then g (a*n+c.val) else 0) / (N : ℝ)
  change (∑ a : D, score a.val) = _
  rw [Finset.sum_coe_sort D score]
  apply Finset.sum_congr rfl
  intro a ha
  unfold score
  congr 1
  rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (fun c : ℕ =>
    ∑ n ∈ Finset.Icc 1 N, if a*n ≤ N then g (a*n+c) else 0)]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_filter, activeSample_eq (hD a ha)]

/-- The packed score differs from R times the number of dilations
times the original score by a null sequence. -/
theorem packedWindowScore_tendsto_sub (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ t, |g t| ≤ C) (D : Finset ℕ) (hD : ∀ a ∈ D, 0 < a) (R : ℕ) :
    Tendsto (fun N => packedWindowScore g D R N -
      ((R : ℝ) * (D.card : ℝ)) * scalarCesaro g N) atTop (𝓝 0) := by
  classical
  have H := tendsto_finsetSum D (fun a ha => dilation_window_error_tendsto g C hC hg (hD a ha) R)
  rw [Finset.sum_const_zero] at H
  refine H.congr fun N => ?_
  rw [Finset.sum_sub_distrib, packedWindowScore_eq_dilation_sum g D hD R N]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The number of active windows per start tends in mean to R·|D|. -/
theorem packedWindowScore_const_tendsto (D : Finset ℕ)
    (hD : ∀ a ∈ D, 0 < a) (R : ℕ) :
    Tendsto (packedWindowScore (fun _ => 1) D R) atTop (𝓝 ((R : ℝ) * D.card)) := by
  have H := packedWindowScore_tendsto_sub (fun _ => 1) 1 zero_le_one (fun _ => by norm_num) D hD R
  have h1 : ∀ᶠ N : ℕ in atTop, scalarCesaro (fun _ => 1) N = 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simp only [scalarCesaro, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (show N ≠ 0 by omega))
  have hconst : Tendsto (fun N => ((R : ℝ) * D.card) * scalarCesaro (fun _ => 1) N)
      atTop (𝓝 ((R : ℝ) * D.card)) := by
    refine tendsto_const_nhds.congr' ?_
    exact h1.mono fun N h => by
      change (R : ℝ) * D.card = (R : ℝ) * D.card * scalarCesaro (fun _ => 1) N
      rw [h, mul_one]
  simpa only [sub_add_cancel, zero_add] using H.add hconst

end

end

end Agafonov.Algthermo.Affine
