module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# Van der Corput's inequality

The finite padded-window inequality of van der Corput for complex numbers
`z 0, …, z (N - 1)`, with the exact factors `N + H - 1` and `H - h`, and its
limit form: if `|z j| ≤ M` and every positive-lag correlation average tends to
zero, then the Cesàro means of `z` tend to zero. This is the analytic input of
the difference criterion quoted in Wall's *Normal Numbers* (1949), Section 3.
-/

open Filter Finset
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

/-- Zero padding shifts the first N terms right by H-1 places.
The sliding-window argument is the finite van der Corput step used in
Wall (1949), Section 3, for the difference criterion. -/
private def wallPadded (z : ℕ → ℂ) (N H : ℕ) (k : ℕ) : ℂ :=
  if H - 1 ≤ k ∧ k < N + H - 1 then z (k - (H - 1)) else 0

private theorem wallPadded_shift (z : ℕ → ℂ) (N H : ℕ)
    (hH : 1 ≤ H) (n : ℕ) (hn : n < N) :
    wallPadded z N H (n + (H - 1)) = z n := by
  have ha : H - 1 ≤ n + (H - 1) := Nat.le_add_left _ _
  have hb : n + (H - 1) < N + H - 1 := by omega
  simp [wallPadded, ha, hb]

private theorem wallPadded_low (z : ℕ → ℂ) (N H : ℕ) {k : ℕ}
    (hk : k < H - 1) : wallPadded z N H k = 0 := by
  unfold wallPadded
  rw [ite_eq_right]
  rintro ⟨ha, -⟩
  omega

private theorem wallPadded_high (z : ℕ → ℂ) (N H : ℕ) {k : ℕ}
    (hk : N + H - 1 ≤ k) : wallPadded z N H k = 0 := by
  unfold wallPadded
  rw [ite_eq_right]
  rintro ⟨-, hb⟩
  omega

/-- Summing all padded windows counts every active index H times. -/
private theorem wallWindow_count
    {M : Type*} [AddCommMonoid M] (F : ℕ → M) (N H : ℕ)
    (hH : 1 ≤ H)
    (hlow : ∀ k < H - 1, F k = 0)
    (hhigh : ∀ k, N + H - 1 ≤ k → F k = 0) :
    ∑ t ∈ range (N + H - 1), ∑ a ∈ range H, F (t + a) =
      H • ∑ p ∈ Ico (H - 1) (N + H - 1), F p := by
  rw [Finset.sum_comm]
  have hi : ∀ a ∈ range H,
      (∑ t ∈ range (N + H - 1), F (t + a)) =
        ∑ p ∈ Ico (H - 1) (N + H - 1), F p := by
    intro a ha
    have haH : a ≤ H - 1 := by
      have := Finset.mem_range.mp ha
      omega
    have hchange :
        (∑ t ∈ range (N + H - 1), F (t + a)) =
          ∑ p ∈ Ico a (N + H - 1 + a), F p := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hc : N + H - 1 + a - a = N + H - 1 := by omega
      rw [hc]
      exact Finset.sum_congr rfl (fun t _ => by rw [Nat.add_comm a t])
    rw [hchange]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hp
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro p hp hnot
      obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hp
      rcases Nat.lt_or_ge p (H - 1) with hp0 | hp0
      · exact hlow p hp0
      · apply hhigh p
        by_contra h
        exact hnot (Finset.mem_Ico.mpr ⟨hp0, by omega⟩)
  rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range]

private theorem wallPadded_support_sum (z : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ∑ k ∈ Ico (H - 1) (N + H - 1), wallPadded z N H k =
      ∑ j ∈ range N, z j := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hc : N + H - 1 - (H - 1) = N := by omega
  rw [hc]
  exact Finset.sum_congr rfl (fun j hj => by
    rw [Nat.add_comm (H - 1) j]
    exact wallPadded_shift z N H hH j (Finset.mem_range.mp hj))

private theorem wallPadded_support_norm (z : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ∑ k ∈ Ico (H - 1) (N + H - 1), ‖wallPadded z N H k‖ ^ 2 =
      ∑ j ∈ range N, ‖z j‖ ^ 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hc : N + H - 1 - (H - 1) = N := by omega
  rw [hc]
  exact Finset.sum_congr rfl (fun j hj => by
    rw [Nat.add_comm (H - 1) j,
      wallPadded_shift z N H hH j (Finset.mem_range.mp hj)])

/-- Reindex a finite sum by a nonnegative translation. -/
private theorem wallShift_sum {M : Type*} [AddCommMonoid M]
    (F : ℕ → M) (K h : ℕ) :
    ∑ t ∈ range K, F (t + h) = ∑ p ∈ Ico h (K + h), F p := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hc : K + h - h = K := by omega
  rw [hc]
  exact Finset.sum_congr rfl (fun t _ => by rw [Nat.add_comm t h])

/-- The complete translated-window cross correlation is the usual truncated
autocorrelation, including at zero lag. -/
private theorem wallWindow_correlation
    (z : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H)
    (a d : ℕ) (had : a + d < H) :
    (∑ t ∈ range (N + H - 1),
      wallPadded z N H (t + (a + d)) *
        (starRingEnd ℂ) (wallPadded z N H (t + a))) =
      ∑ j ∈ range (N - d), z (j + d) * (starRingEnd ℂ) (z j) := by
  calc
    (∑ t ∈ range (N + H - 1),
      wallPadded z N H (t + (a + d)) *
        (starRingEnd ℂ) (wallPadded z N H (t + a))) =
        ∑ t ∈ range (N + H - 1),
          (fun p => wallPadded z N H (p + d) *
            (starRingEnd ℂ) (wallPadded z N H p)) (t + a) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have he : t + (a + d) = (t + a) + d := by omega
          rw [he]
    _ = ∑ p ∈ Ico a (N + H - 1 + a),
          wallPadded z N H (p + d) *
            (starRingEnd ℂ) (wallPadded z N H p) :=
          wallShift_sum (fun p : ℕ =>
            wallPadded z N H (p + d) *
              (starRingEnd ℂ) (wallPadded z N H p)) (N + H - 1) a
    _ = ∑ p ∈ Ico (H - 1) (N + H - 1 - d),
          wallPadded z N H (p + d) *
            (starRingEnd ℂ) (wallPadded z N H p) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro p hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hp
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro p hp hnot
            obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hp
            rcases Nat.lt_or_ge p (H - 1) with hlow | hlow
            · rw [wallPadded_low z N H hlow, map_zero, mul_zero]
            · have hhigh : N + H - 1 ≤ p + d := by
                by_contra hb
                exact hnot (Finset.mem_Ico.mpr ⟨hlow, by omega⟩)
              rw [wallPadded_high z N H hhigh, zero_mul]
    _ = ∑ j ∈ range (N - d), z (j + d) *
          (starRingEnd ℂ) (z j) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hc : N + H - 1 - d - (H - 1) = N - d := by omega
          rw [hc]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjN : j < N - d := Finset.mem_range.mp hj
          have he1 : H - 1 + j + d = (j + d) + (H - 1) := by omega
          have he2 : H - 1 + j = j + (H - 1) := by omega
          rw [he1, he2, wallPadded_shift z N H hH (j + d) (by omega),
            wallPadded_shift z N H hH j (by omega)]

private def wallCorrelation (z : ℕ → ℂ) (N d : ℕ) : ℂ :=
  ∑ j ∈ range (N - d), z (j + d) * (starRingEnd ℂ) (z j)

private def wallWindowCorrelation (z : ℕ → ℂ) (N H a b : ℕ) : ℂ :=
  ∑ t ∈ range (N + H - 1),
    wallPadded z N H (t + a) *
      (starRingEnd ℂ) (wallPadded z N H (t + b))

private theorem wallWindowCorrelation_gap (z : ℕ → ℂ) (N H : ℕ)
    (hH : 1 ≤ H) {a b : ℕ} (hba : b ≤ a) (haH : a < H) :
    wallWindowCorrelation z N H a b = wallCorrelation z N (a - b) := by
  have ha : b + (a - b) = a := by omega
  have h := wallWindow_correlation z N H hH b (a - b)
    (by omega)
  rw [ha] at h
  exact h

private theorem wallWindowCorrelation_symm (z : ℕ → ℂ) (N H a b : ℕ) :
    (starRingEnd ℂ) (wallWindowCorrelation z N H a b) =
      wallWindowCorrelation z N H b a := by
  simp only [wallWindowCorrelation, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

/-- A real symmetric Toeplitz sum counts each nonzero lag by its number
of pairs. This is the purely finite combinatorial part of van der Corput. -/
private theorem wallToeplitz_nat (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (d : ℝ) :
    ∀ K : ℕ,
      (∀ i < K, f i i = d) →
      (∀ i j, i < K → j < K → f i j = f j i) →
      (∀ i j, j < i → i < K → f i j = g (i - j)) →
      (∑ i ∈ range K, ∑ j ∈ range K, f i j) =
        (K : ℝ) * d +
          2 * ∑ h ∈ range K, ((K : ℝ) - h - 1) * g (h + 1) := by
  intro K
  induction K with
  | zero =>
      intro _ _ _
      simp
  | succ K ih =>
      intro hd hs hgap
      have hdK : f K K = d := hd K (by omega)
      have hsym : (∑ j ∈ range K, f j K) =
          ∑ j ∈ range K, f K j := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjK : j < K := Finset.mem_range.mp hj
        exact hs j K (by omega) (by omega)
      have hgapK : (∑ j ∈ range K, f K j) =
          ∑ j ∈ range K, g (j + 1) := by
        calc
          _ = ∑ j ∈ range K, g (K - j) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjK : j < K := Finset.mem_range.mp hj
            exact hgap K j (by omega) (by omega)
          _ = ∑ j ∈ range K, g (j + 1) := by
            rw [← Finset.sum_range_reflect (fun j : ℕ => g (j + 1)) K]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hjK : j < K := Finset.mem_range.mp hj
            congr 1
            omega
      have htri : (∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), f i j) =
          (∑ i ∈ range K, ∑ j ∈ range K, f i j) +
            2 * (∑ j ∈ range K, f K j) + f K K := by
        simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
        rw [hsym]
        ring
      have hweight :
          (∑ h ∈ range (K + 1),
              (((K + 1 : ℕ) : ℝ) - h - 1) * g (h + 1)) =
            (∑ h ∈ range K, ((K : ℝ) - h - 1) * g (h + 1)) +
              ∑ h ∈ range K, g (h + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.cast_add, Nat.cast_one]
        rw [show (K : ℝ) + 1 - K - 1 = 0 by ring, zero_mul, add_zero,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun h _ => by ring)
      rw [htri,
        ih (fun i hi => hd i (by omega))
          (fun i j hi hj => hs i j (by omega) (by omega))
          (fun i j hji hi => hgap i j hji (by omega)),
        hdK, hgapK, hweight]
      push_cast
      ring

/-- The triangle with coefficient H-d is the zero-based range sum with
coefficient H-j-1, after the vanishing final lag is removed. -/
private theorem wallWeight_convert (g : ℕ → ℝ) (H : ℕ) :
    (∑ j ∈ range H, ((H : ℝ) - j - 1) * g (j + 1)) =
      ∑ h ∈ Ico 1 H, (((H - h : ℕ) : ℝ) * g h) := by
  cases H with
  | zero => simp
  | succ K =>
      rw [Finset.sum_range_succ]
      have hlast : (((K + 1 : ℕ) : ℝ) - K - 1) * g (K + 1) = 0 := by
        push_cast
        ring
      rw [hlast, add_zero, Finset.sum_Ico_eq_sum_range]
      have hcard : K + 1 - 1 = K := by omega
      rw [hcard]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have he : 1 + j = j + 1 := by omega
      rw [he]
      have hjK : j < K := Finset.mem_range.mp hj
      have hle : j + 1 ≤ K + 1 := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring

/-- The norm-square of every padded sliding window expands exactly into
the diagonal mass and the signed lag correlations; no absolute values are
introduced into the off-diagonal correlations. -/
private theorem wallWindow_energy (z : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    (∑ t ∈ range (N + H - 1),
      ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2) =
      (H : ℝ) * (∑ j ∈ range N, ‖z j‖ ^ 2) +
        2 * ∑ h ∈ Ico 1 H, ((H - h : ℕ) : ℝ) *
          (wallCorrelation z N h).re := by
  have hsingle (t : ℕ) :
      ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 =
        ∑ a ∈ range H, ∑ b ∈ range H,
          (wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re := by
    calc
      ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 =
          ((∑ a ∈ range H, wallPadded z N H (t + a)) *
            (starRingEnd ℂ)
              (∑ b ∈ range H, wallPadded z N H (t + b))).re := by
            rw [Complex.mul_conj, Complex.ofReal_re,
              ← Complex.norm_mul_self_eq_normSq, pow_two]
      _ = ((∑ a ∈ range H, wallPadded z N H (t + a)) *
          (∑ b ∈ range H,
            (starRingEnd ℂ) (wallPadded z N H (t + b)))).re := by
            rw [map_sum]
      _ = (∑ a ∈ range H, ∑ b ∈ range H,
          wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re := by
            rw [Finset.sum_mul_sum]
      _ = ∑ a ∈ range H, ∑ b ∈ range H,
          (wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re := by
            rw [Complex.re_sum]
            exact Finset.sum_congr rfl (fun a _ => by rw [Complex.re_sum])
  have hexpand :
      (∑ t ∈ range (N + H - 1),
        ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2) =
        ∑ a ∈ range H, ∑ b ∈ range H,
          (wallWindowCorrelation z N H a b).re := by
    calc
      _ = ∑ t ∈ range (N + H - 1), ∑ a ∈ range H, ∑ b ∈ range H,
          (wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re :=
          Finset.sum_congr rfl (fun t _ => hsingle t)
      _ = ∑ a ∈ range H, ∑ t ∈ range (N + H - 1), ∑ b ∈ range H,
          (wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re :=
          Finset.sum_comm
      _ = ∑ a ∈ range H, ∑ b ∈ range H, ∑ t ∈ range (N + H - 1),
          (wallPadded z N H (t + a) *
            (starRingEnd ℂ) (wallPadded z N H (t + b))).re :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun a _ =>
          Finset.sum_congr rfl (fun b _ => by
            rw [wallWindowCorrelation, Complex.re_sum]))
  let f : ℕ → ℕ → ℝ := fun a b => (wallWindowCorrelation z N H a b).re
  let g : ℕ → ℝ := fun h => (wallCorrelation z N h).re
  let d : ℝ := ∑ j ∈ range N, ‖z j‖ ^ 2
  have hd (a : ℕ) (ha : a < H) : f a a = d := by
    change (wallWindowCorrelation z N H a a).re =
      ∑ j ∈ range N, ‖z j‖ ^ 2
    rw [wallWindowCorrelation_gap z N H hH (le_refl a) ha]
    simp only [Nat.sub_self, wallCorrelation, Nat.add_zero, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.mul_conj, Complex.ofReal_re,
      ← Complex.norm_mul_self_eq_normSq, pow_two]
  have hs (a b : ℕ) (_ha : a < H) (_hb : b < H) : f a b = f b a := by
    change (wallWindowCorrelation z N H a b).re =
      (wallWindowCorrelation z N H b a).re
    have h := congrArg Complex.re (wallWindowCorrelation_symm z N H a b)
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_re] at h
    exact h
  have hgap (a b : ℕ) (hba : b < a) (ha : a < H) :
      f a b = g (a - b) := by
    exact congrArg Complex.re
      (wallWindowCorrelation_gap z N H hH (Nat.le_of_lt hba) ha)
  have htoe := wallToeplitz_nat f g d H hd hs hgap
  calc
    _ = ∑ a ∈ range H, ∑ b ∈ range H, f a b := hexpand
    _ = (H : ℝ) * d +
        2 * ∑ j ∈ range H, ((H : ℝ) - j - 1) * g (j + 1) := htoe
    _ = (H : ℝ) * d +
        2 * ∑ h ∈ Ico 1 H, (((H - h : ℕ) : ℝ) * g h) := by
          rw [wallWeight_convert]
    _ = _ := rfl

/-- The finite complex van der Corput inequality with the exact padded
window factor N+H-1 and signed real-part lag correlations.
This is the finite analytic estimate underlying Wall (1949), Section 3. -/
theorem wall_vanDerCorput (z : ℕ → ℂ) (N H : ℕ) :
    (H : ℝ) ^ 2 * ‖∑ j ∈ Finset.range N, z j‖ ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) *
        ((H : ℝ) * ∑ j ∈ Finset.range N, ‖z j‖ ^ 2 +
          2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) *
            (∑ j ∈ Finset.range (N - h),
              z (j + h) * (starRingEnd ℂ) (z j)).re) := by
  by_cases hzero : H = 0
  · subst H
    simp
  have hH : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr hzero
  have hwin :
      (∑ t ∈ range (N + H - 1),
        ∑ a ∈ range H, wallPadded z N H (t + a)) =
          (H : ℂ) * ∑ j ∈ range N, z j := by
    rw [wallWindow_count (wallPadded z N H) N H hH
      (fun k hk => wallPadded_low z N H hk)
      (fun k hk => wallPadded_high z N H hk),
      wallPadded_support_sum z N H hH, nsmul_eq_mul]
  have hnorm :
      (H : ℝ) * ‖∑ j ∈ range N, z j‖ =
        ‖∑ t ∈ range (N + H - 1),
          ∑ a ∈ range H, wallPadded z N H (t + a)‖ := by
    rw [hwin, norm_mul, Complex.norm_natCast]
  have hcs :
      ‖∑ t ∈ range (N + H - 1),
        ∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 ≤
          ((N + H - 1 : ℕ) : ℝ) *
            ∑ t ∈ range (N + H - 1),
              ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 := by
    calc
      _ ≤ (∑ t ∈ range (N + H - 1),
          ‖∑ a ∈ range H, wallPadded z N H (t + a)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        have h := sq_sum_le_card_mul_sum_sq
          (s := range (N + H - 1))
          (f := fun t => ‖∑ a ∈ range H, wallPadded z N H (t + a)‖)
        simpa only [Finset.card_range] using h
  calc
    (H : ℝ) ^ 2 * ‖∑ j ∈ range N, z j‖ ^ 2 =
        ‖∑ t ∈ range (N + H - 1),
          ∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 := by
          rw [← hnorm]
          ring
    _ ≤ ((N + H - 1 : ℕ) : ℝ) *
        ∑ t ∈ range (N + H - 1),
          ‖∑ a ∈ range H, wallPadded z N H (t + a)‖ ^ 2 := hcs
    _ = _ := by
      rw [wallWindow_energy z N H hH]
      rfl

/-- The elementary real endgame for van der Corput: the correlation-to-mean
comparison gives an arbitrarily small normalized mean when the auxiliary
window size is chosen sufficiently large. -/
private theorem wallVdc_endgame {s c Q H N M ε : ℝ}
    (hH : 1 ≤ H) (hN : 0 < N) (_hs : 0 ≤ s) (hc : 0 ≤ c) (_hM : 0 ≤ M)
    (hQ : Q ≤ 2 * N) (hcN : c ≤ N / 2) (hε : 0 < ε)
    (hHε : 4 * (M ^ 2 + 1) / H < ε ^ 2)
    (hvdc : (H * s) ^ 2 ≤ Q * (H * N * M ^ 2 + 2 * H * c)) :
    s / N < ε := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  rw [div_lt_iff₀ hN]
  have hupper : H * N * M ^ 2 + 2 * H * c ≤
      H * N * M ^ 2 + 2 * H * (N / 2) := by
    have hh := mul_le_mul_of_nonneg_left hcN
      (show (0 : ℝ) ≤ 2 * H by positivity)
    nlinarith
  have hbounded : (H * s) ^ 2 ≤
      (2 * N) * (H * N * M ^ 2 + 2 * H * (N / 2)) := by
    refine hvdc.trans (mul_le_mul hQ hupper ?_ ?_)
    · exact add_nonneg (by positivity) (by positivity)
    · positivity
  have hsquare : H ^ 2 * s ^ 2 ≤ 2 * H * N ^ 2 * (M ^ 2 + 1) := by
    calc
      _ = (H * s) ^ 2 := by ring
      _ ≤ _ := hbounded
      _ = _ := by ring
  have hHe : 4 * (M ^ 2 + 1) < ε ^ 2 * H :=
    (div_lt_iff₀ hHpos).mp hHε
  have hHe' : 2 * (M ^ 2 + 1) < ε ^ 2 * H := by
    nlinarith [sq_nonneg M]
  have hsmall : H ^ 2 * s ^ 2 < H ^ 2 * (ε * N) ^ 2 := by
    calc
      _ ≤ 2 * H * N ^ 2 * (M ^ 2 + 1) := hsquare
      _ = (2 * (M ^ 2 + 1)) * (H * N ^ 2) := by ring
      _ < (ε ^ 2 * H) * (H * N ^ 2) :=
        mul_lt_mul_of_pos_right hHe' (by positivity)
      _ = _ := by ring
  have hsl : s ^ 2 < (ε * N) ^ 2 :=
    lt_of_mul_lt_mul_left hsmall (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsl

/-- Van der Corput's difference principle for bounded complex sequences.
Vanishing at every fixed positive lag forces the Cesàro average to vanish.
This is the limiting step behind Wall (1949), Section 3. -/
theorem wall_vanDerCorput_limit (z : ℕ → ℂ) (M : ℝ)
    (hz : ∀ j, ‖z j‖ ≤ M)
    (hcorr : ∀ h : ℕ, 1 ≤ h →
      Filter.Tendsto
        (fun N : ℕ =>
          (∑ j ∈ Finset.range (N - h),
            z (j + h) * (starRingEnd ℂ) (z j)) / (N : ℂ))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, z j) / (N : ℂ))
      Filter.atTop (nhds 0) := by
  have hM : 0 ≤ M := (norm_nonneg (z 0)).trans (hz 0)
  have hSecond (N : ℕ) :
      (∑ j ∈ range N, ‖z j‖ ^ 2) ≤ (N : ℝ) * M ^ 2 := by
    calc
      _ ≤ ∑ _j ∈ range N, M ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (hz j) 2
      _ = (N : ℝ) * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hCorrNorm (h : ℕ) (hh : 1 ≤ h) :
      Tendsto (fun N : ℕ => ‖wallCorrelation z N h‖ / (N : ℝ))
        atTop (nhds 0) := by
    have ht : Tendsto
        (fun N : ℕ => wallCorrelation z N h / (N : ℂ))
        atTop (nhds 0) := hcorr h hh
    have hn := ht.norm
    rw [norm_zero] at hn
    refine hn.congr (fun N => ?_)
    rw [norm_div, Complex.norm_natCast]
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨H, hH, hHε⟩ :
      ∃ H : ℕ, 1 ≤ H ∧
        4 * (M ^ 2 + 1) / (H : ℝ) < ε ^ 2 := by
    obtain ⟨H0, hH0⟩ :=
      exists_nat_gt (4 * (M ^ 2 + 1) / ε ^ 2)
    refine ⟨H0 + 1, Nat.le_add_left 1 H0, ?_⟩
    have hHpos : (0 : ℝ) < (H0 + 1 : ℕ) := by positivity
    have hlt : 4 * (M ^ 2 + 1) / ε ^ 2 <
        ((H0 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [div_lt_iff₀ (pow_pos hε 2)] at hlt
    rw [div_lt_iff₀ hHpos]
    nlinarith
  have hCsum : Tendsto
      (fun N : ℕ =>
        ∑ h ∈ Ico 1 H, ‖wallCorrelation z N h‖ / (N : ℝ))
      atTop (nhds 0) := by
    have hh := tendsto_finsetSum (Ico 1 H)
      (fun h hmem => hCorrNorm h (Finset.mem_Ico.mp hmem).1)
    simpa using hh
  have hweight (N : ℕ) :
      (∑ h ∈ Ico 1 H,
        (((H - h : ℕ) : ℝ) * (wallCorrelation z N h).re)) ≤
        (H : ℝ) * ∑ h ∈ Ico 1 H, ‖wallCorrelation z N h‖ := by
    calc
      _ ≤ ∑ h ∈ Ico 1 H, (H : ℝ) * ‖wallCorrelation z N h‖ := by
        apply Finset.sum_le_sum
        intro h _
        have hnonneg : 0 ≤ ((H - h : ℕ) : ℝ) := Nat.cast_nonneg _
        have hle : ((H - h : ℕ) : ℝ) ≤ (H : ℝ) := by
          exact_mod_cast Nat.sub_le H h
        exact (mul_le_mul_of_nonneg_left
          (Complex.re_le_norm (wallCorrelation z N h)) hnonneg).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      _ = _ := by rw [Finset.mul_sum]
  have hslow :=
    hCsum.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hslow, eventually_ge_atTop H, eventually_ge_atTop 1]
    with N hCN hNH hNpos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hQ : ((N + H - 1 : ℕ) : ℝ) ≤ 2 * N := by
    have hq : N + H - 1 ≤ 2 * N := by omega
    calc
      ((N + H - 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr hq
      _ = 2 * N := by push_cast; ring
  let c : ℝ := ∑ h ∈ Ico 1 H, ‖wallCorrelation z N h‖
  have hc0 : 0 ≤ c :=
    Finset.sum_nonneg (fun h _ => norm_nonneg _)
  have hCN' : c ≤ (N : ℝ) / 2 := by
    have hrew :
        c / (N : ℝ) =
          ∑ h ∈ Ico 1 H, ‖wallCorrelation z N h‖ / (N : ℝ) := by
      change (∑ h ∈ Ico 1 H, ‖wallCorrelation z N h‖) / (N : ℝ) = _
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [div_eq_mul_inv]
    rw [← hrew] at hCN
    calc
      c ≤ (1 / 2 : ℝ) * (N : ℝ) := (div_le_iff₀ hN0).mp hCN
      _ = (N : ℝ) / 2 := by ring
  have hvdc : ((H : ℝ) * ‖∑ j ∈ range N, z j‖) ^ 2 ≤
      ((N + H - 1 : ℕ) : ℝ) *
        ((H : ℝ) * (N : ℝ) * M ^ 2 + 2 * (H : ℝ) * c) := by
    calc
      _ = (H : ℝ) ^ 2 * ‖∑ j ∈ range N, z j‖ ^ 2 := by ring
      _ ≤ ((N + H - 1 : ℕ) : ℝ) *
          ((H : ℝ) * ∑ j ∈ range N, ‖z j‖ ^ 2 +
            2 * ∑ h ∈ Ico 1 H, (((H - h : ℕ) : ℝ) *
              (wallCorrelation z N h).re)) := wall_vanDerCorput z N H
      _ ≤ ((N + H - 1 : ℕ) : ℝ) *
          ((H : ℝ) * ((N : ℝ) * M ^ 2) +
            2 * ((H : ℝ) * c)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hs := mul_le_mul_of_nonneg_left
          (hSecond N) (show (0 : ℝ) ≤ H by positivity)
        have ht := mul_le_mul_of_nonneg_left
          (hweight N) (by norm_num : (0 : ℝ) ≤ 2)
        dsimp only [c]
        linarith
      _ = _ := by ring
  have hresult := wallVdc_endgame
    (by exact_mod_cast hH : (1 : ℝ) ≤ H)
    hN0 (norm_nonneg _) hc0 hM hQ hCN' hε hHε hvdc
  simpa only [norm_div, Complex.norm_natCast] using hresult

end

end Agafonov.Wall1949
