import Agafonov.Wall1949.WallClassTwoDivision
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Interleaving of exponential-power observations

Wall, *Normal Numbers* (1949), Section 3, lemma to Theorem 6
and its corollary (lines 26--49). After deleting a finite
prefix, the orbit with step k consists of finitely many
residue columns, each an integer multiple of the orbit with
step k*ℓ. The short final block has a vanishing contribution
to normalized Fourier sums.
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- The first L*q terms split into q blocks of length L.
Wall (1949), Section 3, interleaving lemma. -/
private theorem wallInterleave_block_sum
    (z : ℕ → ℂ) (L q : ℕ) :
    (∑ j ∈ Finset.range (L * q), z j) =
      ∑ t ∈ Finset.range q, ∑ s ∈ Finset.range L,
        z (L * t + s) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Commuting the two finite sums and dividing by the block count. -/
private theorem wallInterleave_block_average
    (z : ℕ → ℂ) (L q : ℕ) :
    (∑ j ∈ Finset.range (L * q), z j) / (q : ℂ) =
      ∑ s ∈ Finset.range L,
        ((∑ t ∈ Finset.range q, z (L * t + s)) / (q : ℂ)) := by
  rw [wallInterleave_block_sum, Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Division of natural indices by a fixed positive integer
preserves convergence to infinity. -/
private theorem wallInterleave_div_tendsto
    (L : ℕ) (hL : 0 < L) :
    Tendsto (fun N : ℕ => N / L) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * L)] with N hN
  exact (Nat.le_div_iff_mul_le hL).2 hN

/-- The incomplete final block has fewer than L terms, so
its norm is bounded above by L for unit-bounded characters. -/
private theorem wallInterleave_remainder_bound
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (L : ℕ) (hL : 0 < L) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, z j) -
      (∑ j ∈ Finset.range (L * (N / L)), z j)‖ ≤
        (L : ℝ) := by
  have hdiv := Nat.mod_add_div N L
  have hle : L * (N / L) ≤ N := by omega
  have hgap : N - L * (N / L) ≤ L := by
    have hmod := Nat.mod_lt N hL
    omega
  have hsplit :
      (∑ j ∈ Finset.range N, z j) =
        (∑ j ∈ Finset.range (L * (N / L)), z j) +
          ∑ j ∈ Finset.Ico (L * (N / L)) N, z j :=
    (Finset.sum_range_add_sum_Ico z hle).symm
  rw [hsplit, add_sub_cancel_left]
  calc
    ‖∑ j ∈ Finset.Ico (L * (N / L)) N, z j‖ ≤
        ∑ j ∈ Finset.Ico (L * (N / L)) N, ‖z j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ico (L * (N / L)) N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact hz j
    _ = ((N - L * (N / L) : ℕ) : ℝ) := by simp
    _ ≤ (L : ℝ) := by exact_mod_cast hgap

/-- A normalized prefix is bounded by its normalized full
blocks plus the contribution of at most L missing terms. -/
private theorem wallInterleave_prefix_bound
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (L : ℕ) (hL : 0 < L) (N : ℕ) (hN : L ≤ N) :
    ‖(∑ j ∈ Finset.range N, z j) / (N : ℂ)‖ ≤
      ‖(∑ j ∈ Finset.range (L * (N / L)), z j) /
        ((N / L : ℕ) : ℂ)‖ + (L : ℝ) / (N : ℝ) := by
  have hqpos : 0 < N / L := Nat.div_pos hN hL
  have hNpos : 0 < N := lt_of_lt_of_le hL hN
  have hqle : N / L ≤ N := Nat.div_le_self N L
  have hnorm :
      ‖∑ j ∈ Finset.range N, z j‖ ≤
        ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ + (L : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range N, z j‖ =
          ‖((∑ j ∈ Finset.range N, z j) -
            (∑ j ∈ Finset.range (L * (N / L)), z j)) +
            (∑ j ∈ Finset.range (L * (N / L)), z j)‖ := by
              congr 1
              ring
      _ ≤ ‖(∑ j ∈ Finset.range N, z j) -
            (∑ j ∈ Finset.range (L * (N / L)), z j)‖ +
          ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ :=
        norm_add_le _ _
      _ ≤ (L : ℝ) +
          ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ := by
            exact add_le_add
              (wallInterleave_remainder_bound z hz L hL N) le_rfl
      _ = _ := by ring
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hqreal : (0 : ℝ) < (N / L : ℕ) := by exact_mod_cast hqpos
  have hqleReal : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hqle
  simp only [norm_div, Complex.norm_natCast]
  calc
    ‖∑ j ∈ Finset.range N, z j‖ / (N : ℝ) ≤
        (‖∑ j ∈ Finset.range (L * (N / L)), z j‖ +
          (L : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnorm hNreal.le
    _ = ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ /
          (N : ℝ) + (L : ℝ) / (N : ℝ) := by ring
    _ ≤ ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ /
          ((N / L : ℕ) : ℝ) + (L : ℝ) / (N : ℝ) :=
      add_le_add
        (div_le_div_of_nonneg_left (norm_nonneg _) hqreal hqleReal)
        le_rfl

/-- A bounded interleaving of finitely many sequences with
vanishing complex Cesàro means also has vanishing means.
No independence hypothesis on the columns is needed. -/
private theorem wallInterleave_average_zero
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (L : ℕ) (hL : 0 < L)
    (hcolumn : ∀ s : ℕ, s < L →
      Tendsto
        (fun q : ℕ =>
          (∑ t ∈ Finset.range q, z (L * t + s)) / (q : ℂ))
        atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, z j) / (N : ℂ))
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun q : ℕ =>
          ∑ s ∈ Finset.range L,
            ((∑ t ∈ Finset.range q, z (L * t + s)) / (q : ℂ)))
        atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (Finset.range L)
      (fun s hs => hcolumn s (Finset.mem_range.mp hs))
    simpa using ht
  have hblock :
      Tendsto
        (fun q : ℕ =>
          (∑ j ∈ Finset.range (L * q), z j) / (q : ℂ))
        atTop (𝓝 0) := by
    exact hsum.congr'
      (Eventually.of_forall (fun q =>
        (wallInterleave_block_average z L q).symm))
  have hblockNorm :
      Tendsto
        (fun N : ℕ =>
          ‖(∑ j ∈ Finset.range (L * (N / L)), z j) /
            ((N / L : ℕ) : ℂ)‖)
        atTop (𝓝 (0 : ℝ)) := by
    have ht := (hblock.comp (wallInterleave_div_tendsto L hL)).norm
    simpa only [norm_zero, Function.comp_def] using ht
  have htail :
      Tendsto (fun N : ℕ => (L : ℝ) / (N : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)
  have hupper :
      Tendsto
        (fun N : ℕ =>
          ‖(∑ j ∈ Finset.range (L * (N / L)), z j) /
            ((N / L : ℕ) : ℂ)‖ + (L : ℝ) / (N : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [add_zero] using hblockNorm.add htail
  have hnorm :
      Tendsto
        (fun N : ℕ =>
          ‖(∑ j ∈ Finset.range N, z j) / (N : ℂ)‖)
        atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper
    · exact Eventually.of_forall (fun N =>
        norm_nonneg ((∑ j ∈ Finset.range N, z j) / (N : ℂ)))
    · filter_upwards [eventually_ge_atTop L] with N hN
      exact wallInterleave_prefix_bound z hz L hL N hN
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- A uniformly distributed positive-step power orbit cannot
have radix zero: its tail would be the constant-zero sequence. -/
private theorem wallInterleave_base_pos
    (r : ℕ) (x : ℝ) (k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (h : WallUD (fun j : ℕ => x * (r : ℝ) ^ (k * L * j))) :
    0 < r := by
  by_contra hn
  have hrzero : r = 0 := by omega
  subst r
  have hshift :
      WallUD
        (fun j : ℕ => x * (0 : ℝ) ^ (k * L * (j + 1))) :=
    (wallUD_shift_iff
      (fun j : ℕ => x * (0 : ℝ) ^ (k * L * j)) 1).mpr
        (by simpa only [Nat.cast_zero] using h)
  have hzero :
      (fun j : ℕ => x * (0 : ℝ) ^ (k * L * (j + 1))) =
        (fun _ : ℕ => (0 : ℝ)) := by
    funext j
    have hp : 0 < k * L * (j + 1) :=
      Nat.mul_pos (Nat.mul_pos hk hL) (Nat.succ_pos j)
    simp [Nat.ne_of_gt hp]
  rw [hzero] at hshift
  have hfreq :=
    wallUD_weyl_forward (fun _ : ℕ => (0 : ℝ)) hshift 1
      (by norm_num)
  have hweyl (N : ℕ) :
      wallWeylSum (fun _ : ℕ => (0 : ℝ)) 1 N = (N : ℂ) := by
    simp [wallWeylSum]
  have hone :
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    apply hfreq.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hweyl]
    simp [Nat.ne_of_gt hN]
  have habsurd : (1 : ℂ) = 0 :=
    tendsto_const_nhds_iff.mp hone
  exact one_ne_zero habsurd

/-- Lemma to Theorem 6: uniform distribution along step k*ℓ
implies uniform distribution along step k.
Wall (1949), Section 3, lines 26--42. -/
theorem wallUD_of_interleaved (r : ℕ) (x : ℝ) (k ℓ : ℕ)
    (hk : 0 < k) (hℓ : 0 < ℓ)
    (h : WallUD (fun j : ℕ => x * (r : ℝ) ^ (k * ℓ * j))) :
    WallUD (fun j : ℕ => x * (r : ℝ) ^ (k * j)) := by
  have hr : 0 < r := wallInterleave_base_pos r x k ℓ hk hℓ h
  let F : ℕ → ℝ := fun j => x * (r : ℝ) ^ (k * ℓ * j)
  let G : ℕ → ℝ := fun j => x * (r : ℝ) ^ (k * j)
  let shifted : ℕ → ℝ := fun j => G (j + (ℓ - 1))
  have hF : WallUD F := h
  have hcol (s : ℕ) (_hs : s < ℓ) :
      WallUD (fun j : ℕ => G (ℓ * j + s)) := by
    have hp : 0 < r ^ (k * s) := pow_pos hr _
    have hc : 1 ≤ r ^ (k * s) := by omega
    have hscaled :
        WallUD (fun j : ℕ => ((r ^ (k * s) : ℕ) : ℝ) * F j) :=
      wallUD_mul_nat F (r ^ (k * s)) hc hF
    have heq :
        (fun j : ℕ => G (ℓ * j + s)) =
          (fun j : ℕ => ((r ^ (k * s) : ℕ) : ℝ) * F j) := by
      funext j
      change x * (r : ℝ) ^ (k * (ℓ * j + s)) =
        ((r ^ (k * s) : ℕ) : ℝ) * (x * (r : ℝ) ^ (k * ℓ * j))
      have he : k * (ℓ * j + s) = k * ℓ * j + k * s := by ring
      rw [he, pow_add]
      push_cast
      ring
    rw [heq]
    exact hscaled
  have hshifted : WallUD shifted := by
    apply wallUD_of_weyl
    intro m hm
    let z : ℕ → ℂ := fun j =>
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        (shifted (j + 1) : ℂ))
    have hz (j : ℕ) : ‖z j‖ ≤ (1 : ℝ) := by
      have hphase :
          2 * Real.pi * Complex.I * (m : ℂ) *
              (shifted (j + 1) : ℂ) =
            ((2 * Real.pi * (m : ℝ) * shifted (j + 1) : ℝ) : ℂ) *
              Complex.I := by
        push_cast
        ring
      dsimp [z]
      rw [hphase]
      exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    have hpoint (t s : ℕ) :
        z (ℓ * t + s) =
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (G (ℓ * (t + 1) + s) : ℂ)) := by
      have hidx :
          (ℓ * t + s + 1) + (ℓ - 1) =
            ℓ * (t + 1) + s := by
        rw [Nat.mul_succ]
        omega
      change
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
          (G ((ℓ * t + s + 1) + (ℓ - 1)) : ℂ)) = _
      rw [hidx]
    have hcolumn (s : ℕ) (hs : s < ℓ) :
        Tendsto
          (fun q : ℕ =>
            (∑ t ∈ Finset.range q, z (ℓ * t + s)) / (q : ℂ))
          atTop (𝓝 0) := by
      have hforward :=
        wallUD_weyl_forward
          (fun j : ℕ => G (ℓ * j + s)) (hcol s hs) m hm
      have heq (q : ℕ) :
          (∑ t ∈ Finset.range q, z (ℓ * t + s)) =
            wallWeylSum (fun j : ℕ => G (ℓ * j + s)) m q := by
        unfold wallWeylSum
        apply Finset.sum_congr rfl
        intro t _
        exact hpoint t s
      have heqfun :
          (fun q : ℕ =>
            (∑ t ∈ Finset.range q, z (ℓ * t + s)) / (q : ℂ)) =
          (fun q : ℕ =>
            wallWeylSum (fun j : ℕ => G (ℓ * j + s)) m q /
              (q : ℂ)) := by
        funext q
        rw [heq]
      rw [heqfun]
      exact hforward
    have hlimit :=
      wallInterleave_average_zero z hz ℓ hℓ hcolumn
    change Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, z j) / (N : ℂ))
      atTop (𝓝 0)
    exact hlimit
  have hG : WallUD G :=
    (wallUD_shift_iff G (ℓ - 1)).mp hshifted
  exact hG

/-- Corollary to the lemma to Theorem 6: one common positive
interleaving length for all positive steps gives Class III.
Wall (1949), Section 3, lines 44--49. -/
theorem wallClassIII_of_interleaved
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (h : ∀ k : ℕ, 0 < k →
      WallUD (fun j : ℕ => x * (r : ℝ) ^ (k * ℓ * j))) :
    WallClassIII r hr x := by
  intro k hk
  exact wallUD_of_interleaved r x k ℓ hk hℓ (h k hk)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallUD_of_interleaved
#print axioms Agafonov.Wall1949.wallClassIII_of_interleaved
