module
public import Agafonov.Wall1949.WallInterleaving
public import Agafonov.Wall1949.WallTranslationMetric
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Radical bases and conditional failure of translation closure

Wall, *Normal Numbers* (1949), Section 2: Class V for countable real-base
families.  If the square root of a nonsquare integer is absolutely normal
in every integer radix, the family of integer radices together with that
square root has a Class V member whose translate by one is not Class V.

The arithmetic hypothesis is open (a special case of Borel's conjecture
on normality of algebraic irrational numbers). The conclusion is therefore
conditional, not an unconditional counterexample.
-/

open Filter Topology
open scoped BigOperators

namespace Agafonov.Wall1949

/-- Finite blocks partition a prefix into residue columns. -/
private theorem wallRadical_block_sum (z : ℕ → ℂ) (L Q : ℕ) :
    (∑ j ∈ Finset.range (L * Q), z j) =
      ∑ t ∈ Finset.range Q, ∑ s ∈ Finset.range L, z (L * t + s) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem wallRadical_block_average (z : ℕ → ℂ) (L Q : ℕ) :
    (∑ j ∈ Finset.range (L * Q), z j) / (Q : ℂ) =
      ∑ s ∈ Finset.range L,
        ((∑ t ∈ Finset.range Q, z (L * t + s)) / (Q : ℂ)) := by
  rw [wallRadical_block_sum, Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem wallRadical_div_tendsto (L : ℕ) (hL : 0 < L) :
    Tendsto (fun N : ℕ => N / L) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b * L)] with N hN
  exact (Nat.le_div_iff_mul_le hL).2 hN

private theorem wallRadical_remainder_bound
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (L : ℕ) (hL : 0 < L) (N : ℕ) :
    ‖(∑ j ∈ Finset.range N, z j) -
      (∑ j ∈ Finset.range (L * (N / L)), z j)‖ ≤ (L : ℝ) := by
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
        ∑ j ∈ Finset.Ico (L * (N / L)) N, ‖z j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Ico (L * (N / L)) N, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact hz j
    _ = ((N - L * (N / L) : ℕ) : ℝ) := by simp
    _ ≤ (L : ℝ) := by exact_mod_cast hgap

private theorem wallRadical_prefix_bound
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
          ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ := norm_add_le _ _
      _ ≤ (L : ℝ) +
          ‖∑ j ∈ Finset.range (L * (N / L)), z j‖ := by
            exact add_le_add
              (wallRadical_remainder_bound z hz L hL N) le_rfl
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

/-- Bounded, finitely interleaved sequences inherit vanishing Fourier
averages from their residue columns (Wall, 1949, Section 2). -/
private theorem wallRadical_average_zero
    (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
    (L : ℕ) (hL : 0 < L)
    (hcolumn : ∀ s : ℕ, s < L →
      Tendsto
        (fun Q : ℕ =>
          (∑ t ∈ Finset.range Q, z (L * t + s)) / (Q : ℂ))
        atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, z j) / (N : ℂ))
      atTop (𝓝 0) := by
  have hsum :
      Tendsto
        (fun Q : ℕ =>
          ∑ s ∈ Finset.range L,
            ((∑ t ∈ Finset.range Q, z (L * t + s)) / (Q : ℂ)))
        atTop (𝓝 0) := by
    have ht := tendsto_finsetSum (Finset.range L)
      (fun s hs => hcolumn s (Finset.mem_range.mp hs))
    simpa using ht
  have hblock :
      Tendsto
        (fun Q : ℕ =>
          (∑ j ∈ Finset.range (L * Q), z j) / (Q : ℂ))
        atTop (𝓝 0) := by
    exact hsum.congr'
      (Eventually.of_forall (fun Q =>
        (wallRadical_block_average z L Q).symm))
  have hblockNorm :
      Tendsto
        (fun N : ℕ =>
          ‖(∑ j ∈ Finset.range (L * (N / L)), z j) /
            ((N / L : ℕ) : ℂ)‖)
        atTop (𝓝 (0 : ℝ)) := by
    have ht := (hblock.comp (wallRadical_div_tendsto L hL)).norm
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
      exact wallRadical_prefix_bound z hz L hL N hN
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- Interleaving two uniformly distributed one-based observation
columns preserves uniform distribution (Wall, 1949, Section 2). -/
private theorem wallRadical_ud_of_phases (f : ℕ → ℝ)
    (hodd : WallUD (fun n : ℕ => f (2 * n - 1)))
    (heven : WallUD (fun n : ℕ => f (2 * n))) :
    WallUD f := by
  apply wallUD_of_weyl
  intro m hm
  let z : ℕ → ℂ := fun j =>
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (f (j + 1) : ℂ))
  have hz (j : ℕ) : ‖z j‖ ≤ (1 : ℝ) := by
    have hp :
        2 * Real.pi * Complex.I * (m : ℂ) * (f (j + 1) : ℂ) =
          ((2 * Real.pi * (m : ℝ) * f (j + 1) : ℝ) : ℂ) *
            Complex.I := by
      push_cast
      ring
    dsimp [z]
    rw [hp]
    exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  have hcolumn (s : ℕ) (hs : s < 2) :
      Tendsto
        (fun Q : ℕ =>
          (∑ t ∈ Finset.range Q, z (2 * t + s)) / (Q : ℂ))
        atTop (𝓝 0) := by
    have hcases : s = 0 ∨ s = 1 := by omega
    rcases hcases with rfl | rfl
    · have ht :=
        wallUD_weyl_forward (fun n : ℕ => f (2 * n - 1)) hodd m hm
      have heq (Q : ℕ) :
          (∑ t ∈ Finset.range Q, z (2 * t + 0)) =
            wallWeylSum (fun n : ℕ => f (2 * n - 1)) m Q := by
        unfold wallWeylSum
        apply Finset.sum_congr rfl
        intro t _
        dsimp [z]
        have hidx : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
        rw [hidx]
      have hfun :
          (fun Q : ℕ =>
            (∑ t ∈ Finset.range Q, z (2 * t + 0)) / (Q : ℂ)) =
          (fun Q : ℕ =>
            wallWeylSum (fun n : ℕ => f (2 * n - 1)) m Q / (Q : ℂ)) := by
        funext Q
        rw [heq]
      rw [hfun]
      exact ht
    · have ht :=
        wallUD_weyl_forward (fun n : ℕ => f (2 * n)) heven m hm
      have heq (Q : ℕ) :
          (∑ t ∈ Finset.range Q, z (2 * t + 1)) =
            wallWeylSum (fun n : ℕ => f (2 * n)) m Q := by
        unfold wallWeylSum
        apply Finset.sum_congr rfl
        intro t _
        dsimp [z]
        have hidx : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
        rw [hidx]
      have hfun :
          (fun Q : ℕ =>
            (∑ t ∈ Finset.range Q, z (2 * t + 1)) / (Q : ℂ)) =
          (fun Q : ℕ =>
            wallWeylSum (fun n : ℕ => f (2 * n)) m Q / (Q : ℂ)) := by
        funext Q
        rw [heq]
      rw [hfun]
      exact ht
  change Tendsto
    (fun N : ℕ => (∑ j ∈ Finset.range N, z j) / (N : ℂ))
    atTop (𝓝 0)
  exact wallRadical_average_zero z hz 2 (by decide) hcolumn

private theorem wallRadical_square (q : ℕ) :
    (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg q)

private theorem wallRadical_even_pow (q n : ℕ) :
    (Real.sqrt (q : ℝ)) ^ (2 * n) = (q : ℝ) ^ n := by
  rw [pow_mul, wallRadical_square]

private theorem wallRadical_odd_pow (q n : ℕ) :
    (Real.sqrt (q : ℝ)) ^ (2 * n + 1) =
      Real.sqrt (q : ℝ) * (q : ℝ) ^ n := by
  rw [pow_add, wallRadical_even_pow, pow_one]
  ring

/-- Both parity columns of the orbit of sqrt(q) - 1 are integer-base
uniformly distributed, subject to the absolute-normality hypothesis. -/
private theorem wallRadical_x_orbit_ud (q : ℕ) (hq : 2 ≤ q)
    (hnormal : ∀ b : ℕ, 2 ≤ b →
      WallUD (fun n : ℕ => Real.sqrt (q : ℝ) * (b : ℝ) ^ n)) :
    WallUD (fun n : ℕ =>
      (Real.sqrt (q : ℝ) - 1) * (Real.sqrt (q : ℝ)) ^ n) := by
  let ρ : ℝ := Real.sqrt (q : ℝ)
  let f : ℕ → ℝ := fun n => (ρ - 1) * ρ ^ n
  have hbase : WallUD (fun n : ℕ => ρ * (q : ℝ) ^ n) := hnormal q hq
  have hevenBase :
      WallUD (fun n : ℕ => (ρ - 1) * (q : ℝ) ^ n) := by
    have ht := (wallUD_add_integer_for_integer_base q ρ (-1)).mpr hbase
    have hfun :
        (fun n : ℕ => (ρ - 1) * (q : ℝ) ^ n) =
          (fun n : ℕ => (ρ + ((-1 : ℤ) : ℝ)) * (q : ℝ) ^ n) := by
      funext n
      push_cast
      ring
    rw [hfun]
    exact ht
  have heven : WallUD (fun n : ℕ => f (2 * n)) := by
    have heq :
        (fun n : ℕ => f (2 * n)) =
          (fun n : ℕ => (ρ - 1) * (q : ℝ) ^ n) := by
      funext n
      dsimp [f, ρ]
      rw [wallRadical_even_pow]
    rw [heq]
    exact hevenBase
  have hneg : WallUD (fun n : ℕ => (-ρ) * (q : ℝ) ^ n) := by
    have ht := wallUD_int_mul _ hbase (-1) (by norm_num)
    have hfun :
        (fun n : ℕ => (-ρ) * (q : ℝ) ^ n) =
          (fun j : ℕ => ((-1 : ℤ) : ℝ) * (ρ * (q : ℝ) ^ j)) := by
      funext n
      push_cast
      ring
    rw [hfun]
    exact ht
  have hoddBase :
      WallUD (fun n : ℕ => (-ρ + (q : ℝ)) * (q : ℝ) ^ n) := by
    have ht :=
      (wallUD_add_integer_for_integer_base q (-ρ) (q : ℤ)).mpr hneg
    simpa only [Int.cast_natCast] using ht
  have hoddShift : WallUD (fun n : ℕ => f (2 * n + 1)) := by
    have heq :
        (fun n : ℕ => f (2 * n + 1)) =
          (fun n : ℕ => (-ρ + (q : ℝ)) * (q : ℝ) ^ n) := by
      funext n
      dsimp [f, ρ]
      rw [wallRadical_odd_pow]
      calc
        (Real.sqrt (q : ℝ) - 1) *
            (Real.sqrt (q : ℝ) * (q : ℝ) ^ n) =
          ((Real.sqrt (q : ℝ)) ^ 2 -
            Real.sqrt (q : ℝ)) * (q : ℝ) ^ n := by ring
        _ = (-Real.sqrt (q : ℝ) + (q : ℝ)) * (q : ℝ) ^ n := by
          rw [wallRadical_square]
          ring
    rw [heq]
    exact hoddBase
  have hodd : WallUD (fun n : ℕ => f (2 * n - 1)) := by
    apply (wallUD_shift_iff (fun n : ℕ => f (2 * n - 1)) 1).mp
    have heq :
        (fun j : ℕ => f (2 * (j + 1) - 1)) =
          (fun j : ℕ => f (2 * j + 1)) := by
      funext j
      congr 1
    rw [heq]
    exact hoddShift
  change WallUD f
  exact wallRadical_ud_of_phases f hodd heven

private theorem wallRadical_odd_integer (q j : ℕ) :
    Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ)) ^ (2 * j + 1) =
      ((q ^ (j + 1) : ℕ) : ℝ) := by
  rw [wallRadical_odd_pow]
  calc
    Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (q : ℝ) ^ j) =
        ((Real.sqrt (q : ℝ)) ^ 2) * (q : ℝ) ^ j := by ring
    _ = ((q ^ (j + 1) : ℕ) : ℝ) := by
      rw [wallRadical_square]
      push_cast
      rw [pow_succ]
      ring

/-- The odd exponents of sqrt(q) * sqrt(q)^n are integral and
have density one half; the CDF at zero cannot tend to zero. -/
private theorem wallRadical_rho_orbit_not_ud (q : ℕ) :
    ¬ WallUD (fun n : ℕ =>
      Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ)) ^ n) := by
  let ρ : ℝ := Real.sqrt (q : ℝ)
  let g : ℕ → ℝ := fun n => ρ * ρ ^ n
  have hcount (N : ℕ) : N ≤ wallCDFCount g (2 * N) 0 := by
    classical
    have hs :
        (Finset.range N).image (fun j : ℕ => 2 * j) ⊆
          (Finset.range (2 * N)).filter
            (fun j => Int.fract (g (j + 1)) ≤ (0 : ℝ)) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      apply Finset.mem_filter.mpr
      constructor
      · rw [Finset.mem_range] at hk ⊢
        omega
      · have hi : g (2 * k + 1) = ((q ^ (k + 1) : ℕ) : ℝ) := by
          dsimp [g, ρ]
          exact wallRadical_odd_integer q k
        rw [hi]
        exact (Int.fract_natCast _).le
    have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
      intro a b hab
      simp only at hab
      omega
    have hc := Finset.card_le_card hs
    change
      ((Finset.range N).image (fun j : ℕ => 2 * j)).card ≤
        wallCDFCount g (2 * N) 0 at hc
    rw [Finset.card_image_of_injective _ hinj] at hc
    simpa using hc
  intro hud
  have htwo : Tendsto (fun N : ℕ => 2 * N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with N hN
    omega
  have hzero :
      Tendsto (fun N : ℕ =>
        (wallCDFCount g (2 * N) 0 : ℝ) / ((2 * N : ℕ) : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    (hud 0 (by norm_num) (by norm_num)).comp htwo
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp hzero (1 / 4 : ℝ) (by norm_num)
  let N : ℕ := max N₀ 1
  have hN : 0 < N := by
    dsimp [N]
    omega
  have hsmall :
      (wallCDFCount g (2 * N) 0 : ℝ) / ((2 * N : ℕ) : ℝ) <
        (1 / 4 : ℝ) := by
    have ht := hN₀ N (Nat.le_max_left N₀ 1)
    have habs :
        |(wallCDFCount g (2 * N) 0 : ℝ) / ((2 * N : ℕ) : ℝ)| <
          (1 / 4 : ℝ) := by
      simpa only [Real.dist_eq, sub_zero] using ht
    exact (abs_lt.mp habs).2
  have hlarge :
      (1 / 2 : ℝ) ≤
        (wallCDFCount g (2 * N) 0 : ℝ) / ((2 * N : ℕ) : ℝ) := by
    have hc : (N : ℝ) ≤ (wallCDFCount g (2 * N) 0 : ℝ) := by
      exact_mod_cast hcount N
    have hd : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * N)
    apply (le_div_iff₀ hd).2
    push_cast
    nlinarith
  linarith

/-- An admissible family consisting of the integer radices and, when
q is nonsquare, its square root (Wall, 1949, Section 2). -/
private noncomputable def wallRadical_family (q : ℕ) (hq : 2 ≤ q) :
    WallRealBaseFamily where
  carrier :=
    Set.range (fun b : {b : ℕ // 2 ≤ b} => (b.1 : ℝ)) ∪
      {r : ℝ | r = Real.sqrt (q : ℝ) ∧ ¬ ∃ k : ℕ, k * k = q}
  countable := by
    have hs :
        {r : ℝ | r = Real.sqrt (q : ℝ) ∧ ¬ ∃ k : ℕ, k * k = q} ⊆
          ({Real.sqrt (q : ℝ)} : Set ℝ) := by
      intro r hr
      exact hr.1
    exact (Set.countable_range _).union
      ((Set.countable_singleton _).mono hs)
  gt_one := by
    intro r hr
    rcases (Set.mem_union _ _ _).mp hr with hnat | hroot
    · rcases hnat with ⟨b, rfl⟩
      have hb : 1 < b.1 :=
        lt_of_lt_of_le (by decide : 1 < 2) b.2
      show (1 : ℝ) < ((b : ℕ) : ℝ)
      exact_mod_cast hb
    · have heq : r = Real.sqrt (q : ℝ) := hroot.1
      subst r
      have hs := wallRadical_square q
      have hn := Real.sqrt_nonneg (q : ℝ)
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
  contains_integer_bases := by
    intro b hb
    exact (Set.mem_union _ _ _).mpr (Or.inl ⟨⟨b, hb⟩, rfl⟩)

/-- Conditional nonclosure of Wall Class V under translation by one.
Assuming a nonsquare integer q >= 2 whose square root is normal in
every integer base, the exact base family is the integer radices together
with sqrt(q), and x = sqrt(q) - 1 belongs to Class V whereas x + 1 does
not. This is conditional on an open instance of Borel's conjecture.
Wall (1949), Section 2, Class V and the translation question. -/
theorem wall_classV_not_closed_of_sqrt_absolutelyNormal
    (q : ℕ) (hq : 2 ≤ q)
    (hnsq : ¬ ∃ k : ℕ, k * k = q)
    (hnormal : ∀ b : ℕ, 2 ≤ b →
      WallUD (fun n : ℕ => Real.sqrt (q : ℝ) * (b : ℝ) ^ n)) :
    ∃ R : WallRealBaseFamily,
      R.carrier =
        (Set.range (fun b : {b : ℕ // 2 ≤ b} => (b.1 : ℝ)) ∪
          {Real.sqrt (q : ℝ)}) ∧
      ∃ x : ℝ, WallClassV R x ∧ ¬ WallClassV R (x + 1) := by
  let ρ : ℝ := Real.sqrt (q : ℝ)
  let R : WallRealBaseFamily := wallRadical_family q hq
  have hcarrier :
      R.carrier =
        (Set.range (fun b : {b : ℕ // 2 ≤ b} => (b.1 : ℝ)) ∪ {ρ}) := by
    change
      (Set.range (fun b : {b : ℕ // 2 ≤ b} => (b.1 : ℝ)) ∪
        {r : ℝ | r = ρ ∧ ¬ ∃ k : ℕ, k * k = q}) = _
    ext r
    simp [hnsq]
  have hroot : ρ ∈ R.carrier := by
    rw [hcarrier]
    exact (Set.mem_union _ _ _).mpr (Or.inr (by simp))
  refine ⟨R, hcarrier, ρ - 1, ?_, ?_⟩
  · intro r hr
    rw [hcarrier] at hr
    rcases (Set.mem_union _ _ _).mp hr with hnat | hroot'
    · rcases hnat with ⟨b, rfl⟩
      have ht :=
        (wallUD_add_integer_for_integer_base b.1 ρ (-1)).mpr
          (hnormal b.1 b.2)
      have hfun :
          (fun j : ℕ => (ρ - 1) * ((b : ℕ) : ℝ) ^ j) =
            (fun n : ℕ => (ρ + ((-1 : ℤ) : ℝ)) * ((b : ℕ) : ℝ) ^ n) := by
        funext n
        push_cast
        ring
      show WallUD (fun j : ℕ => (ρ - 1) * ((b : ℕ) : ℝ) ^ j)
      rw [hfun]
      exact ht
    · have heq : r = ρ := hroot'
      subst r
      exact wallRadical_x_orbit_ud q hq hnormal
  · intro hshift
    apply wallRadical_rho_orbit_not_ud q
    simpa only [sub_add_cancel] using (hshift ρ hroot)

end Agafonov.Wall1949
