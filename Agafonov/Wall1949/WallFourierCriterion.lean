import Agafonov.Wall1949.WallRealBridges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weyl's criterion, forward half

Wall's *Normal Numbers* (1949), Section 2, quotes Weyl's criterion for
uniform distribution modulo one. This module proves the forward half: if the
sequence `f (j + 1)` is uniformly distributed modulo one (`WallUD f`), then
the Cesàro means of every continuous one-periodic complex function converge
to its integral over `[0, 1]`, and in particular every nonzero integer
exponential sum `wallWeylSum f h N` is `o(N)`. The proof approximates a
uniformly continuous test function by step functions on a regular grid and
uses the interval frequencies supplied by `wallUD_iff_intervalUD`.
-/

open Filter Topology Set Classical
open scoped BigOperators Interval

namespace Agafonov.Wall1949

/-- The exponential sum of Wall's one-based observations.
Wall (1949), Section 2, quoted Weyl criterion. -/
noncomputable def wallWeylSum (f : ℕ → ℝ) (h : ℤ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (f (j + 1) : ℂ))

/-- The grid index of a fractional part belongs to its finite range.
Wall (1949), Section 2, Weyl-criterion approximation. -/
private theorem wallGrid_index_lt (k : ℕ) (hk : 0 < k) (y : ℝ) :
    Nat.floor ((k : ℝ) * Int.fract y) < k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hz : 0 ≤ (k : ℝ) * Int.fract y :=
    mul_nonneg hkR.le (Int.fract_nonneg y)
  have hlt : (k : ℝ) * Int.fract y < (k : ℝ) := by
    calc
      (k : ℝ) * Int.fract y < (k : ℝ) * 1 :=
        mul_lt_mul_of_pos_left (Int.fract_lt_one y) hkR
      _ = (k : ℝ) := mul_one _
  exact (Nat.floor_lt hz).2 hlt

/-- The half-open grid cell is exactly the cell selected by the
natural floor. Wall (1949), Section 2, Weyl criterion. -/
private theorem wallGrid_cell_iff (k : ℕ) (hk : 0 < k)
    (i : ℕ) (y : ℝ) :
    ((i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
      Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ)) ↔
      Nat.floor ((k : ℝ) * Int.fract y) = i := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hz : 0 ≤ (k : ℝ) * Int.fract y :=
    mul_nonneg hkR.le (Int.fract_nonneg y)
  rw [Nat.floor_eq_iff hz]
  constructor
  · rintro ⟨hl, hu⟩
    have hl' := (div_le_iff₀ hkR).1 hl
    have hu' := (lt_div_iff₀ hkR).1 hu
    constructor
    · nlinarith
    · push_cast at hu'
      nlinarith
  · rintro ⟨hl, hu⟩
    constructor
    · apply (div_le_iff₀ hkR).2
      nlinarith
    · apply (lt_div_iff₀ hkR).2
      push_cast
      nlinarith

/-- The left-endpoint step approximation on a regular grid.
Wall (1949), Section 2, Weyl criterion. -/
private noncomputable def wallGridStep (g : ℝ → ℂ) (k : ℕ) (y : ℝ) : ℂ :=
  g ((Nat.floor ((k : ℝ) * Int.fract y) : ℝ) / (k : ℝ))

/-- Each point contributes exactly one grid-cell indicator, including
a terminating radix endpoint. Wall (1949), Section 2. -/
private theorem wallGrid_indicator_sum (g : ℝ → ℂ)
    (k : ℕ) (hk : 0 < k) (y : ℝ) :
    (∑ i ∈ Finset.range k,
      if (i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
          Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ)
      then g ((i : ℝ) / (k : ℝ)) else 0) =
      wallGridStep g k y := by
  classical
  let i₀ := Nat.floor ((k : ℝ) * Int.fract y)
  have hi₀ : i₀ ∈ Finset.range k :=
    Finset.mem_range.mpr (wallGrid_index_lt k hk y)
  calc
    (∑ i ∈ Finset.range k,
      if (i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
          Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ)
      then g ((i : ℝ) / (k : ℝ)) else 0) =
        (if (i₀ : ℝ) / (k : ℝ) ≤ Int.fract y ∧
            Int.fract y < ((i₀ + 1 : ℕ) : ℝ) / (k : ℝ)
        then g ((i₀ : ℝ) / (k : ℝ)) else 0) := by
          apply Finset.sum_eq_single i₀
          · intro i _ hne
            have hn :
                ¬ ((i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
                  Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
              intro h
              exact hne (((wallGrid_cell_iff k hk i y).1 h).symm)
            have hzero :
                (if (i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
                    Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ)
                  then g ((i : ℝ) / (k : ℝ)) else (0 : ℂ)) = 0 :=
              if_neg hn
            simpa only [Nat.cast_add, Nat.cast_one] using hzero
          · intro hnot
            exact (hnot hi₀).elim
    _ = wallGridStep g k y := by
      have hcell :
          (i₀ : ℝ) / (k : ℝ) ≤ Int.fract y ∧
            Int.fract y < ((i₀ + 1 : ℕ) : ℝ) / (k : ℝ) :=
        (wallGrid_cell_iff k hk i₀ y).2 rfl
      have hvalue :
          (if (i₀ : ℝ) / (k : ℝ) ≤ Int.fract y ∧
              Int.fract y < ((i₀ + 1 : ℕ) : ℝ) / (k : ℝ)
            then g ((i₀ : ℝ) / (k : ℝ)) else (0 : ℂ)) =
              g ((i₀ : ℝ) / (k : ℝ)) :=
        if_pos hcell
      simpa only [wallGridStep, i₀, Nat.cast_add, Nat.cast_one] using hvalue

/-- Grouping the one-based observations by half-open cells gives
the precise finite weighted count, before taking limits.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallGrid_step_count (f : ℕ → ℝ) (g : ℝ → ℂ)
    (k : ℕ) (hk : 0 < k) (N : ℕ) :
    (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) =
      ∑ i ∈ Finset.range k,
        (wallIntervalCount f N
          ((i : ℝ) / (k : ℝ))
          (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) *
          g ((i : ℝ) / (k : ℝ)) := by
  classical
  have hcount (i : ℕ) :
      (wallIntervalCount f N
        ((i : ℝ) / (k : ℝ))
        (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) =
      ∑ j ∈ Finset.range N,
        if (i : ℝ) / (k : ℝ) ≤ Int.fract (f (j + 1)) ∧
            Int.fract (f (j + 1)) <
              ((i + 1 : ℕ) : ℝ) / (k : ℝ)
        then (1 : ℂ) else 0 := by
    unfold wallIntervalCount
    rw [Finset.natCast_card_filter]
  calc
    (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) =
        ∑ j ∈ Finset.range N,
          ∑ i ∈ Finset.range k,
            if (i : ℝ) / (k : ℝ) ≤ Int.fract (f (j + 1)) ∧
                Int.fract (f (j + 1)) <
                  ((i + 1 : ℕ) : ℝ) / (k : ℝ)
            then g ((i : ℝ) / (k : ℝ)) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          exact (wallGrid_indicator_sum g k hk (f (j + 1))).symm
    _ = ∑ i ∈ Finset.range k,
          ∑ j ∈ Finset.range N,
            if (i : ℝ) / (k : ℝ) ≤ Int.fract (f (j + 1)) ∧
                Int.fract (f (j + 1)) <
                  ((i + 1 : ℕ) : ℝ) / (k : ℝ)
            then g ((i : ℝ) / (k : ℝ)) else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.range k,
          (wallIntervalCount f N
            ((i : ℝ) / (k : ℝ))
            (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) *
              g ((i : ℝ) / (k : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcount i, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp

/-- The half-open cell frequency, viewed in the complex numbers,
converges to the cell width. Wall (1949), Section 2. -/
private theorem wallGrid_cell_frequency (f : ℕ → ℝ)
    (hf : WallIntervalUD f) (k : ℕ) (hk : 0 < k)
    (i : ℕ) (hi : i < k) :
    Tendsto
      (fun N : ℕ =>
        (wallIntervalCount f N
          ((i : ℝ) / (k : ℝ))
          (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) / (N : ℂ))
      atTop (𝓝 ((1 : ℂ) / (k : ℂ))) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlo : (0 : ℝ) ≤ (i : ℝ) / (k : ℝ) :=
    div_nonneg (Nat.cast_nonneg i) hkR.le
  have hmid :
      (i : ℝ) / (k : ℝ) ≤
        ((i + 1 : ℕ) : ℝ) / (k : ℝ) := by
    apply div_le_div_of_nonneg_right _ hkR.le
    exact_mod_cast (Nat.le_succ i)
  have hhi :
      ((i + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hkR).2
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt hi)
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using hcast
  have hwidth :
      (((i + 1 : ℕ) : ℝ) / (k : ℝ)) -
        ((i : ℝ) / (k : ℝ)) = (1 : ℝ) / (k : ℝ) := by
    push_cast
    ring
  have hreal := hf _ _ hlo hmid hhi
  rw [hwidth] at hreal
  have hc :=
    (Complex.continuous_ofReal.tendsto ((1 : ℝ) / (k : ℝ))).comp hreal
  have hlim : (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) = (1 : ℂ) / (k : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [hlim] at hc
  refine hc.congr (fun N => ?_)
  simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]

/-- The complex Cesàro means of the grid-step approximation converge
to its regular-grid sum. Wall (1949), Section 2. -/
private theorem wallGrid_step_limit (f : ℕ → ℝ)
    (hf : WallIntervalUD f) (g : ℝ → ℂ)
    (k : ℕ) (hk : 0 < k) :
    Tendsto
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) / (N : ℂ))
      atTop
      (𝓝 (∑ i ∈ Finset.range k,
        ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ)))) := by
  have hsum :
      Tendsto
        (fun N : ℕ =>
          ∑ i ∈ Finset.range k,
            ((wallIntervalCount f N
              ((i : ℝ) / (k : ℝ))
              (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) / (N : ℂ)) *
                g ((i : ℝ) / (k : ℝ)))
        atTop
        (𝓝 (∑ i ∈ Finset.range k,
          ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ)))) := by
    apply tendsto_finsetSum
    intro i hi
    exact (wallGrid_cell_frequency f hf k hk i
      (Finset.mem_range.mp hi)).mul_const _
  have heq (N : ℕ) :
      (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) / (N : ℂ) =
      ∑ i ∈ Finset.range k,
        ((wallIntervalCount f N
          ((i : ℝ) / (k : ℝ))
          (((i + 1 : ℕ) : ℝ) / (k : ℝ)) : ℂ) / (N : ℂ)) *
            g ((i : ℝ) / (k : ℝ)) := by
    rw [wallGrid_step_count f g k hk N]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact hsum.congr' (.of_forall (fun N => (heq N).symm))

/-- A periodic function agrees with its restriction to fractional parts.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallPeriodic_fract (g : ℝ → ℂ)
    (hg : Function.Periodic g 1) (y : ℝ) :
    g (Int.fract y) = g y := by
  simpa only [Int.fract, mul_one] using
    (hg.sub_int_mul_eq (x := y) ⌊y⌋)

/-- A sufficiently fine grid approximates a continuous periodic
function at every observation. Wall (1949), Section 2. -/
private theorem wallGrid_step_error (g : ℝ → ℂ)
    (hper : Function.Periodic g 1)
    (k : ℕ) (hk : 0 < k) (δ η : ℝ)
    (hmesh : (1 : ℝ) / (k : ℝ) < δ)
    (hcont : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist u v < δ → dist (g u) (g v) < η)
    (y : ℝ) :
    ‖g y - wallGridStep g k y‖ ≤ η := by
  let i := Nat.floor ((k : ℝ) * Int.fract y)
  have hi : i < k := wallGrid_index_lt k hk y
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcell :
      (i : ℝ) / (k : ℝ) ≤ Int.fract y ∧
        Int.fract y < ((i + 1 : ℕ) : ℝ) / (k : ℝ) :=
    (wallGrid_cell_iff k hk i y).2 rfl
  have hy : Int.fract y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have hleft : (i : ℝ) / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) hkR.le
    · apply (div_le_iff₀ hkR).2
      have hcast : (i : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt hi)
      simpa only [one_mul] using hcast
  have hwidth :
      (((i + 1 : ℕ) : ℝ) / (k : ℝ)) -
        (i : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) := by
    push_cast
    ring
  have hdist : dist (Int.fract y) ((i : ℝ) / (k : ℝ)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcell.1)]
    linarith [hcell.2, hwidth, hmesh]
  have hnear := hcont (Int.fract y) hy
    ((i : ℝ) / (k : ℝ)) hleft hdist
  have hnorm :
      ‖g (Int.fract y) - g ((i : ℝ) / (k : ℝ))‖ < η := by
    simpa only [dist_eq_norm] using hnear
  change ‖g y - g ((i : ℝ) / (k : ℝ))‖ ≤ η
  rw [← wallPeriodic_fract g hper y]
  exact hnorm.le

/-- The difference of the genuine and grid-step Cesàro means is bounded
by a uniform approximation error. Wall (1949), Section 2. -/
private theorem wallGrid_average_error (f : ℕ → ℝ) (g : ℝ → ℂ)
    (hper : Function.Periodic g 1)
    (k : ℕ) (hk : 0 < k) (δ η : ℝ)
    (hmesh : (1 : ℝ) / (k : ℝ) < δ)
    (hcont : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist u v < δ → dist (g u) (g v) < η)
    (N : ℕ) (hN : 0 < N) :
    ‖(∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ) -
      (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) / (N : ℂ)‖
        ≤ η := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterms :
      ‖∑ j ∈ Finset.range N,
        (g (f (j + 1)) - wallGridStep g k (f (j + 1)))‖
        ≤ (N : ℝ) * η := by
    calc
      _ ≤ ∑ j ∈ Finset.range N,
          ‖g (f (j + 1)) - wallGridStep g k (f (j + 1))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, η := by
          apply Finset.sum_le_sum
          intro j _
          exact wallGrid_step_error g hper k hk δ η hmesh hcont (f (j + 1))
      _ = (N : ℝ) * η := by simp
  calc
    ‖(∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ) -
      (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) / (N : ℂ)‖ =
        ‖∑ j ∈ Finset.range N,
          (g (f (j + 1)) - wallGridStep g k (f (j + 1)))‖ / (N : ℝ) := by
          rw [← sub_div, ← Finset.sum_sub_distrib, norm_div,
            Complex.norm_natCast]
    _ ≤ ((N : ℝ) * η) / (N : ℝ) :=
      div_le_div_of_nonneg_right hterms hNpos.le
    _ = η := by field_simp [ne_of_gt hNpos]

/-- On a grid interval, the integral differs from the left-endpoint
rectangle by at most its width times the modulus of continuity.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallGrid_interval_integral_bound
    (g : ℝ → ℂ) (hg : Continuous g)
    (k : ℕ) (hk : 0 < k) (δ η : ℝ)
    (hmesh : (1 : ℝ) / (k : ℝ) < δ)
    (hcont : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist u v < δ → dist (g u) (g v) < η)
    (i : ℕ) (hi : i < k) :
    ‖(∫ u in ((i : ℝ) / (k : ℝ))..
        (((i + 1 : ℕ) : ℝ) / (k : ℝ)), g u) -
        ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ))‖
      ≤ η / (k : ℝ) := by
  let a : ℕ → ℝ := fun t => (t : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : a i ≤ a (i + 1) := by
    dsimp [a]
    apply div_le_div_of_nonneg_right _ hkR.le
    exact_mod_cast Nat.le_succ i
  have hwidth : a (i + 1) - a i = (1 : ℝ) / (k : ℝ) := by
    dsimp [a]
    push_cast
    ring
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg i) hkR.le
    · apply (div_le_iff₀ hkR).2
      have hcast : (i : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt hi)
      simpa only [one_mul] using hcast
  have hright : a (i + 1) ≤ 1 := by
    apply (div_le_iff₀ hkR).2
    have hcast : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt hi)
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using hcast
  have hpiece (u : ℝ) (hu : u ∈ Ι (a i) (a (i + 1))) :
      ‖g u - g (a i)‖ ≤ η := by
    have hu' : u ∈ Set.Icc (a i) (a (i + 1)) := by
      rw [Set.uIoc_of_le ha] at hu
      exact Set.Ioc_subset_Icc_self hu
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hai.1.trans hu'.1, hu'.2.trans hright⟩
    have hdist : dist u (a i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu'.1)]
      linarith [hu'.2, hwidth, hmesh]
    have h := hcont u hu01 (a i) hai hdist
    exact le_of_lt (by simpa only [dist_eq_norm] using h)
  have hconst :
      (∫ _u in a i..a (i + 1), g (a i)) =
        ((1 : ℂ) / (k : ℂ)) * g (a i) := by
    rw [intervalIntegral.integral_const, hwidth, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
  change ‖(∫ u in a i..a (i + 1), g u) -
      ((1 : ℂ) / (k : ℂ)) * g (a i)‖ ≤ η / (k : ℝ)
  rw [← hconst, ← intervalIntegral.integral_sub
    (hg.intervalIntegrable _ _) intervalIntegrable_const]
  calc
    ‖∫ u in a i..a (i + 1), (g u - g (a i))‖ ≤
        η * |a (i + 1) - a i| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hpiece
    _ = η / (k : ℝ) := by
      rw [hwidth, abs_of_pos (div_pos zero_lt_one hkR)]
      ring

/-- Subdivision of the interval integral and the interval-wise norm
bounds give a uniform Riemann-sum estimate.
Wall (1949), Section 2, Weyl criterion. -/
private theorem wallGrid_integral_bound
    (g : ℝ → ℂ) (hg : Continuous g)
    (k : ℕ) (hk : 0 < k) (δ η : ℝ)
    (hmesh : (1 : ℝ) / (k : ℝ) < δ)
    (hcont : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist u v < δ → dist (g u) (g v) < η) :
    ‖(∫ u in (0 : ℝ)..1, g u) -
        ∑ i ∈ Finset.range k,
          ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ))‖ ≤ η := by
  let a : ℕ → ℝ := fun t => (t : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hparts :
      (∑ i ∈ Finset.range k,
        ∫ u in a i..a (i + 1), g u) =
          ∫ u in (0 : ℝ)..1, g u := by
    have ht := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (μ := MeasureTheory.volume) (a := a) (n := k)
      (fun i _ => hg.intervalIntegrable _ _)
    have ha : a 0 = 0 := by simp [a]
    have hb : a k = 1 := by
      dsimp [a]
      exact div_self (ne_of_gt hkR)
    simpa only [ha, hb] using ht
  have hp (i : ℕ) (hi : i ∈ Finset.range k) :
      ‖(∫ u in a i..a (i + 1), g u) -
          ((1 : ℂ) / (k : ℂ)) * g (a i)‖ ≤
            η / (k : ℝ) := by
    simpa only [a] using
      wallGrid_interval_integral_bound g hg k hk δ η hmesh hcont i
        (Finset.mem_range.mp hi)
  calc
    ‖(∫ u in (0 : ℝ)..1, g u) -
        ∑ i ∈ Finset.range k,
          ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ))‖ =
        ‖∑ i ∈ Finset.range k,
          ((∫ u in a i..a (i + 1), g u) -
            ((1 : ℂ) / (k : ℂ)) * g (a i))‖ := by
          change ‖(∫ u in (0 : ℝ)..1, g u) -
              ∑ i ∈ Finset.range k,
                ((1 : ℂ) / (k : ℂ)) * g (a i)‖ = _
          rw [← hparts, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ Finset.range k,
          ‖(∫ u in a i..a (i + 1), g u) -
            ((1 : ℂ) / (k : ℂ)) * g (a i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range k, η / (k : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hp i hi
    _ = η := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [ne_of_gt hkR]

/-- Wall's half-open interval frequencies imply convergence of the
Cesàro means of every continuous one-periodic complex test function
to its integral on a fundamental interval.
Wall (1949), Section 2, quoted Weyl criterion (forward half). -/
theorem wallUD_tendsto_continuous_average (f : ℕ → ℝ) (hf : WallUD f)
    (g : ℝ → ℂ) (hg : Continuous g) (hper : Function.Periodic g 1) :
    Filter.Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..1, g u)) := by
  let I : ℂ := ∫ u in (0 : ℝ)..1, g u
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let η : ℝ := ε / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have huc : UniformContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  let k : ℕ := q + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hmesh : (1 : ℝ) / (k : ℝ) < δ := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using hq
  let S : ℂ := ∑ i ∈ Finset.range k,
    ((1 : ℂ) / (k : ℂ)) * g ((i : ℝ) / (k : ℝ))
  let A : ℕ → ℂ := fun N =>
    (∑ j ∈ Finset.range N, wallGridStep g k (f (j + 1))) / (N : ℂ)
  let B : ℕ → ℂ := fun N =>
    (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ)
  have hstep : Tendsto A atTop (𝓝 S) :=
    wallGrid_step_limit f ((wallUD_iff_intervalUD f).1 hf) g k hk
  have hintegral : ‖I - S‖ ≤ η :=
    wallGrid_integral_bound g hg k hk δ η hmesh hcont
  obtain ⟨N₀, hN₀⟩ :=
    Metric.tendsto_atTop.mp hstep η hη
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hnlarge : N₀ ≤ N := (Nat.le_max_left _ _).trans hN
  have hnpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 1)
    ((Nat.le_max_right _ _).trans hN)
  have hA : ‖B N - A N‖ ≤ η :=
    wallGrid_average_error f g hper k hk δ η hmesh hcont N hnpos
  have hS : ‖A N - S‖ < η := by
    simpa only [dist_eq_norm] using hN₀ N hnlarge
  have hI : ‖S - I‖ ≤ η := by
    rw [norm_sub_rev]
    exact hintegral
  have htriangle :
      ‖B N - I‖ ≤ ‖B N - A N‖ +
        (‖A N - S‖ + ‖S - I‖) := by
    calc
      ‖B N - I‖ =
          ‖(B N - A N) + ((A N - S) + (S - I))‖ := by
            congr 1
            abel
      _ ≤ ‖B N - A N‖ +
          ‖(A N - S) + (S - I)‖ := norm_add_le _ _
      _ ≤ ‖B N - A N‖ +
          (‖A N - S‖ + ‖S - I‖) :=
            add_le_add_right (norm_add_le _ _) _
  change dist (B N) I < ε
  rw [dist_eq_norm]
  dsimp [η] at hA hS hI
  linarith [htriangle, hA, hS, hI]

/-- The exponential test function has unit period for every integral
frequency. Wall (1949), Section 2, quoted Weyl criterion. -/
private theorem wallWeyl_periodic (h : ℤ) :
    Function.Periodic
      (fun u : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))) 1 := by
  intro u
  have he :
      Complex.exp ((h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
    simpa only [] using Complex.exp_int_mul_two_pi_mul_I h
  have harg :
      2 * Real.pi * Complex.I * (h : ℂ) * ((u + 1 : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ)) +
          (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  change Complex.exp
      (2 * Real.pi * Complex.I * (h : ℂ) * ((u + 1 : ℝ) : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))
  rw [harg, Complex.exp_add, he, mul_one]

/-- A nonconstant integral exponential integrates to zero over one
period. Wall (1949), Section 2, Weyl criterion. -/
private theorem wallWeyl_integral_zero (h : ℤ) (hh : h ≠ 0) :
    (∫ u in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))) = 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hhC
  have hexp : Complex.exp c = 1 := by
    have heq : c = (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [c]
      ring
    rw [heq]
    simpa only [] using Complex.exp_int_mul_two_pi_mul_I h
  change (∫ u in (0 : ℝ)..1, Complex.exp (c * (u : ℂ))) = 0
  rw [integral_exp_mul_complex hc]
  simp [hexp]

/-- Forward implication of Weyl's criterion: Wall uniform distribution
makes every nonzero integer Fourier coefficient of the empirical
observations tend to zero. Wall (1949), Section 2, lines 32-35. -/
theorem wallUD_weyl_forward (f : ℕ → ℝ) (hf : WallUD f)
    (h : ℤ) (hh : h ≠ 0) :
    Filter.Tendsto (fun N : ℕ => wallWeylSum f h N / (N : ℂ))
      Filter.atTop (nhds 0) := by
  let g : ℝ → ℂ := fun u =>
    Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u : ℂ))
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hper : Function.Periodic g 1 := wallWeyl_periodic h
  have ht := wallUD_tendsto_continuous_average f hf g hg hper
  have hi : (∫ u in (0 : ℝ)..1, g u) = 0 :=
    wallWeyl_integral_zero h hh
  have heq (N : ℕ) :
      (∑ j ∈ Finset.range N, g (f (j + 1))) = wallWeylSum f h N := by
    rfl
  have hfun :
      (fun N : ℕ =>
        (∑ j ∈ Finset.range N, g (f (j + 1))) / (N : ℂ)) =
      (fun N : ℕ => wallWeylSum f h N / (N : ℂ)) := by
    funext N
    rw [heq N]
  simpa only [hi, hfun] using ht

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallWeylSum
#print axioms Agafonov.Wall1949.wallUD_tendsto_continuous_average
#print axioms Agafonov.Wall1949.wallUD_weyl_forward
