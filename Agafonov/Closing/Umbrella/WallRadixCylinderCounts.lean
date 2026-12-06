module
public import Agafonov.Wall1949.WallDistributionAndDigits
public import Agafonov.UniformFrequency
public import Agafonov.NivenBoundary
public import Mathlib.Data.Nat.Count
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Radix cylinders and finite block counts

Wall (1949), Section 3.
-/

open Filter Topology Classical
open scoped BigOperators
namespace Agafonov.Wall1949

/-- The value of a nonempty radix word splits into its first digit and
the value of the remaining suffix. Wall (1949), Part One, lines 7–9. -/
private theorem wallWordIndex_step
    (r k : ℕ) (w : Fin (k + 1) → Fin r) :
    wallWordIndex r (k + 1) w =
      (w 0).val * r ^ k +
        wallWordIndex r k (fun i : Fin k => w i.succ) := by
  classical
  have hs (i : Fin k) :
      k + 1 - (i.succ.val + 1) = k - (i.val + 1) := by
    simp only [Fin.val_succ]
    omega
  unfold wallWordIndex
  rw [Fin.sum_univ_succ]
  simp_rw [hs]
  simp

/-- A length-k word represents an integer strictly smaller than r^k.
Wall (1949), Part One, lines 7–9. -/
private theorem wallWordIndex_lt_pow
    (r k : ℕ) (w : Fin k → Fin r) :
    wallWordIndex r k w < r ^ k := by
  induction k with
  | zero =>
      simp [wallWordIndex]
  | succ k ih =>
      rw [wallWordIndex_step]
      have htail := ih (fun i : Fin k => w i.succ)
      have hhead : (w 0).val + 1 ≤ r := Nat.succ_le_of_lt (w 0).isLt
      calc
        (w 0).val * r ^ k +
            wallWordIndex r k (fun i : Fin k => w i.succ) <
          (w 0).val * r ^ k + r ^ k :=
            Nat.add_lt_add_left htail _
        _ = ((w 0).val + 1) * r ^ k := by simp [Nat.add_mul]
        _ ≤ r * r ^ k := Nat.mul_le_mul_right _ hhead
        _ = r ^ (k + 1) := by simp [pow_succ, mul_comm]

/-- Exact transport of Wall's one-based cylinder observation count to
the repository's shifted sliding-word count. This uses the exact
half-open digit-cylinder bridge, including radix endpoints.
Wall (1949), Part One, lines 7–9. -/
theorem wallCylinderCount_eq_shiftBlockCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (k : ℕ) (w : Fin k → Fin r) (N : ℕ) :
    wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N
        ((wallWordIndex r k w : ℝ) / (r : ℝ) ^ k)
        (((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k) =
      Agafonov.blockCount
        (fun j : ℕ => wallDigit r hr x (j + 1)) (List.ofFn w) N := by
  classical
  let u : ℝ := (wallWordIndex r k w : ℝ) / (r : ℝ) ^ k
  let v : ℝ := ((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k
  change wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N u v =
    Agafonov.blockCount
      (fun j : ℕ => wallDigit r hr x (j + 1)) (List.ofFn w) N
  have hNat :
      wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N u v =
        Nat.count
          (fun j : ℕ =>
            u ≤ Int.fract (x * (r : ℝ) ^ (j + 1)) ∧
            Int.fract (x * (r : ℝ) ^ (j + 1)) < v) N := by
    change ((Finset.range N).filter
      (fun j : ℕ =>
        u ≤ Int.fract (x * (r : ℝ) ^ (j + 1)) ∧
        Int.fract (x * (r : ℝ) ^ (j + 1)) < v)).card =
      Nat.count
        (fun j : ℕ =>
          u ≤ Int.fract (x * (r : ℝ) ^ (j + 1)) ∧
          Int.fract (x * (r : ℝ) ^ (j + 1)) < v) N
    exact (Nat.count_eq_card_filter_range _ N).symm
  rw [hNat, Nat.count]
  unfold Agafonov.blockCount
  rw [List.length_ofFn]
  change (List.range N).countP
      (fun j : ℕ =>
        u ≤ Int.fract (x * (r : ℝ) ^ (j + 1)) ∧
          Int.fract (x * (r : ℝ) ^ (j + 1)) < v) =
    (List.range N).countP
      (fun j : ℕ =>
        (Agafonov.prefixList
          (fun i : ℕ => wallDigit r hr x ((j + i) + 1)) k == List.ofFn w))
  apply List.countP_congr
  intro j _
  simpa only [u, v, WallCylinder, beq_iff_eq, decide_eq_true_eq,
    Agafonov.prefixList, List.ofFn_inj, funext_iff,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (wallWord_iff_cylinder r hr x (j + 1) k w).symm

/-- Uniform distribution of the positive radix orbit forces the
frequency of every finite digit word. This is the forward half of
Wall's Class-II/symbolic-normality correspondence.
Wall (1949), Introduction, lines 30–32; Part One, lines 7–12. -/
theorem wallClassII_to_isNormal
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassII r hr x) :
    Agafonov.IsNormal (wallDigit r hr x) := by
  have hrpos : 0 < (r : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hr)
  have hinterval :
      WallIntervalUD (fun j : ℕ => x * (r : ℝ) ^ j) :=
    (wallUD_iff_intervalUD _).mp hx
  apply (Agafonov.isNormal_iff_all_word_frequencies
    (lt_of_lt_of_le (by decide : 0 < 2) hr)
    (wallDigit r hr x)).2
  intro k w
  let u : ℝ := (wallWordIndex r k w : ℝ) / (r : ℝ) ^ k
  let v : ℝ := ((wallWordIndex r k w : ℝ) + 1) / (r : ℝ) ^ k
  have hpow : 0 < (r : ℝ) ^ k := pow_pos hrpos k
  have hu : 0 ≤ u := by
    dsimp [u]
    exact div_nonneg (Nat.cast_nonneg _) hpow.le
  have huv : u ≤ v := by
    dsimp [u, v]
    exact div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)) hpow.le
  have hv : v ≤ 1 := by
    have hindex :
        wallWordIndex r k w + 1 ≤ r ^ k :=
      Nat.succ_le_of_lt (wallWordIndex_lt_pow r k w)
    have hindexR :
        (wallWordIndex r k w : ℝ) + 1 ≤ (r : ℝ) ^ k := by
      exact_mod_cast hindex
    dsimp [v]
    exact (div_le_iff₀ hpow).2 (by simpa using hindexR)
  have hwidth : v - u = ((r : ℝ) ^ k)⁻¹ := by
    dsimp [u, v]
    rw [← sub_div]
    ring
  have ht := hinterval u v hu huv hv
  rw [hwidth] at ht
  have hfun :
      (fun N : ℕ =>
        (wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N u v : ℝ) /
          (N : ℝ)) =
      (fun N : ℕ =>
        (Agafonov.blockCount
          (fun j : ℕ => wallDigit r hr x (j + 1))
          (List.ofFn w) N : ℝ) / (N : ℝ)) := by
    funext N
    rw [show
      wallIntervalCount (fun j : ℕ => x * (r : ℝ) ^ j) N u v =
        Agafonov.blockCount
          (fun j : ℕ => wallDigit r hr x (j + 1))
          (List.ofFn w) N by
      simpa only [u, v] using
        (wallCylinderCount_eq_shiftBlockCount r hr x k w N)]
  rw [hfun] at ht
  have htail :
      Tendsto
        (fun N : ℕ =>
          (Agafonov.blockCount
            (fun j : ℕ => wallDigit r hr x (1 + j))
            (List.ofFn w) N : ℝ) / (N : ℝ))
        atTop (𝓝 (((r : ℝ) ^ k)⁻¹)) := by
    simpa only [Nat.add_comm] using ht
  exact (Agafonov.frequency_tendsto_iff_bounded_difference
    (fun N : ℕ =>
      (Agafonov.blockCount
        (fun j : ℕ => wallDigit r hr x (1 + j))
        (List.ofFn w) N : ℝ))
    (fun N : ℕ =>
      (Agafonov.blockCount (wallDigit r hr x)
        (List.ofFn w) N : ℝ))
    1 (((r : ℝ) ^ k)⁻¹)
    (by simpa only [Nat.cast_one] using
      (Agafonov.blockCount_shift_bound
        (wallDigit r hr x) (List.ofFn w) 1))).mp htail


/-! The reverse direction uses finite radix grids.  A length-k word is
a cell of width r⁻ᵏ.  Its numeric index is the usual base-r integer. -/

/-- Reversing digit order matches Mathlib's little-endian finite numeral
equivalence. Wall (1949), Part One, lines 7–9. -/
private theorem wallWordIndex_reverse (r k : ℕ)
    (w : Fin k → Fin r) :
    wallWordIndex r k w =
      (finFunctionFinEquiv
        (fun i : Fin k => w (Fin.rev i))).val := by
  rw [finFunctionFinEquiv_apply]
  unfold wallWordIndex
  apply Fintype.sum_equiv (Fin.revPerm (n := k))
    (fun i : Fin k => (w i).val * r ^ (k - (i.val + 1)))
    (fun i : Fin k => (w (Fin.rev i)).val * r ^ i.val)
  intro i
  have hi : k - (i.val + 1) = (Fin.rev i).val := by
    dsimp [Fin.rev]
  simp only [Fin.revPerm_apply, Fin.rev_rev, hi]

private theorem wallWordIndex_injective (r k : ℕ) :
    Function.Injective (wallWordIndex r k) := by
  intro u v huv
  have h :
      finFunctionFinEquiv (fun i : Fin k => u (Fin.rev i)) =
        finFunctionFinEquiv (fun i : Fin k => v (Fin.rev i)) := by
    apply Fin.ext
    simpa only [← wallWordIndex_reverse] using huv
  have heq := finFunctionFinEquiv.injective h
  funext i
  have hi := congrFun heq (Fin.rev i)
  simpa only [Fin.rev_rev] using hi

private theorem wallWordIndex_surjective (r k : ℕ) {p : ℕ}
    (hp : p < r ^ k) :
    ∃ w : Fin k → Fin r, wallWordIndex r k w = p := by
  let z : Fin (r ^ k) := ⟨p, hp⟩
  refine ⟨fun i => (finFunctionFinEquiv.symm z) (Fin.rev i), ?_⟩
  rw [wallWordIndex_reverse]
  have heq :
      (fun i : Fin k =>
        (finFunctionFinEquiv.symm z) (Fin.rev (Fin.rev i))) =
          finFunctionFinEquiv.symm z := by
    funext i
    simp only [Fin.rev_rev]
  rw [heq, Equiv.apply_symm_apply]

/-- Counting radix words by their numeric indices is counting the
corresponding integers in a finite range. -/
theorem wallGrid_indexCard (r k P Q : ℕ) :
    ((Finset.univ : Finset (Fin k → Fin r)).filter
      (fun w => P ≤ wallWordIndex r k w ∧
        wallWordIndex r k w < Q)).card =
    ((Finset.range (r ^ k)).filter
      (fun i => P ≤ i ∧ i < Q)).card := by
  classical
  apply Finset.card_bij
    (fun w _ => wallWordIndex r k w)
  · intro w hw
    have hi := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (wallWordIndex_lt_pow r k w), hi⟩
  · intro w _ z _ h
    exact wallWordIndex_injective r k h
  · intro i hi
    have hir : i < r ^ k :=
      Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    obtain ⟨w, hw⟩ := wallWordIndex_surjective r k hir
    refine ⟨w, ?_, hw⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, by
        simpa only [hw] using (Finset.mem_filter.mp hi).2⟩

end Agafonov.Wall1949
