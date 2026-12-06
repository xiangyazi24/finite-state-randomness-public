module
public import Agafonov.Wall1949.WallRationalOperations
public import Agafonov.Wall1949.WallFloorResidues
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section

/-!
# Radix orbit counts and floor residues

Wall (1949), Section 3, Corollary 2 to Theorem 6.
-/

open Filter Topology
open scoped BigOperators
namespace Agafonov.Wall1949
noncomputable section

/-- Count the occurrences of an event among observations at positions 1 through N.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
def wallEventCount (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => P (j + 1))).card

/-- Count floor residues along Wall's one-based power-step orbit.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
def wallFloorResidueCount
    (r a c : ℕ) (x : ℝ) (b : ZMod c) (N : ℕ) : ℕ :=
  wallEventCount
    (fun j : ℕ =>
      (Int.floor (x * (r : ℝ) ^ (a * j)) : ZMod c) = b) N

private theorem wallEventCount_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    wallEventCount P (N + 1) =
      wallEventCount P N + (if P (N + 1) then 1 else 0) := by
  unfold wallEventCount
  simp only [Finset.card_filter, Finset.sum_range_succ]
  convert rfl

/-- Inserting a fixed prefix gives the exact identity
B_(N+n) = B_n + A_N for one-based event counts.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
private theorem wallEventCount_prefixInsertion
    (P Q : ℕ → Prop) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → (P j ↔ Q (j + n))) (N : ℕ) :
    wallEventCount Q (N + n) =
      wallEventCount Q n + wallEventCount P N := by
  classical
  induction N with
  | zero =>
      simp [wallEventCount]
  | succ N ih =>
      have hindex : N + 1 + n = (N + n) + 1 := by omega
      have hp : Q (N + n + 1) ↔ P (N + 1) := by
        have heq : N + n + 1 = (N + 1) + n := by omega
        rw [heq]
        exact (h (N + 1) (by omega)).symm
      calc
        wallEventCount Q ((N + 1) + n) =
            wallEventCount Q ((N + n) + 1) :=
          congrArg (wallEventCount Q) hindex
        _ = wallEventCount Q (N + n) +
              (if Q (N + n + 1) then 1 else 0) :=
          wallEventCount_succ Q (N + n)
        _ = wallEventCount Q n + wallEventCount P N +
              (if P (N + 1) then 1 else 0) := by
          rw [ih, hp]
        _ = wallEventCount Q n + wallEventCount P (N + 1) := by
          rw [wallEventCount_succ P N]
          omega

private theorem wallPrefixFrequency_iff
    (A B : ℕ → ℕ) (n : ℕ)
    (h : ∀ N : ℕ, B (N + n) = B n + A N) (L : ℝ) :
    Tendsto (fun N : ℕ => (A N : ℝ) / (N : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (B N : ℝ) / (N : ℝ)) atTop (𝓝 L) := by
  have hsmall :
      Tendsto (fun N : ℕ => (B n : ℝ) / ((N + n : ℕ) : ℝ))
        atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (B n : ℝ)).comp
      (tendsto_add_atTop_nat n)
  have hratio :
      Tendsto (fun N : ℕ => (N : ℝ) / ((N + n : ℕ) : ℝ))
        atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using
      (tendsto_natCast_div_add_atTop (n : ℝ))
  have hratioBack :
      Tendsto (fun N : ℕ => ((N + n : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 1) := by
    have hlim :
        Tendsto (fun N : ℕ => (1 : ℝ) + (n : ℝ) / (N : ℝ))
          atTop (𝓝 1) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have heq :
        ((N + n : ℕ) : ℝ) / (N : ℝ) =
          1 + (n : ℝ) / (N : ℝ) := by
      rw [Nat.cast_add]
      field_simp [hN0]
    exact heq.symm
  have hcount (N : ℕ) (hN : 0 < N) :
      (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) =
        (B n : ℝ) / ((N + n : ℕ) : ℝ) +
          ((A N : ℝ) / (N : ℝ)) *
            ((N : ℝ) / ((N + n : ℕ) : ℝ)) := by
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have hNn0 : ((N + n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt
        (show 0 < N + n by omega))
    rw [h N, Nat.cast_add]
    field_simp [hN0, hNn0]
  constructor
  · intro hA
    have hlim :
        Tendsto
          (fun N : ℕ =>
            (B n : ℝ) / ((N + n : ℕ) : ℝ) +
              ((A N : ℝ) / (N : ℝ)) *
                ((N : ℝ) / ((N + n : ℕ) : ℝ)))
          atTop (𝓝 L) := by
      simpa only [zero_add, mul_one] using
        hsmall.add (hA.mul hratio)
    have hshift :
        Tendsto
          (fun N : ℕ => (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact (hcount N hN).symm
    exact (tendsto_add_atTop_iff_nat n).mp hshift
  · intro hB
    have hshift :
        Tendsto
          (fun N : ℕ => (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat n).mpr hB
    have hdiff :
        Tendsto
          (fun N : ℕ =>
            (B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
              (B n : ℝ) / ((N + n : ℕ) : ℝ))
          atTop (𝓝 L) := by
      simpa only [sub_zero] using hshift.sub hsmall
    have hlim :
        Tendsto
          (fun N : ℕ =>
            ((B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
                (B n : ℝ) / ((N + n : ℕ) : ℝ)) *
              (((N + n : ℕ) : ℝ) / (N : ℝ)))
          atTop (𝓝 L) := by
      simpa only [mul_one] using hdiff.mul hratioBack
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hN)
    have hNn0 : ((N + n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt
        (show 0 < N + n by omega))
    have heq :
        ((B (N + n) : ℝ) / ((N + n : ℕ) : ℝ) -
            (B n : ℝ) / ((N + n : ℕ) : ℝ)) *
          (((N + n : ℕ) : ℝ) / (N : ℝ)) =
            (A N : ℝ) / (N : ℝ) := by
      rw [h N, Nat.cast_add]
      field_simp [hN0, hNn0]
      ring
    exact heq

/-- Deleting or inserting a fixed finite prefix preserves every limiting
one-based event frequency, with the exact shift v_(j+n) = u_j.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
theorem wallEvent_frequency_prefixShift_iff
    (P Q : ℕ → Prop) (n : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → (P j ↔ Q (j + n))) (L : ℝ) :
    Tendsto
      (fun N : ℕ => (wallEventCount P N : ℝ) / (N : ℝ))
      atTop (𝓝 L) ↔
    Tendsto
      (fun N : ℕ => (wallEventCount Q N : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  exact wallPrefixFrequency_iff
    (wallEventCount P) (wallEventCount Q) n
    (wallEventCount_prefixInsertion P Q n h) L

/-- A signed integer floor has residue b modulo a positive modulus c
exactly on the half-open fractional-part cell with endpoints
b.val/c and (b.val+1)/c.
Wall (1949), Section 3, Corollary 2 to Theorem 6. -/
theorem wall_floor_mod_iff_fract_cell
    (c : ℕ) (hc : 0 < c) (b : ZMod c) (y : ℝ) :
    ((Int.floor y : ZMod c) = b) ↔
      (b.val : ℝ) / (c : ℝ) ≤ Int.fract (y / (c : ℝ)) ∧
        Int.fract (y / (c : ℝ)) <
          ((b.val : ℝ) + 1) / (c : ℝ) := by
  let : NeZero c := ⟨Nat.ne_of_gt hc⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcne : (c : ℝ) ≠ 0 := ne_of_gt hcR
  have hbval : b.val < c := ZMod.val_lt b
  constructor
  · intro heq
    obtain ⟨k, hk⟩ :=
      (ZMod.intCast_eq_iff c (Int.floor y) b).mp heq
    have hrep :
        y = (c : ℝ) * (k : ℝ) + (b.val : ℝ) + Int.fract y := by
      calc
        y = (Int.floor y : ℝ) + Int.fract y :=
          (Int.floor_add_fract y).symm
        _ = _ := by
          rw [hk]
          push_cast
          ring
    have hbR : (b.val : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hbval)
    have hlow : (k : ℝ) ≤ y / (c : ℝ) := by
      apply (le_div_iff₀ hcR).2
      rw [hrep]
      nlinarith [Int.fract_nonneg y]
    have hhigh : y / (c : ℝ) < (k : ℝ) + 1 := by
      apply (div_lt_iff₀ hcR).2
      rw [hrep]
      nlinarith [hbR, Int.fract_lt_one y]
    have hkfloor : Int.floor (y / (c : ℝ)) = k :=
      Int.floor_eq_iff.mpr ⟨hlow, hhigh⟩
    have hdecomp :
        y / (c : ℝ) = (k : ℝ) + Int.fract (y / (c : ℝ)) := by
      calc
        y / (c : ℝ) =
            (Int.floor (y / (c : ℝ)) : ℝ) +
              Int.fract (y / (c : ℝ)) :=
          (Int.floor_add_fract _).symm
        _ = _ := by rw [hkfloor]
    have hfract :
        Int.fract (y / (c : ℝ)) =
          ((b.val : ℝ) + Int.fract y) / (c : ℝ) := by
      calc
        Int.fract (y / (c : ℝ)) =
            y / (c : ℝ) - (k : ℝ) := by linarith
        _ = _ := by
          conv_lhs => rw [hrep]
          (field_simp [hcne]; ring)
    rw [hfract]
    exact ⟨div_le_div_of_nonneg_right
        (by linarith [Int.fract_nonneg y]) hcR.le,
      div_lt_div_of_pos_right
        (by linarith [Int.fract_lt_one y]) hcR⟩
  · rintro ⟨hlo, hhi⟩
    have hleft :
        (b.val : ℝ) ≤
          (c : ℝ) * Int.fract (y / (c : ℝ)) := by
      have h := (div_le_iff₀ hcR).mp hlo
      nlinarith
    have hright :
        (c : ℝ) * Int.fract (y / (c : ℝ)) <
          (b.val : ℝ) + 1 := by
      have h := (lt_div_iff₀ hcR).mp hhi
      nlinarith
    have hrep :
        y = (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
          (c : ℝ) * Int.fract (y / (c : ℝ)) := by
      calc
        y = (y / (c : ℝ)) * (c : ℝ) :=
          (div_mul_cancel₀ y hcne).symm
        _ = (c : ℝ) *
            ((Int.floor (y / (c : ℝ)) : ℝ) +
              Int.fract (y / (c : ℝ))) := by
          rw [Int.floor_add_fract]
          ring
        _ = _ := by ring
    have hfloor :
        Int.floor y =
          (c : ℤ) * Int.floor (y / (c : ℝ)) + (b.val : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor
      · have hle :
            (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
              (b.val : ℝ) ≤ y := by
          nlinarith [hrep, hleft]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hle
      · have hlt :
            y < (c : ℝ) * (Int.floor (y / (c : ℝ)) : ℝ) +
              (b.val : ℝ) + 1 := by
          nlinarith [hrep, hright]
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hlt
    rw [hfloor]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, zero_add]
    exact ZMod.natCast_zmod_val b

end

end Agafonov.Wall1949
