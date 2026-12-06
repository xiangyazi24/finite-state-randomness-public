module
public import Agafonov.Algthermo.Energy.ReturnLaw
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Length moments of the first-return law

The geometric tail bound in the return-code lemma of §4 of
*Partition functions of finite-state energies and loss of normality*
implies summability of every natural power of the return length.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open scoped BigOperators

private theorem returnLength_floor_bounds {L r k : ℕ} (hL : 0 < L) (hr : 0 < r)
    (hk : (L - 1) / r = k) : k * r < L ∧ L ≤ (k + 1) * r := by
  have hlo : k * r ≤ L - 1 := hk ▸ Nat.div_mul_le_self (L - 1) r
  have hhi : L - 1 < (k + 1) * r :=
    (Nat.div_lt_iff_lt_mul hr).mp (by rw [hk]; exact Nat.lt_succ_self k)
  omega

private theorem returnLength_polynomial_geometric (r p : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ => ((((k + 1) * r : ℕ) : ℝ) ^ p) * ρ ^ k := by
  have hnorm : ‖ρ‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hρ0] using hρ1
  have hbase := summable_pow_mul_geometric_of_norm_lt_one p hnorm
  have hshift : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ p) * ρ ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 hbase
  refine (hshift.mul_left ((r : ℝ) ^ p * ρ⁻¹)).congr fun k => ?_
  rw [Nat.cast_mul, mul_pow, pow_succ]
  calc
    _ = (ρ⁻¹ * ρ) * (((k + 1 : ℕ) : ℝ) ^ p * (r : ℝ) ^ p * ρ ^ k) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hρ0.ne', one_mul]

/-- All natural moments of the return length are summable under the exact
first-return probability weights. -/
theorem firstReturnWeight_length_pow_summable {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) (p : ℕ) :
    Summable fun y : {y : List (Fin b) // FirstReturnWord v y} =>
      firstReturnWeight y * (y.val.length : ℝ) ^ p := by
  classical
  let R := {y : List (Fin b) // FirstReturnWord v y}
  let r := v.length
  let ρ : ℝ := 1 - ((b : ℝ) ^ r)⁻¹
  let q : R → ℝ := firstReturnWeight
  let g : R → ℝ := fun y => q y * (y.val.length : ℝ) ^ p
  let S : ℕ → Set R := fun k => {y | (y.val.length - 1) / r = k}
  let cap : ℕ → ℝ := fun k => (((k + 1) * r : ℕ) : ℝ) ^ p
  let tail : ℕ → R → ℝ := fun k y => if k * r < y.val.length then q y else 0
  have hr : 0 < r := List.length_pos_iff.mpr hv
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hpow : (1 : ℝ) < (b : ℝ) ^ r := one_lt_pow₀ hbR hr.ne'
  have hρ0 : 0 < ρ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hpow)
  have hρ1 : ρ < 1 := sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans hpow))
  have hq : Summable q := (firstReturnWeight_hasSum hb hv).summable
  have hq0 (y : R) : 0 ≤ q y := firstReturnWeight_nonneg y
  have hg0 (y : R) : 0 ≤ g y := mul_nonneg (hq0 y) (pow_nonneg (Nat.cast_nonneg _) _)
  have hcap0 (k : ℕ) : 0 ≤ cap k := pow_nonneg (Nat.cast_nonneg _) _
  have bounds (k : ℕ) (y : S k) :
      k * r < y.val.val.length ∧ y.val.val.length ≤ (k + 1) * r :=
    returnLength_floor_bounds
      (List.length_pos_iff.mpr (firstReturnWord_ne_nil hv y.val.property)) hr y.property
  have htail (k : ℕ) : Summable (tail k) := by
    refine hq.of_nonneg_of_le (fun y => ?_) (fun y => ?_)
    · unfold tail
      split_ifs
      · exact hq0 y
      · exact le_rfl
    · unfold tail
      split_ifs
      · exact le_rfl
      · exact hq0 y
  have hshellMass (k : ℕ) : (∑' y : S k, q y.val) ≤ ρ ^ k := by
    rw [tsum_subtype]
    have hle : (∑' y, (S k).indicator q y) ≤ ∑' y, tail k y := by
      apply (hq.indicator (S k)).tsum_le_tsum _ (htail k)
      intro y
      by_cases hmem : y ∈ S k
      · rw [Set.indicator_of_mem hmem, show tail k y = q y from
          ite_eq_left (bounds k ⟨y, hmem⟩).1]
      · rw [Set.indicator_of_notMem hmem]
        unfold tail
        split_ifs
        · exact hq0 y
        · exact le_rfl
    exact hle.trans (firstReturnWeight_tsum_tail_le hb hv k)
  have hrowPoint (k : ℕ) (y : S k) : g y.val ≤ q y.val * cap k := by
    apply mul_le_mul_of_nonneg_left _ (hq0 y.val)
    have hlen : (y.val.val.length : ℝ) ≤ (((k + 1) * r : ℕ) : ℝ) := by
      exact_mod_cast (bounds k y).2
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlen _
  have hrowDom (k : ℕ) : Summable (fun y : S k => q y.val * cap k) :=
    (hq.comp_injective Subtype.val_injective).mul_right (cap k)
  have hrow (k : ℕ) : Summable (fun y : S k => g y.val) :=
    (hrowDom k).of_nonneg_of_le (fun y => hg0 y.val) (hrowPoint k)
  have hrowLe (k : ℕ) : (∑' y : S k, g y.val) ≤ cap k * ρ ^ k := by
    calc
      _ ≤ ∑' y : S k, q y.val * cap k := (hrow k).tsum_le_tsum (hrowPoint k) (hrowDom k)
      _ = (∑' y : S k, q y.val) * cap k := tsum_mul_right
      _ ≤ ρ ^ k * cap k := mul_le_mul_of_nonneg_right (hshellMass k) (hcap0 k)
      _ = _ := mul_comm _ _
  have hpartition (y : R) : ∃! k, y ∈ S k := by
    refine ⟨(y.val.length - 1) / r, rfl, fun k hk => ?_⟩
    exact hk.symm
  have hrows : Summable (fun k => ∑' y : S k, g y.val) :=
    (returnLength_polynomial_geometric r p hρ0 hρ1).of_nonneg_of_le
      (fun k => tsum_nonneg (fun y : S k => hg0 y.val)) hrowLe
  exact (summable_partition (s := S) hg0 hpartition).2 ⟨hrow, hrows⟩

/-- The first length moment is finite. -/
theorem firstReturnWeight_length_summable {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) :
    Summable fun y : {y : List (Fin b) // FirstReturnWord v y} =>
      firstReturnWeight y * (y.val.length : ℝ) := by
  simpa only [pow_one] using firstReturnWeight_length_pow_summable hb hv 1

/-- The second length moment is finite. -/
theorem firstReturnWeight_length_sq_summable {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) :
    Summable fun y : {y : List (Fin b) // FirstReturnWord v y} =>
      firstReturnWeight y * (y.val.length : ℝ) ^ 2 :=
  firstReturnWeight_length_pow_summable hb hv 2


end Agafonov.Algthermo.Energy
