module
public import Agafonov.Algthermo.NormalMirror
@[expose] public section

/-!
# Word counts in forward and reversed copies

The full copies in a repeated-prefix stage of Theorem 7.6 inherit
normal frequencies from the underlying tape. The only errors are
windows crossing a copy boundary.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage Filter Topology
open scoped BigOperators

noncomputable section

/-- The binary uniform count discrepancy on an interval of starts. -/
def copyDiscrepancy (x : Tape) (w : Word) (a n : ℕ) : ℝ :=
  |(2 : ℝ)^w.length * cutSegmentCount x w a n - n|

/-- Discrepancies of adjacent start intervals satisfy the triangle inequality. -/
theorem copyDiscrepancy_add_le (x : Tape) (w : Word) (a n k : ℕ) :
    copyDiscrepancy x w a (n+k) ≤ copyDiscrepancy x w a n + copyDiscrepancy x w (a+n) k := by
  unfold copyDiscrepancy
  rw [cutSegmentCount_add, Nat.cast_add, Nat.cast_add, mul_add]
  have he : (2 : ℝ)^w.length * ↑(cutSegmentCount x w a n) +
      (2 : ℝ)^w.length * ↑(cutSegmentCount x w (a+n) k) - (↑n + ↑k) =
      ((2 : ℝ)^w.length * ↑(cutSegmentCount x w a n) - ↑n) +
      ((2 : ℝ)^w.length * ↑(cutSegmentCount x w (a+n) k) - ↑k) := by ring
  rw [he]
  exact abs_add_le _ _

/-- The discrepancy of a partial copy is bounded by its length times
the trivial single-start bound. -/
theorem copyDiscrepancy_le_length (x : Tape) (w : Word) (a n : ℕ) :
    copyDiscrepancy x w a n ≤ (2 : ℝ)^w.length * n := by
  have hp : 1 ≤ (2 : ℝ)^w.length := one_le_pow₀ (by norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (cutSegmentCount x w a n : ℝ) ≤ n := by
    exact_mod_cast cutSegmentCount_le_length x w a n
  have hl := mul_nonneg (show (0 : ℝ) ≤ (2 : ℝ)^w.length by positivity)
    (Nat.cast_nonneg (cutSegmentCount x w a n))
  have hu := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ (2 : ℝ)^w.length by positivity)
  have hs := mul_le_mul_of_nonneg_right hp hn
  unfold copyDiscrepancy
  apply abs_le.2
  simp only [one_mul] at hs
  constructor <;> linarith only [hn, hl, hu, hs]

private theorem count_inside_copy (x : Tape) (w v : Word) (a : ℕ)
    (hv : ∀ i < v.length, x (a+i) = v[i]?.getD 0) :
    let r := v.length+1-w.length
    cutSegmentCount x w a r = finiteWordStartCount v r w := by
  intro r
  unfold cutSegmentCount finiteWordStartCount
  apply Finset.sum_congr rfl
  intro i hi
  have hit := Finset.mem_range.mp hi
  have hw : prefixList (fun j => x (a+i+j)) w.length = finiteWordWindow v i w.length := by
    unfold prefixList finiteWordWindow
    congr 1
    funext z
    have hz := z.isLt
    change x (a+i+z.val) = _
    rw [Nat.add_assoc, hv _ (by omega)]
  simp [blockIndicator, hw]

private theorem count_add_boundary (x : Tape) (w : Word) (a L : ℕ) (hw : w ≠ []) :
    let r := L+1-w.length
    cutSegmentCount x w a r ≤ cutSegmentCount x w a L ∧
      cutSegmentCount x w a L ≤ cutSegmentCount x w a r + w.length := by
  intro r
  have hw' : 0 < w.length := List.length_pos_iff_ne_nil.mpr hw
  have hr : r ≤ L := by dsimp [r]; omega
  have hb : L-r ≤ w.length := by dsimp [r]; omega
  have h := cutSegmentCount_add x w a r (L-r)
  rw [Nat.add_sub_of_le hr] at h
  have ht := cutSegmentCount_le_length x w (a+r) (L-r)
  omega

/-- A complete forward or reversed copy of a sufficiently long normal
prefix has discrepancy at most any prescribed positive fraction of
its length, uniformly over its surroundings. -/
theorem normal_copyDiscrepancy {y : Tape} (hy : IsNormal y) (w : Word) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ (x : Tape) (a : ℕ) (rev : Bool),
      (∀ i < L, x (a+i) =
        ((if rev then (prefixList y L).reverse else prefixList y L)[i]?).getD 0) →
      copyDiscrepancy x w a L ≤ ε * L := by
  by_cases hw : w = []
  · subst w
    exact ⟨0, fun L _ x a _ _ => by simpa [copyDiscrepancy, cutSegmentCount, blockIndicator] using mul_nonneg hε.le (Nat.cast_nonneg L)⟩
  let q : ℝ := (2 : ℝ)^w.length
  have hq : 0 ≤ q := by dsimp [q]; positivity
  obtain ⟨e₀, he₀⟩ := exists_nat_ge (2 / ε)
  let e := e₀+1
  have he : 0 < e := Nat.succ_pos _
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hεe : 2 ≤ ε * (e : ℝ) := by
    have h : (2 : ℝ) / ε ≤ e := he₀.trans (by dsimp [e]; norm_num)
    linarith only [(div_le_iff₀ hε).mp h]
  obtain ⟨N₁, hN₁⟩ := hy w e he
  obtain ⟨N₂, hN₂⟩ := hy w.reverse e he
  obtain ⟨D, hD⟩ := exists_nat_ge (2 * q * w.length / ε)
  refine ⟨max (max N₁ N₂) (max D w.length), ?_⟩
  intro L hL x a rev hread
  let v := prefixList y L
  let u := if rev then v.reverse else v
  let z := if rev then w.reverse else w
  have hv : v.length = L := prefix_length _ _
  have hu : u.length = L := by cases rev <;> simp [u, hv]
  have hz : z.length = w.length := by cases rev <;> simp [z]
  have hsmall : w.length ≤ L := (le_max_right D w.length).trans ((le_max_right _ _).trans hL)
  have hDz : 2 * q * w.length ≤ ε * (L : ℝ) := by
    have hDL : (D : ℝ) ≤ L := by
      exact_mod_cast (le_max_left D w.length).trans ((le_max_right _ _).trans hL)
    linarith only [(div_le_iff₀ hε).mp (hD.trans hDL)]
  have hx := count_add_boundary x w a L hw
  have hy' := count_add_boundary y z 0 L (by cases rev <;> simp [z, hw])
  have hxc := count_inside_copy x w u a (by simpa only [hu] using hread)
  have hyc := count_inside_copy y z v 0 (by
    intro i hi
    rw [zero_add, List.getElem?_eq_getElem hi, Option.getD_some]
    simp [v, prefixList])
  rw [hu] at hxc
  rw [hv, hz] at hyc
  have heq : cutSegmentCount x w a (L+1-w.length) =
      cutSegmentCount y z 0 (L+1-w.length) := by
    rw [hxc, hyc]
    cases rev with
    | false => rfl
    | true =>
        have hlen : w.length ≤ v.length := by rw [hv]; exact hsmall
        have h := finiteWordStartCount_reverse v w (v.length+1-w.length) le_rfl hlen
        simpa [hv, u, z, finiteWordStartCount] using h
  have hy₀ : cutSegmentCount y z 0 L = blockCount y z L := by
    simp only [cutSegmentCount, blockCount_eq_sum, zero_add]
  have hcount : cutSegmentCount x w a L ≤ blockCount y z L + w.length ∧
      blockCount y z L ≤ cutSegmentCount x w a L + w.length := by
    dsimp only at hx hy'
    rw [hz, ← heq, hy₀] at hy'
    omega
  have hnorm : e*(2^z.length*blockCount y z L) ≤ e*L+L ∧
      e*L ≤ e*(2^z.length*blockCount y z L)+L := by
    cases rev
    · exact hN₁ _ ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hL))
    · exact hN₂ _ ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hL))
  rw [hz] at hnorm
  have hnorm₁ : (e : ℝ)*(q*blockCount y z L) ≤ e*L+L := by
    dsimp [q]
    exact_mod_cast hnorm.1
  have hnorm₂ : (e : ℝ)*L ≤ e*(q*blockCount y z L)+L := by
    dsimp [q]
    exact_mod_cast hnorm.2
  have hcomp₁ : (cutSegmentCount x w a L : ℝ) ≤ blockCount y z L + w.length := by
    exact_mod_cast hcount.1
  have hcomp₂ : (blockCount y z L : ℝ) ≤ cutSegmentCount x w a L + w.length := by
    exact_mod_cast hcount.2
  have hεL := mul_le_mul_of_nonneg_right hεe (Nat.cast_nonneg L)
  have hn₁ : q * blockCount y z L - L ≤ ε * L / 2 := by
    apply le_of_mul_le_mul_left _ heR
    linarith only [hnorm₁, hεL]
  have hn₂ : (L : ℝ) - q * blockCount y z L ≤ ε * L / 2 := by
    apply le_of_mul_le_mul_left _ heR
    linarith only [hnorm₂, hεL]
  change |q * cutSegmentCount x w a L - L| ≤ ε * L
  exact abs_le.2 ⟨by linarith only [mul_le_mul_of_nonneg_left hcomp₂ hq, hn₂, hDz],
    by linarith only [mul_le_mul_of_nonneg_left hcomp₁ hq, hn₁, hDz]⟩

end

end Agafonov.Algthermo.StorageGibbs
