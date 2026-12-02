import Agafonov.Wall1949.WallDeBruijnGNormal
import Agafonov.Wall1949.WallGreedyOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A rapid-growth counterexample to unrestricted concatenation

Wall's printed assertion in *Normal Numbers* (1949), Part Three,
Section 5, says that concatenating the rooted cycles of any sequence
of pairwise distinct positive orders gives a Class II number. The
erratum E-ANY-CONCAT records that this is false. The recursive
orders below make the next cycle's initial zero run longer than
three times the entire preceding prefix. The compiled cyclic-window
theorem verifies that the blocks are precisely Wall's de Bruijn
cycles, and the compiled Class-II/normality equivalence transfers
the frequency obstruction to the associated real.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

private def wallRapidState : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | i + 1 =>
      let s := (wallRapidState i).2
      ((s + 1) ^ 2, s + 2 ^ ((s + 1) ^ 2))

private def wallRapidTotal (i : ℕ) : ℕ :=
  (wallRapidState i).2

private def wallRapidOrders (i : ℕ) : ℕ :=
  (wallRapidState i).1

private theorem wallRapidTotal_zero : wallRapidTotal 0 = 2 := rfl

private theorem wallRapidOrders_zero : wallRapidOrders 0 = 1 := rfl

private theorem wallRapidTotal_succ (i : ℕ) :
    wallRapidTotal (i + 1) =
      wallRapidTotal i + 2 ^ wallRapidOrders (i + 1) := rfl

private theorem wallRapidOrders_succ (i : ℕ) :
    wallRapidOrders (i + 1) = (wallRapidTotal i + 1) ^ 2 := rfl

private theorem wallRapidOrders_pos (i : ℕ) :
    0 < wallRapidOrders i := by
  induction i with
  | zero =>
      rw [wallRapidOrders_zero]
      omega
  | succ i _ih =>
      rw [wallRapidOrders_succ]
      exact pow_pos (by omega) _

private theorem wallRapidNat_succ_le_two_pow (m : ℕ) :
    m + 1 ≤ 2 ^ m := by
  induction m with
  | zero =>
      norm_num
  | succ m ih =>
      have hp : 1 ≤ 2 ^ m :=
        Nat.succ_le_iff.mpr (pow_pos (by decide : 0 < (2 : ℕ)) _)
      calc
        m + 1 + 1 ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih hp
        _ = 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_two]

private theorem wallRapidOrders_lt_two_pow (i : ℕ) :
    wallRapidOrders i < 2 ^ wallRapidOrders i :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (wallRapidNat_succ_le_two_pow _)

private theorem wallRapidTotal_ge_period (i : ℕ) :
    2 ^ wallRapidOrders i ≤ wallRapidTotal i := by
  induction i with
  | zero =>
      norm_num [wallRapidTotal_zero, wallRapidOrders_zero]
  | succ i _ih =>
      rw [wallRapidTotal_succ]
      exact Nat.le_add_left _ _

private theorem wallRapidTotal_eq_blockStart (i : ℕ) :
    wallRapidTotal i = wallBlockStart wallRapidOrders (i + 1) := by
  induction i with
  | zero =>
      rw [wallRapidTotal_zero, wallBlockStart_succ]
      simp [wallBlockStart, wallRapidOrders_zero]
  | succ i ih =>
      rw [wallRapidTotal_succ, wallBlockStart_succ, ih]

private theorem wallRapidBlockStart_ge (i : ℕ) :
    i ≤ wallBlockStart wallRapidOrders i := by
  induction i with
  | zero =>
      simp [wallBlockStart]
  | succ i ih =>
      rw [wallBlockStart_succ]
      have hp : 0 < 2 ^ wallRapidOrders i :=
        pow_pos (by decide : 0 < (2 : ℕ)) _
      omega

private theorem wallRapidNext_gt_three_times_start (i : ℕ) :
    3 * wallBlockStart wallRapidOrders (i + 1) <
      wallRapidOrders (i + 1) := by
  rw [← wallRapidTotal_eq_blockStart, wallRapidOrders_succ]
  have hreal :
      3 * (wallRapidTotal i : ℝ) <
        ((wallRapidTotal i : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((wallRapidTotal i : ℝ) - (1 / 2 : ℝ))]
  exact_mod_cast hreal

private theorem wallRapidOrders_lt_succ (i : ℕ) :
    wallRapidOrders i < wallRapidOrders (i + 1) := by
  have hpow := wallRapidOrders_lt_two_pow i
  have htotal := wallRapidTotal_ge_period i
  have hlarge := wallRapidNext_gt_three_times_start i
  rw [← wallRapidTotal_eq_blockStart] at hlarge
  have hnext : wallRapidTotal i < wallRapidOrders (i + 1) := by omega
  exact (lt_of_lt_of_le hpow htotal).trans hnext

private theorem wallRapidOrders_strictMono :
    StrictMono wallRapidOrders :=
  strictMono_nat_of_lt_succ wallRapidOrders_lt_succ

private theorem wallRapidOrders_injective :
    Function.Injective wallRapidOrders :=
  wallRapidOrders_strictMono.injective

/-- The finite cycle is Wall's rooted periodic leading-bit cycle. -/
private def wallRapidCycles (i : ℕ) :
    Fin (2 ^ wallRapidOrders i) → Fin 2 :=
  fun t =>
    wallCycleBit (wallRapidOrders i)
      (Nat.succ_le_of_lt (wallRapidOrders_pos i)) t.val

private theorem wallCycleBit_add_mul_period
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ q t : ℕ,
      wallCycleBit n hn (t + q * 2 ^ n) = wallCycleBit n hn t := by
  intro q
  induction q with
  | zero =>
      intro t
      simp
  | succ q ih =>
      intro t
      have hindex :
          t + (q + 1) * 2 ^ n =
            (t + q * 2 ^ n) + 2 ^ n := by
        rw [Nat.succ_mul]
        omega
      calc
        wallCycleBit n hn (t + (q + 1) * 2 ^ n) =
            wallCycleBit n hn ((t + q * 2 ^ n) + 2 ^ n) := by
              rw [hindex]
        _ = wallCycleBit n hn (t + q * 2 ^ n) :=
          wallCycleBit_periodic n hn (t + q * 2 ^ n)
        _ = wallCycleBit n hn t := ih t

private theorem wallCycleBit_mod_period
    (n : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    wallCycleBit n hn (t % 2 ^ n) = wallCycleBit n hn t := by
  have hdecomp : t = t % 2 ^ n + (t / 2 ^ n) * 2 ^ n := by
    calc
      t = t % 2 ^ n + 2 ^ n * (t / 2 ^ n) :=
        (Nat.mod_add_div t (2 ^ n)).symm
      _ = t % 2 ^ n + (t / 2 ^ n) * 2 ^ n := by
        rw [Nat.mul_comm]
  rw [hdecomp]
  have hrem : t % 2 ^ n < 2 ^ n :=
    Nat.mod_lt t (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hmod :
      (t % 2 ^ n + t / 2 ^ n * 2 ^ n) % 2 ^ n = t % 2 ^ n := by
    rw [Nat.add_mod, Nat.mul_mod_left]
    rw [Nat.mod_eq_of_lt hrem, Nat.add_zero, Nat.mod_eq_of_lt hrem]
  rw [hmod]
  exact (wallCycleBit_add_mul_period n hn (t / 2 ^ n) (t % 2 ^ n)).symm

private theorem wallRapidCyclicWindow
    (i : ℕ) (t : Fin (2 ^ wallRapidOrders i)) :
    wallCyclicWindow (wallRapidOrders i) (wallRapidCycles i) t =
      fun j : Fin (wallRapidOrders i) =>
        wallCycleBit (wallRapidOrders i)
          (Nat.succ_le_of_lt (wallRapidOrders_pos i))
          (t.val + j.val) := by
  funext j
  change
    wallCycleBit (wallRapidOrders i)
        (Nat.succ_le_of_lt (wallRapidOrders_pos i))
        ((t.val + j.val) % 2 ^ wallRapidOrders i) =
      wallCycleBit (wallRapidOrders i)
        (Nat.succ_le_of_lt (wallRapidOrders_pos i))
        (t.val + j.val)
  exact wallCycleBit_mod_period _ _ _

private theorem wallRapidCycles_isCyclicDeBruijn (i : ℕ) :
    IsCyclicDeBruijn (wallRapidOrders i) (wallRapidCycles i) := by
  intro w
  obtain ⟨t, ht, hunique⟩ :=
    wallCycle_deBruijn (wallRapidOrders i)
      (Nat.succ_le_of_lt (wallRapidOrders_pos i)) w
  refine ⟨t, ?_, ?_⟩
  · change wallCyclicWindow (wallRapidOrders i) (wallRapidCycles i) t = w
    rw [wallRapidCyclicWindow]
    exact ht
  · intro s hs
    apply hunique s
    change wallCyclicWindow (wallRapidOrders i) (wallRapidCycles i) s = w at hs
    rw [wallRapidCyclicWindow] at hs
    exact hs

private theorem wallWordIndex_zero_implies_zero
    (n : ℕ) (w : Fin n → Fin 2)
    (h : wallWordIndex 2 n w = 0) :
    ∀ t : Fin n, w t = 0 := by
  intro t
  have hterm :
      (w t).val * 2 ^ (n - (t.val + 1)) ≤
        wallWordIndex 2 n w := by
    unfold wallWordIndex
    exact Finset.single_le_sum
      (fun i _hi => Nat.zero_le ((w i).val * 2 ^ (n - (i.val + 1))))
      (Finset.mem_univ t)
  have hprod :
      (w t).val * 2 ^ (n - (t.val + 1)) = 0 := by
    have hle :
        (w t).val * 2 ^ (n - (t.val + 1)) ≤ 0 := by
      simpa [h] using hterm
    omega
  rcases mul_eq_zero.mp hprod with hv | hp
  · exact Fin.ext hv
  · exact False.elim ((pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hp)

/-- The compiled rooted cycle really starts with n zero digits. This is
derived from the public cyclic-window/state identity, not assumed from
a separately chosen rotation. -/
private theorem wallCycleBit_zero_prefix
    (n : ℕ) (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    wallCycleBit n hn j = 0 := by
  have hstate : (wallOrbitState n hn 0).val = 0 := by
    change (wallGreedy n (0 % 2 ^ n)).val = 0
    simp only [Nat.zero_mod]
    rfl
  have hindex := wallCycle_window_index n hn 0
  rw [hstate] at hindex
  have hzero := wallWordIndex_zero_implies_zero n
    (fun t : Fin n => wallCycleBit n hn (0 + t.val)) hindex
  simpa only [Nat.zero_add] using hzero ⟨j, hj⟩

private def wallRapidStream : ℕ → Fin 2 :=
  wallConcatStream wallRapidOrders wallRapidCycles

private theorem wallRapidStream_zero_run
    (i u : ℕ) (hu : u < wallRapidOrders i) :
    wallRapidStream (wallBlockStart wallRapidOrders i + u) = 0 := by
  have hperiod : u < 2 ^ wallRapidOrders i :=
    lt_trans hu (wallRapidOrders_lt_two_pow i)
  have hlo : wallBlockStart wallRapidOrders i ≤
      wallBlockStart wallRapidOrders i + u :=
    Nat.le_add_right _ _
  have hhi :
      wallBlockStart wallRapidOrders i + u <
        wallBlockStart wallRapidOrders (i + 1) := by
    rw [wallBlockStart_succ]
    omega
  change wallConcatStream wallRapidOrders wallRapidCycles
    (wallBlockStart wallRapidOrders i + u) = 0
  rw [wallConcatStream_at wallRapidOrders wallRapidCycles i
    (wallBlockStart wallRapidOrders i + u) hlo hhi]
  simp only [Nat.add_sub_cancel_left, wallPeriodicCycle, wallRapidCycles]
  rw [Nat.mod_eq_of_lt hperiod]
  exact wallCycleBit_zero_prefix (wallRapidOrders i)
    (Nat.succ_le_of_lt (wallRapidOrders_pos i)) hu

private theorem wallRapidStream_has_nonmax
    (N : ℕ) :
    ∃ j : ℕ, N ≤ j ∧ (wallRapidStream j).val < 2 - 1 := by
  refine ⟨wallBlockStart wallRapidOrders N,
    wallRapidBlockStart_ge N, ?_⟩
  have hz := wallRapidStream_zero_run N 0 (wallRapidOrders_pos N)
  rw [Nat.add_zero] at hz
  rw [hz]
  norm_num

private noncomputable def wallRapidReal : ℝ :=
  wallDigitsReal 2 (by decide) wallRapidStream

private theorem wallRapidReal_digit (j : ℕ) :
    wallDigit 2 (by decide) wallRapidReal j = wallRapidStream j :=
  wallDigitsReal_digit 2 (by decide) wallRapidStream
    wallRapidStream_has_nonmax j

private theorem wallRapidBlockCount_eq (N : ℕ) :
    blockCount wallRapidStream [0] N =
      Nat.count (fun t => wallRapidStream t = (0 : Fin 2)) N := by
  classical
  unfold Agafonov.blockCount Nat.count
  apply congrArg (fun p : ℕ → Bool => (List.range N).countP p)
  funext t
  apply Bool.eq_iff_iff.mpr
  simp [Agafonov.prefixList]

private theorem wallRapidZeroCountLower (i : ℕ) :
    wallRapidOrders (i + 1) ≤
      Nat.count (fun t => wallRapidStream t = (0 : Fin 2))
        (wallBlockStart wallRapidOrders (i + 1) +
          wallRapidOrders (i + 1)) := by
  classical
  let S := wallBlockStart wallRapidOrders (i + 1)
  let m := wallRapidOrders (i + 1)
  rw [Nat.count_eq_card_filter_range]
  change m ≤
    ((Finset.range (S + m)).filter
      (fun t => wallRapidStream t = (0 : Fin 2))).card
  have hsubset :
      Finset.Ico S (S + m) ⊆
        (Finset.range (S + m)).filter
          (fun t => wallRapidStream t = (0 : Fin 2)) := by
    intro t ht
    rcases Finset.mem_Ico.mp ht with ⟨hlo, hhi⟩
    have hu : t - S < m := by omega
    have hz := wallRapidStream_zero_run (i + 1) (t - S) hu
    have hteq : t = S + (t - S) := by omega
    have hzt : wallRapidStream t = 0 := by
      rw [hteq]
      simpa [S] using hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hhi, hzt⟩
  calc
    m = (Finset.Ico S (S + m)).card := by
      rw [Nat.card_Ico]
      omega
    _ ≤ _ := Finset.card_le_card hsubset

private theorem wallRapidStream_not_normal :
    ¬ Agafonov.IsNormal wallRapidStream := by
  intro hnormal
  obtain ⟨N₀, hN₀⟩ := hnormal [0] 2 (by decide)
  let i := N₀
  let S := wallBlockStart wallRapidOrders (i + 1)
  let m := wallRapidOrders (i + 1)
  let N := S + m
  have hstart : N₀ + 1 ≤ S := by
    simpa [i, S] using wallRapidBlockStart_ge (N₀ + 1)
  have hNge : N₀ ≤ N := by
    dsimp [N]
    omega
  have hcountLower : m ≤
      Nat.count (fun t => wallRapidStream t = (0 : Fin 2)) (S + m) := by
    change wallRapidOrders (i + 1) ≤
      Nat.count (fun t => wallRapidStream t = (0 : Fin 2))
        (wallBlockStart wallRapidOrders (i + 1) +
          wallRapidOrders (i + 1))
    exact wallRapidZeroCountLower i
  have hlarge : 3 * S < m := by
    change 3 * wallBlockStart wallRapidOrders (i + 1) <
      wallRapidOrders (i + 1)
    exact wallRapidNext_gt_three_times_start i
  have hbad : 3 * N <
      4 * Nat.count (fun t => wallRapidStream t = (0 : Fin 2)) N := by
    change 3 * (S + m) <
      4 * Nat.count (fun t => wallRapidStream t = (0 : Fin 2)) (S + m)
    omega
  have hcountEq := wallRapidBlockCount_eq N
  have hbadBlock :
      3 * N < 4 * blockCount wallRapidStream [0] N := by
    rw [hcountEq]
    exact hbad
  have hupper :
      4 * blockCount wallRapidStream [0] N ≤ 3 * N := by
    have hh := (hN₀ N hNge).1
    change
      2 * (2 ^ 1 * blockCount wallRapidStream [0] N) ≤
        2 * N + N at hh
    norm_num at hh
    omega
  omega

private theorem wallRapidStream_not_classII :
    ¬ WallClassII 2 (by decide) wallRapidReal := by
  intro h
  have hnormal :=
    (wallClassII_iff_isNormal 2 (by decide) wallRapidReal).mp h
  have heq :
      wallDigit 2 (by decide) wallRapidReal = wallRapidStream := by
    funext j
    exact wallRapidReal_digit j
  rw [heq] at hnormal
  exact wallRapidStream_not_normal hnormal

/-- Wall's unrestricted concatenation assertion is false. The orders
are positive and pairwise distinct, every block is the compiled rooted
de Bruijn cycle of its order, and the concatenation is neither normal
nor a Class II real. Wall (1949), Part Three, Section 5; erratum
E-ANY-CONCAT. -/
theorem wall_unrestricted_concat_counterexample :
    ∃ n : ℕ → ℕ, ∃ hn : ∀ i, 1 ≤ n i,
      Function.Injective n ∧
      (∀ i, 0 < n i) ∧
      (∀ i, IsCyclicDeBruijn (n i)
        (fun t : Fin (2 ^ n i) => wallCycleBit (n i) (hn i) t.val)) ∧
      ¬ Agafonov.IsNormal
        (wallConcatStream n
          (fun i t => wallCycleBit (n i) (hn i) t.val)) ∧
      ¬ WallClassII 2 (by decide)
        (wallDigitsReal 2 (by decide)
          (wallConcatStream n
            (fun i t => wallCycleBit (n i) (hn i) t.val))) := by
  refine ⟨wallRapidOrders,
    fun i => Nat.succ_le_of_lt (wallRapidOrders_pos i),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact wallRapidOrders_injective
  · intro i
    exact wallRapidOrders_pos i
  · intro i
    exact wallRapidCycles_isCyclicDeBruijn i
  · change ¬ Agafonov.IsNormal wallRapidStream
    exact wallRapidStream_not_normal
  · change ¬ WallClassII 2 (by decide) wallRapidReal
    exact wallRapidStream_not_classII

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wall_unrestricted_concat_counterexample
