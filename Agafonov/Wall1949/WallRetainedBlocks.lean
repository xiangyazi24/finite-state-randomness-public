import Agafonov.Wall1949.WallTheoremSeven
import Agafonov.NivenEquivalence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wall 1949, Section 3: retained blocks, the extension of Theorem 7

D. D. Wall, *Normal numbers* (1949), Section 3, the extension of Theorem 7:
for `x` of Class III in radix `r`, `1 ≤ m ≤ k` and any offset `s`, the real
whose digits are the first `m` digits of each consecutive packet of `k` digits
of `x`, after the offset `s` (digit `j` is the digit of `x` at
`s + k (j / m) + j % m`), is again of Class III (`wallRetainedBlocks_classIII`).
Theorem 7 is the case `m = 1`. The hypothesis
`m ≤ k` is needed: for `m > k` the retained windows overlap, and with
`r = 2`, `k = 1`, `m = 2` the word `01` has frequency `1/8`.
-/

open Filter Topology Classical
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

private def wallRetainedIndex (k m j : ℕ) : ℕ :=
  k * (j / m) + j % m

def wallRetainedDigit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (s k m : ℕ) (j : ℕ) : Fin r :=
  wallDigit r hr x (s + wallRetainedIndex k m j)

/-- Retain the first m digits of each consecutive k-digit packet,
after the initial offset s. The positional real is formed with the
existing radix-series constructor.
Wall (1949), Section 3, extension of Theorem 7. -/
def wallRetainedBlockReal (r : ℕ) (hr : 2 ≤ r)
    (x : ℝ) (s k m : ℕ) : ℝ :=
  wallDigitsReal r hr (wallRetainedDigit r hr x s k m)

private theorem wallRetainedIndex_injective (k m : ℕ)
    (hm : 0 < m) (hmk : m ≤ k) :
    Function.Injective (wallRetainedIndex k m) := by
  have hk : 0 < k := lt_of_lt_of_le hm hmk
  have hrem (j : ℕ) : j % m < k :=
    (Nat.mod_lt j hm).trans_le hmk
  have hquot (j : ℕ) :
      wallRetainedIndex k m j / k = j / m := by
    unfold wallRetainedIndex
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk]
    simp [Nat.div_eq_of_lt (hrem j)]
  have hmod (j : ℕ) :
      wallRetainedIndex k m j % k = j % m := by
    unfold wallRetainedIndex
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (hrem j)
  intro i j hij
  have hq := congrArg (fun n : ℕ => n / k) hij
  have hr := congrArg (fun n : ℕ => n % k) hij
  rw [hquot i, hquot j] at hq
  rw [hmod i, hmod j] at hr
  calc
    i = i % m + m * (i / m) := (Nat.mod_add_div i m).symm
    _ = j % m + m * (j / m) := by rw [hr, hq]
    _ = j := Nat.mod_add_div j m

private def wallRetainedPlace
    (k m L : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (t : ℕ) (i : Fin L) : Fin (k * L) := by
  have hi : i.val < L := i.isLt
  have hL : 0 < L := by omega
  have hmul :
      m + L - 1 ≤ m * L := by
    have hone : 1 ≤ m := hm
    have hsub : L - 1 ≤ m * (L - 1) := by
      calc
        L - 1 = 1 * (L - 1) := by simp
        _ ≤ m * (L - 1) := Nat.mul_le_mul_right _ hone
    have heq : m + m * (L - 1) = m * L := by
      have hrec : L - 1 + 1 = L := Nat.sub_add_cancel hL
      calc
        m + m * (L - 1) = m * (L - 1 + 1) := by ring
        _ = m * L := by rw [hrec]
    omega
  have hsum : t % m + i.val < m * L := by
    have hmod := Nat.mod_lt t hm
    have hi := i.isLt
    omega
  have hquot : (t % m + i.val) / m < L := by
    by_contra hnot
    have hle : L ≤ (t % m + i.val) / m := Nat.le_of_not_gt hnot
    have hprod : m * L ≤ m * ((t % m + i.val) / m) :=
      Nat.mul_le_mul_left m hle
    have hmod := Nat.mod_add_div (t % m + i.val) m
    omega
  have hrem : (t % m + i.val) % m < k :=
    (Nat.mod_lt _ hm).trans_le hmk
  have hbound :
      wallRetainedIndex k m (t % m + i.val) < k * L := by
    change
      k * ((t % m + i.val) / m) + (t % m + i.val) % m <
        k * L
    calc
      _ < k * ((t % m + i.val) / m) + k :=
        Nat.add_lt_add_left hrem _
      _ = k * (((t % m + i.val) / m) + 1) := by ring
      _ ≤ k * L := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hquot)
  exact ⟨wallRetainedIndex k m (t % m + i.val), hbound⟩

private theorem wallRetainedPlace_injective
    (k m L : ℕ) (hm : 0 < m) (hmk : m ≤ k) (t : ℕ) :
    Function.Injective (wallRetainedPlace k m L hm hmk t) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  change wallRetainedIndex k m (t % m + i.val) =
    wallRetainedIndex k m (t % m + j.val) at hv
  have hi := wallRetainedIndex_injective k m hm hmk hv
  exact Nat.add_left_cancel hi

private theorem wallRetainedIndex_grouped
    (k m L : ℕ) (hm : 0 < m) (t h i : ℕ) :
    wallRetainedIndex k m (m * L * h + t + i) =
      k * (t / m) + (k * L) * h +
        wallRetainedIndex k m (t % m + i) := by
  have hdecomp : t % m + m * (t / m) = t := Nat.mod_add_div t m
  have hindex :
      m * L * h + t + i = (t % m + i) + m * (t / m + L * h) := by
    calc
      m * L * h + t + i = t + i + m * (L * h) := by ring
      _ = (t % m + m * (t / m)) + i + m * (L * h) := by
        rw [hdecomp]
      _ = (t % m + i) + m * (t / m + L * h) := by ring
  have hquot :
      (m * L * h + t + i) / m =
        (t % m + i) / m + (t / m + L * h) := by
    rw [hindex, Nat.add_mul_div_left _ _ hm]
  have hrem :
      (m * L * h + t + i) % m = (t % m + i) % m := by
    rw [hindex, Nat.add_mul_mod_self_left]
  unfold wallRetainedIndex
  rw [hquot, hrem]
  ring

private theorem wallRetainedDigit_grouped
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (s k m L : ℕ)
    (hm : 0 < m) (hmk : m ≤ k)
    (t h : ℕ) (i : Fin L) :
    wallRetainedDigit r hr x s k m (m * L * h + t + i.val) =
      wallDigit r hr x
        ((s + k * (t / m)) + (k * L) * h +
          (wallRetainedPlace k m L hm hmk t i).val) := by
  unfold wallRetainedDigit
  have ht := wallRetainedIndex_grouped k m L hm t h i.val
  apply congrArg (wallDigit r hr x)
  change s + wallRetainedIndex k m (m * L * h + t + i.val) =
    (s + k * (t / m)) + (k * L) * h +
      wallRetainedIndex k m (t % m + i.val)
  rw [ht]
  ring

/-- Every retained digit stream from a Class-III real has arbitrarily
late nonmaximal digits, including when m equals k.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_nonmax
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      (wallRetainedDigit r hr x s k m j).val < r - 1 := by
  intro N
  have hk : 0 < k := lt_of_lt_of_le hm hmk
  obtain ⟨h, hh, hz⟩ :=
    wallEveryKthDigit_nonmax r hr x hx s k hk N
  refine ⟨m * h, ?_, ?_⟩
  · calc
      N ≤ h := hh
      _ = 1 * h := by simp
      _ ≤ m * h := Nat.mul_le_mul_right h hm
  · have hquot : (m * h) / m = h :=
      Nat.mul_div_cancel_left h hm
    have hrem : (m * h) % m = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨h, rfl⟩
    change (wallDigit r hr x
      (s + (k * ((m * h) / m) + (m * h) % m))).val < r - 1
    rw [hquot, hrem, Nat.add_zero]
    exact hz

/-- The retained digit series is canonical because zero (hence a
nonmaximal digit) occurs arbitrarily late in the retained positions.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlockReal_digit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) (n : ℕ) :
    wallDigit r hr (wallRetainedBlockReal r hr x s k m) n =
      wallDigit r hr x (s + k * (n / m) + n % m) := by
  rw [Nat.add_assoc]
  change wallDigit r hr
    (wallDigitsReal r hr (wallRetainedDigit r hr x s k m)) n =
    wallRetainedDigit r hr x s k m n
  exact wallDigitsReal_digit r hr
    (wallRetainedDigit r hr x s k m)
    (wallRetainedBlocks_nonmax r hr x hx s k m hm hmk) n


/-- The complete length-kL source words matching a length-L output
word at a fixed starting phase. Nonoverlap makes the selected places
pairwise distinct.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
def wallRetainedFillers
    (r k m L : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (t : ℕ) (w : Fin L → Fin r) :
    Finset (Fin (k * L) → Fin r) := by
  classical
  exact Finset.univ.filter (fun v =>
    ∀ i : Fin L, v (wallRetainedPlace k m L hm hmk t i) = w i)

/-- The number of compatible source superblocks is r to the number
of discarded positions.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetainedFillers_card
    (r k m L : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (t : ℕ) (w : Fin L → Fin r) :
    (wallRetainedFillers r k m L hm hmk t w).card = r ^ ((k - 1) * L) := by
  classical
  let retain : Fin L → Fin (k * L) :=
    wallRetainedPlace k m L hm hmk t
  have hInjective : Function.Injective retain :=
    wallRetainedPlace_injective k m L hm hmk t
  let R : Finset (Fin (k * L)) :=
    (Finset.univ : Finset (Fin L)).image retain
  have hRcard : R.card = L := by
    dsimp [R]
    rw [Finset.card_image_of_injective Finset.univ hInjective]
    simp
  have hRsub : R ⊆ (Finset.univ : Finset (Fin (k * L))) :=
    Finset.subset_univ _
  have hTotalCard :
      (Finset.univ : Finset (Fin (k * L))).card = k * L := by
    simp
  have hDiffCard :
      ((Finset.univ : Finset (Fin (k * L))) \ R).card =
        k * L - L := by
    have hparts := Finset.card_sdiff_add_card_eq_card hRsub
    rw [hRcard, hTotalCard] at hparts
    omega
  have hExp : k * L - L = (k - 1) * L := by
    have hkOne : k - 1 + 1 = k := Nat.sub_add_cancel (lt_of_lt_of_le hm hmk)
    have hmul : (k - 1) * L + L = k * L := by
      calc
        (k - 1) * L + L = (k - 1 + 1) * L := by ring
        _ = k * L := by rw [hkOne]
    omega
  let pre (j : Fin (k * L)) (hj : j ∈ R) : Fin L :=
    (Finset.mem_image.mp hj).choose
  have hpre (j : Fin (k * L)) (hj : j ∈ R) :
      retain (pre j hj) = j :=
    (Finset.mem_image.mp hj).choose_spec.2
  let allowed : Fin (k * L) → Finset (Fin r) :=
    fun j => if hj : j ∈ R then {w (pre j hj)} else Finset.univ
  have hFiller :
      wallRetainedFillers r k m L hm hmk t w =
        Fintype.piFinset allowed := by
    ext v
    simp only [wallRetainedFillers, Finset.mem_filter, Finset.mem_univ,
      true_and]
    change
      (∀ i : Fin L, v (retain i) = w i) ↔
        v ∈ Fintype.piFinset allowed
    rw [Fintype.mem_piFinset]
    constructor
    · intro hv j
      by_cases hj : j ∈ R
      · have hmatch : v j = w (pre j hj) := by
          have hi := hv (pre j hj)
          rw [hpre j hj] at hi
          exact hi
        change v j ∈ allowed j
        dsimp [allowed]
        simpa only [dif_pos hj, Finset.mem_singleton] using hmatch
      · dsimp [allowed]
        simp [hj]
    · intro hv i
      have hj : retain i ∈ R :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hmember := hv (retain i)
      change v (retain i) ∈ allowed (retain i) at hmember
      dsimp [allowed] at hmember
      simp only [dif_pos hj, Finset.mem_singleton] at hmember
      have hi : pre (retain i) hj = i :=
        hInjective (hpre (retain i) hj)
      simpa only [hi] using hmember
  have hAllowed (j : Fin (k * L)) :
      (allowed j).card = if j ∈ R then 1 else r := by
    by_cases hj : j ∈ R
    · simp [allowed, hj]
    · simp [allowed, hj]
  calc
    (wallRetainedFillers r k m L hm hmk t w).card =
        (Fintype.piFinset allowed).card := by
          rw [hFiller]
    _ = ∏ j : Fin (k * L), (allowed j).card := by
          rw [Fintype.card_piFinset]
    _ = ∏ j : Fin (k * L), (if j ∈ R then 1 else r) := by
          apply Finset.prod_congr rfl
          intro j _
          exact hAllowed j
    _ = ∏ j : Fin (k * L),
          (if j ∈ ((Finset.univ : Finset (Fin (k * L))) \ R)
            then r else 1) := by
          apply Finset.prod_congr rfl
          intro j _
          by_cases hj : j ∈ R <;> simp [hj]
    _ = r ^ (((Finset.univ : Finset (Fin (k * L))) \ R).card) := by
          rw [Fintype.prod_ite_mem]
          simp
    _ = r ^ ((k - 1) * L) := by
          rw [hDiffCard, hExp]



/-- An aligned output phase is exactly a sum of source superblock
counts over all compatible filler words.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_phase_superblock
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (s k m L : ℕ)
    (hm : 0 < m) (hmk : m ≤ k)
    (w : Fin L → Fin r) (t Q : ℕ) :
    (∑ h ∈ Finset.range Q,
      if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m (m * L * h + t + i.val) = w i
      then 1 else 0) =
      ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
        wallSuperblockCount r hr x (s + k * (t / m)) (k * L) v Q := by
  classical
  unfold wallSuperblockCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _hh
  let full : Fin (k * L) → Fin r :=
    fun j => wallDigit r hr x
      ((s + k * (t / m)) + (k * L) * h + j.val)
  have hpoint (i : Fin L) :
      wallRetainedDigit r hr x s k m (m * L * h + t + i.val) =
        full (wallRetainedPlace k m L hm hmk t i) :=
    wallRetainedDigit_grouped r hr x s k m L hm hmk t h i
  have hpred :
      (∀ i : Fin L,
        wallRetainedDigit r hr x s k m (m * L * h + t + i.val) = w i) ↔
      full ∈ wallRetainedFillers r k m L hm hmk t w := by
    simp only [wallRetainedFillers, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hmatch i
      exact (hpoint i).symm.trans (hmatch i)
    · intro hmatch i
      exact (hpoint i).trans (hmatch i)
  have hmatch (v : Fin (k * L) → Fin r) :
      (∀ j : Fin (k * L),
        wallDigit r hr x
          ((s + k * (t / m)) + (k * L) * h + j.val) = v j) ↔
      v = full := by
    constructor
    · intro hv
      funext j
      exact (hv j).symm
    · intro hv j
      rw [hv]
  calc
    (if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m (m * L * h + t + i.val) = w i
      then (1 : ℕ) else 0) =
        (if full ∈ wallRetainedFillers r k m L hm hmk t w
          then (1 : ℕ) else 0) := if_congr hpred rfl rfl
    _ = ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          if v = full then (1 : ℕ) else 0 := by
      rw [Finset.sum_ite_eq']
    _ = ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          if ∀ j : Fin (k * L),
            wallDigit r hr x
              ((s + k * (t / m)) + (k * L) * h + j.val) = v j
          then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (hmatch v).symm rfl rfl

/-- All starting positions of a retained output word, with no
restriction to packet-aligned starts.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
def wallRetainedStartCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (s k m L : ℕ)
    (w : Fin L → Fin r) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j =>
    ∀ i : Fin L,
      wallRetainedDigit r hr x s k m (j + i.val) = w i)).card

private theorem wallRetained_sum_split_mod
    (g : ℕ → ℕ) (L N : ℕ) :
    (∑ j ∈ Finset.range N, g j) =
      (∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
        g (L * h + t)) +
      (∑ t ∈ Finset.range (N % L),
        g (L * (N / L) + t)) := by
  have hN : N = (N / L) * L + N % L := by
    calc
      N = N % L + L * (N / L) := (Nat.mod_add_div N L).symm
      _ = (N / L) * L + N % L := by ac_rfl
  have hfull :
      (∑ j ∈ Finset.range ((N / L) * L), g j) =
        ∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
          g (L * h + t) := by
    calc
      _ = ∑ h ∈ Finset.range (N / L),
            ∑ t ∈ Finset.range L, g (h * L + t) :=
        Agafonov.sum_range_mul_eq_blocks g (N / L) L
      _ = ∑ t ∈ Finset.range L,
            ∑ h ∈ Finset.range (N / L), g (L * h + t) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro h _
        rw [Nat.mul_comm h L]
  calc
    (∑ j ∈ Finset.range N, g j) =
        (∑ j ∈ Finset.range ((N / L) * L), g j) +
          (∑ t ∈ Finset.range (N % L),
            g ((N / L) * L + t)) := by
      conv_lhs => rw [hN]
      rw [Finset.sum_range_add]
    _ = (∑ t ∈ Finset.range L, ∑ h ∈ Finset.range (N / L),
          g (L * h + t)) +
        (∑ t ∈ Finset.range (N % L),
          g (L * (N / L) + t)) := by
      rw [hfull, Nat.mul_comm (N / L) L]


/-- Exact all-start source-superblock projection. The complete
mL output phases contribute full length-kL source superblocks,
and the remaining number of starts is at most N modulo mL.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_projectedCounts
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k m L N : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (_hL : 0 < L) (w : Fin L → Fin r) :
    wallRetainedStartCount r hr x s k m L w N =
      (∑ t ∈ Finset.range (m * L),
        ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v (N / (m * L))) +
      (∑ t ∈ Finset.range (N % (m * L)),
        if ∀ i : Fin L,
          wallRetainedDigit r hr x s k m
            (m * L * (N / (m * L)) + t + i.val) = w i
        then 1 else 0) := by
  classical
  let g : ℕ → ℕ := fun j =>
    if ∀ i : Fin L,
      wallRetainedDigit r hr x s k m (j + i.val) = w i
    then 1 else 0
  have hcount :
      wallRetainedStartCount r hr x s k m L w N =
        ∑ j ∈ Finset.range N, g j := by
    unfold wallRetainedStartCount
    simp only [Finset.card_filter, g]
  rw [hcount, wallRetained_sum_split_mod g (m * L) N]
  have htail :
      (∑ t ∈ Finset.range (N % (m * L)),
        g (m * L * (N / (m * L)) + t)) =
      (∑ t ∈ Finset.range (N % (m * L)),
        if ∀ i : Fin L,
          wallRetainedDigit r hr x s k m
            (m * L * (N / (m * L)) + t + i.val) = w i
        then 1 else 0) := rfl
  rw [htail]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change
    (∑ h ∈ Finset.range (N / (m * L)),
      if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m
          (m * L * h + t + i.val) = w i
      then 1 else 0) =
    ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
      wallSuperblockCount r hr x (s + k * (t / m))
        (k * L) v (N / (m * L))
  exact wallRetained_phase_superblock
    r hr x s k m L hm hmk w t (N / (m * L))



/-- Summing the uniform superblock weights over a fiber of fillers
gives the uniform probability of the retained output word.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_fillerMass
    (r k L : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (S : Finset (Fin (k * L) → Fin r))
    (hcard : S.card =
      r ^ ((k - 1) * L)) :
    (∑ _v ∈ S,
        ((r : ℝ) ^ (k * L))⁻¹) =
      ((r : ℝ) ^ L)⁻¹ := by
  classical
  have hCardR : (S.card : ℝ) =
      (r : ℝ) ^ ((k - 1) * L) := by
    exact_mod_cast hcard
  have hExponent : (k - 1) * L + L = k * L := by
    calc
      (k - 1) * L + L = (k - 1 + 1) * L := by ring
      _ = k * L := by rw [Nat.sub_add_cancel hk]
  have hr0 : (r : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : r ≠ 0)
  have hA : (r : ℝ) ^ ((k - 1) * L) ≠ 0 :=
    pow_ne_zero _ hr0
  have hB : (r : ℝ) ^ L ≠ 0 :=
    pow_ne_zero _ hr0
  change (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹) =
    ((r : ℝ) ^ L)⁻¹
  calc
    (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹) =
        (S.card : ℝ) * ((r : ℝ) ^ (k * L))⁻¹ := by
          simp [nsmul_eq_mul]
    _ = (r : ℝ) ^ ((k - 1) * L) *
          ((r : ℝ) ^ (k * L))⁻¹ := by rw [hCardR]
    _ = ((r : ℝ) ^ L)⁻¹ := by
      rw [← hExponent, pow_add]
      field_simp [hA, hB]


/-- Every individual output-start residue has the correct frequency,
normalized by the number Q of complete source superblocks.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_phase_limit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m L : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (hL : 0 < L) (w : Fin L → Fin r) (t : ℕ) :
    Tendsto
      (fun Q : ℕ =>
        ((∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v Q : ℕ) : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
  classical
  let S := wallRetainedFillers r k m L hm hmk t w
  have hk : 0 < k := lt_of_lt_of_le hm hmk
  have hK : 0 < k * L := Nat.mul_pos hk hL
  have hFinite :
      Tendsto
        (fun Q : ℕ =>
          ∑ v ∈ S,
            (wallSuperblockCount r hr x
              (s + k * (t / m)) (k * L) v Q : ℝ) / (Q : ℝ))
        atTop (𝓝 (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹)) :=
    tendsto_finsetSum S
      (fun v _ => wallSuperblock_frequency
        r hr x hx (s + k * (t / m)) (k * L) hK v)
  have hMass :
      (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹) =
        ((r : ℝ) ^ L)⁻¹ :=
    wallRetained_fillerMass r k L hr hk S
      (wallRetainedFillers_card r k m L hm hmk t w)
  rw [hMass] at hFinite
  have hCount (Q : ℕ) :
      (((∑ v ∈ S, wallSuperblockCount r hr x
          (s + k * (t / m)) (k * L) v Q : ℕ) : ℝ) / (Q : ℝ)) =
        ∑ v ∈ S,
          (wallSuperblockCount r hr x
            (s + k * (t / m)) (k * L) v Q : ℝ) / (Q : ℝ) := by
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact hFinite.congr' (.of_forall (fun Q => (hCount Q).symm))

/-- A finite phase decomposition with at most one remainder item
per residue passes a common phase frequency to all starts.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_phase_frequency
    (k : ℕ) (hk : 0 < k)
    (p q : ℕ → Fin k → ℕ) (f : ℕ → ℕ) (L : ℝ)
    (hphase : ∀ s : Fin k,
      Tendsto (fun M : ℕ => (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 L))
    (hq : ∀ N : ℕ, ∀ s : Fin k, q N s ≤ 1)
    (heq : ∀ N : ℕ,
      f N = (∑ s : Fin k, p (N / k) s) +
        ∑ s : Fin k, q N s) :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
      atTop (𝓝 L) := by
  have hkR : (k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hk)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hk
  have hfactor :
      Tendsto
        (fun N : ℕ =>
          (k : ℝ)⁻¹ *
            (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    simpa only [sub_zero, mul_one] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hmod).const_mul ((k : ℝ)⁻¹))
  have hfrac (N : ℕ) (hN : 0 < N) :
      ((N / k : ℕ) : ℝ) / (N : ℝ) =
        (k : ℝ)⁻¹ *
          (1 - ((N % k : ℕ) : ℝ) / (N : ℝ)) := by
    have hnat : N % k + k * (N / k) = N := Nat.mod_add_div N k
    have hreal :
        ((N % k : ℕ) : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) =
          (N : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hnat]
    have hN0 : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    field_simp [hkR, hN0]
    nlinarith [hreal]
  have hratio :
      Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 (k : ℝ)⁻¹) := by
    apply hfactor.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (hfrac N hN).symm
  have hsum :
      Tendsto
        (fun M : ℕ => ∑ s : Fin k, (p M s : ℝ) / (M : ℝ))
        atTop (𝓝 ((k : ℝ) * L)) := by
    have ht := tendsto_finsetSum
      (Finset.univ : Finset (Fin k)) (fun s _ => hphase s)
    have hc : (∑ _s : Fin k, L) = (k : ℝ) * L := by simp
    simpa only [hc] using ht
  have hdivTop : Tendsto (fun N : ℕ => N / k) atTop atTop :=
    Nat.tendsto_div_const_atTop (Nat.ne_of_gt hk)
  have hsumN := hsum.comp hdivTop
  have hsumScaled :
      Tendsto
        (fun N : ℕ =>
          (∑ s : Fin k,
            (p (N / k) s : ℝ) / ((N / k : ℕ) : ℝ)) *
            (((N / k : ℕ) : ℝ) / (N : ℝ)))
        atTop (𝓝 L) := by
    have ht := hsumN.mul hratio
    have hl : ((k : ℝ) * L) * (k : ℝ)⁻¹ = L := by
      calc
        ((k : ℝ) * L) * (k : ℝ)⁻¹ =
            L * ((k : ℝ) * (k : ℝ)⁻¹) := by ring
        _ = L := by simp [hkR]
    simpa only [hl, Function.comp_apply] using ht
  have hphaseScaled :
      Tendsto
        (fun N : ℕ =>
          ∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ))
        atTop (𝓝 L) := by
    apply hsumScaled.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    have hm : 0 < N / k := Nat.div_pos hN hk
    have hm0 : ((N / k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv]
    calc
      ((p (N / k) s : ℝ) * ((N / k : ℕ) : ℝ)⁻¹) *
          (((N / k : ℕ) : ℝ) * (N : ℝ)⁻¹) =
          ((p (N / k) s : ℝ) *
            (((N / k : ℕ) : ℝ)⁻¹ * ((N / k : ℕ) : ℝ))) *
              (N : ℝ)⁻¹ := by ring
      _ = (p (N / k) s : ℝ) * (N : ℝ)⁻¹ := by simp [hm0]
  have hbound (N : ℕ) :
      (∑ s : Fin k, q N s) ≤ k := by
    calc
      (∑ s : Fin k, q N s) ≤
          ∑ _s : Fin k, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro s _
            exact hq N s
      _ = k := by simp
  have hrem :
      Tendsto
        (fun N : ℕ =>
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ))
        atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall (fun N => Nat.cast_nonneg
        (∑ s : Fin k, q N s)))
      (.of_forall (fun N => Nat.cast_le.mpr (hbound N)))
      tendsto_natCast_atTop_atTop
  have hdecomp (N : ℕ) :
      (f N : ℝ) / (N : ℝ) =
        (∑ s : Fin k, (p (N / k) s : ℝ) / (N : ℝ)) +
          (((∑ s : Fin k, q N s) : ℕ) : ℝ) / (N : ℝ) := by
    simp only [heq N, Nat.cast_add, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul, add_mul]
  have ht := hphaseScaled.add hrem
  rw [add_zero] at ht
  exact ht.congr' (.of_forall (fun N => (hdecomp N).symm))




/-- The retained all-start predicate counts exactly the sliding
occurrences of its output stream.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_startCount_eq_blockCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k m L : ℕ) (w : Fin L → Fin r) (N : ℕ) :
    wallRetainedStartCount r hr x s k m L w N =
      Agafonov.blockCount (wallRetainedDigit r hr x s k m)
        (List.ofFn w) N := by
  classical
  unfold wallRetainedStartCount
  rw [← Nat.count_eq_card_filter_range
    (fun j : ℕ => ∀ i : Fin L,
      wallRetainedDigit r hr x s k m (j + i.val) = w i) N]
  rw [Nat.count]
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro j _
  simp only [Agafonov.prefixList, List.length_ofFn,
    beq_iff_eq, decide_eq_true_eq, List.ofFn_inj, funext_iff]
  exact Iff.rfl

/-- Every length-L word has the correct all-start frequency in
the retained digit stream. The proof uses all mL residue phases,
not just packet-aligned observations.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_wordFrequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (L : ℕ) :
    Agafonov.WordFrequencyUniform
      (wallRetainedDigit r hr x s k m) L := by
  classical
  by_cases hLzero : L = 0
  · subst L
    exact Agafonov.wordFrequencyUniform_zero _
  have hL : 0 < L := Nat.pos_of_ne_zero hLzero
  let P : ℕ := m * L
  have hP : 0 < P := Nat.mul_pos hm hL
  intro w
  let p : ℕ → Fin P → ℕ := fun Q t =>
    ∑ v ∈ wallRetainedFillers r k m L hm hmk t.val w,
      wallSuperblockCount r hr x (s + k * (t.val / m))
        (k * L) v Q
  let q : ℕ → Fin P → ℕ := fun N t =>
    if t.val < N % P then
      (if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m
          (P * (N / P) + t.val + i.val) = w i
      then 1 else 0)
    else 0
  let f : ℕ → ℕ := wallRetainedStartCount r hr x s k m L w
  have hphase (t : Fin P) :
      Tendsto (fun Q : ℕ => (p Q t : ℝ) / (Q : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
    change Tendsto
      (fun Q : ℕ =>
        ((∑ v ∈ wallRetainedFillers r k m L hm hmk t.val w,
          wallSuperblockCount r hr x (s + k * (t.val / m))
            (k * L) v Q : ℕ) : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹))
    exact wallRetained_phase_limit
      r hr x hx s k m L hm hmk hL w t.val
  have hq (N : ℕ) (t : Fin P) : q N t ≤ 1 := by
    dsimp [q]
    split_ifs <;> omega
  have hFull (N : ℕ) :
      (∑ t : Fin P, p (N / P) t) =
        ∑ t ∈ Finset.range P,
          ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
            wallSuperblockCount r hr x (s + k * (t / m))
              (k * L) v (N / P) := by
    change
      (∑ t : Fin P, ∑ v ∈ wallRetainedFillers
        r k m L hm hmk t.val w,
        wallSuperblockCount r hr x (s + k * (t.val / m))
          (k * L) v (N / P)) =
      ∑ t ∈ Finset.range P,
        ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v (N / P)
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ =>
        ∑ v ∈ wallRetainedFillers r k m L hm hmk t w,
          wallSuperblockCount r hr x (s + k * (t / m))
            (k * L) v (N / P)) P
  have hTail (N : ℕ) :
      (∑ t : Fin P, q N t) =
        ∑ t ∈ Finset.range (N % P),
          if ∀ i : Fin L,
            wallRetainedDigit r hr x s k m
              (P * (N / P) + t + i.val) = w i
          then 1 else 0 := by
    calc
      (∑ t : Fin P, q N t) =
          ∑ t ∈ Finset.range P,
            if t < N % P then
              (if ∀ i : Fin L,
                wallRetainedDigit r hr x s k m
                  (P * (N / P) + t + i.val) = w i
              then 1 else 0)
            else 0 := by
              change
                (∑ t : Fin P,
                  if t.val < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t.val + i.val) = w i
                    then 1 else 0)
                  else 0) =
                ∑ t ∈ Finset.range P,
                  if t < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t + i.val) = w i
                    then 1 else 0)
                  else 0
              exact Fin.sum_univ_eq_sum_range
                (fun t : ℕ =>
                  if t < N % P then
                    (if ∀ i : Fin L,
                      wallRetainedDigit r hr x s k m
                        (P * (N / P) + t + i.val) = w i
                    then 1 else 0)
                  else 0) P
      _ = ∑ t ∈ (Finset.range P).filter (fun t => t < N % P),
            if ∀ i : Fin L,
              wallRetainedDigit r hr x s k m
                (P * (N / P) + t + i.val) = w i
            then 1 else 0 := by
              rw [Finset.sum_filter]
      _ = ∑ t ∈ Finset.range (N % P),
            if ∀ i : Fin L,
              wallRetainedDigit r hr x s k m
                (P * (N / P) + t + i.val) = w i
            then 1 else 0 := by
              congr 1
              ext t
              simp only [Finset.mem_filter, Finset.mem_range]
              have hmod := Nat.mod_lt N hP
              omega
  have heq (N : ℕ) :
      f N =
        (∑ t : Fin P, p (N / P) t) +
          ∑ t : Fin P, q N t := by
    change wallRetainedStartCount r hr x s k m L w N = _
    rw [wallRetainedBlocks_projectedCounts
      r hr x s k m L N hm hmk hL w, ← hFull N, ← hTail N]
  have hlimit :
      Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) :=
    wallRetained_phase_frequency P hP p q f
      (((r : ℝ) ^ L)⁻¹) hphase hq heq
  have hCount (N : ℕ) :
      f N = Agafonov.blockCount (wallRetainedDigit r hr x s k m)
        (List.ofFn w) N :=
    wallRetained_startCount_eq_blockCount r hr x s k m L w N
  have hFun :
      (fun N : ℕ =>
        (Agafonov.blockCount (wallRetainedDigit r hr x s k m)
          (List.ofFn w) N : ℝ) / (N : ℝ)) =
      (fun N : ℕ => (f N : ℝ) / (N : ℝ)) := by
    funext N
    rw [hCount N]
  rw [hFun]
  exact hlimit



/-- The incomplete final phase of the exact count is bounded by
fewer than mL output starts.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_remainder_lt
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k m L N : ℕ) (hm : 0 < m) (_hmk : m ≤ k) (hL : 0 < L)
    (w : Fin L → Fin r) :
    (∑ t ∈ Finset.range (N % (m * L)),
      if ∀ i : Fin L,
        wallRetainedDigit r hr x s k m
          (m * L * (N / (m * L)) + t + i.val) = w i
      then 1 else 0) < m * L := by
  have hP : 0 < m * L := Nat.mul_pos hm hL
  calc
    _ ≤ ∑ _t ∈ Finset.range (N % (m * L)), (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> omega
    _ = N % (m * L) := by simp
    _ < m * L := Nat.mod_lt N hP

/-- A grouped digit is the unique radix-power symbol encoding
its complete radix-r source block.
Wall (1949), Section 3, Theorem 7 and its retained-block extension. -/
private theorem wallRetained_singletonIndex
    (B : ℕ) (d : Fin B) :
    wallWordIndex B 1 (fun _ : Fin 1 => d) = d.val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp

/-- One length-K source block at arbitrary offset A is the same
event as a one-digit cylinder in radix r^K.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallRetained_superblock_iff_groupedDigit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r)
    (t : ℕ) :
    (∀ i : Fin K,
      wallDigit r hr x (A + K * t + i.val) = v i) ↔
      wallDigit (r ^ K) (wall_two_le_pow r K hr (by omega))
        (x * (r : ℝ) ^ A) t =
      (⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩ : Fin (r ^ K)) := by
  let hB : 2 ≤ r ^ K := wall_two_le_pow r K hr (by omega)
  let d : Fin (r ^ K) :=
    ⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩
  have hCylinder (z : ℝ) :
      WallCylinder r K v z ↔
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d) z := by
    simp only [WallCylinder, wallRetained_singletonIndex,
      pow_one, Nat.cast_pow]
    exact Iff.rfl
  have hPower :
      (x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t =
        x * (r : ℝ) ^ (A + K * t) := by
    simp only [Nat.cast_pow, pow_mul, pow_add]
    ring
  constructor
  · intro hv
    have hSource :
        WallCylinder r K v (x * (r : ℝ) ^ (A + K * t)) :=
      (wallWord_iff_cylinder r hr x (A + K * t) K v).mp hv
    have hLarge :
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d)
          ((x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t) := by
      rw [hPower]
      exact (hCylinder _).mp hSource
    have hword :=
      (wallWord_iff_cylinder (r ^ K) hB
        (x * (r : ℝ) ^ A) t 1 (fun _ : Fin 1 => d)).mpr hLarge
    change wallDigit (r ^ K) hB (x * (r : ℝ) ^ A) t = d
    simpa only [Fin.val_zero, Nat.add_zero] using hword (0 : Fin 1)
  · intro hv
    have hword :
        ∀ j : Fin 1,
          wallDigit (r ^ K) hB
            (x * (r : ℝ) ^ A) (t + j.val) = d := by
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simpa only [Fin.val_zero, Nat.add_zero] using hv
    have hLarge :
        WallCylinder (r ^ K) 1 (fun _ : Fin 1 => d)
          ((x * (r : ℝ) ^ A) * ((r ^ K : ℕ) : ℝ) ^ t) :=
      (wallWord_iff_cylinder (r ^ K) hB
        (x * (r : ℝ) ^ A) t 1 (fun _ : Fin 1 => d)).mp hword
    have hSource :
        WallCylinder r K v (x * (r : ℝ) ^ (A + K * t)) := by
      rw [← hPower]
      exact (hCylinder _).mpr hLarge
    exact (wallWord_iff_cylinder r hr x (A + K * t) K v).mpr hSource

/-- A one-letter sliding count is the cardinality of its exact
position predicate. Wall (1949), Section 3, Theorem 7. -/
private theorem wallRetained_singletonBlockCount
    (B : ℕ) (z : ℕ → Fin B) (d : Fin B) (Q : ℕ) :
    Agafonov.blockCount z [d] Q =
      ((Finset.range Q).filter (fun t => z t = d)).card := by
  classical
  rw [← Nat.count_eq_card_filter_range (fun t => z t = d) Q]
  rw [Nat.count]
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro t _
  simp [Agafonov.prefixList, List.ofFn_succ]


/-- Recover a positional word from its reversed finite-radix encoding.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_wordIndex_reverse
    (B n : ℕ) (v : Fin n → Fin B) :
    wallWordIndex B n v =
      (finFunctionFinEquiv
        (fun i : Fin n => v (Fin.rev i))).val := by
  rw [finFunctionFinEquiv_apply]
  unfold wallWordIndex
  apply Fintype.sum_equiv (Fin.revPerm (n := n))
    (fun i : Fin n => (v i).val * B ^ (n - (i.val + 1)))
    (fun i : Fin n => (v (Fin.rev i)).val * B ^ i.val)
  intro i
  have hi : n - (i.val + 1) = (Fin.rev i).val := by
    dsimp [Fin.rev]
  simp only [Fin.revPerm_apply, Fin.rev_rev, hi]


/-- Counting a radix-power symbol is exactly counting the
corresponding nonoverlapping length-L blocks at any source shift.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
private theorem wallRetained_stepBlock_eq_groupedCount
    (r : ℕ) (hr : 2 ≤ r) (y : ℝ)
    (A L : ℕ) (hL : 0 < L) (v : Fin L → Fin r) (Q : ℕ) :
    Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v) L A Q =
      Agafonov.blockCount
        (wallDigit (r ^ L) (wall_two_le_pow r L hr (by omega))
          (y * (r : ℝ) ^ A))
        [⟨wallWordIndex r L v, wallWordIndex_lt_pow r L v⟩] Q := by
  classical
  rw [wallRetained_singletonBlockCount]
  simp only [Finset.card_filter]
  unfold Agafonov.stepBlockCount
  apply Finset.sum_congr rfl
  intro t _
  unfold Agafonov.blockIndicator
  simp only [Agafonov.prefixList, List.length_ofFn,
    beq_iff_eq, List.ofFn_inj, funext_iff]
  have hmatch :=
    wallRetained_superblock_iff_groupedDigit
      r hr y A L hL v t
  have hindex (i : Fin L) :
      A + t * L + i.val = A + L * t + i.val := by ring
  have hpred :
      (∀ i : Fin L,
        wallDigit r hr y (A + t * L + i.val) = v i) ↔
      (∀ i : Fin L,
        wallDigit r hr y (A + L * t + i.val) = v i) := by
    apply forall_congr'
    intro i
    rw [hindex i]
  exact if_congr (hpred.trans hmatch) rfl rfl

/-- Keeping m digits from each length-k packet preserves Class III:
normality of the canonical retained digit stream supplies blocking
frequencies at every shift and power radix.
Wall (1949), Section 3, retained-block extension of Theorem 7. -/
theorem wallRetainedBlocks_classIII
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k m : ℕ) (hm : 0 < m) (hmk : m ≤ k) :
    WallClassIII r hr (wallRetainedBlockReal r hr x s k m) := by
  classical
  let y : ℝ := wallRetainedBlockReal r hr x s k m
  have hCanonical :
      wallDigit r hr y = wallRetainedDigit r hr x s k m := by
    funext n
    have h := wallRetainedBlockReal_digit r hr x hx s k m hm hmk n
    rw [Nat.add_assoc] at h
    exact h
  have hNormal : Agafonov.IsNormal (wallDigit r hr y) := by
    apply (Agafonov.isNormal_iff_all_word_frequencies
      (by omega : 0 < r) (wallDigit r hr y)).2
    intro L
    have hFreq :=
      wallRetainedBlocks_wordFrequency r hr x hx s k m hm hmk L
    rw [hCanonical]
    exact hFreq
  apply (wallClassIII_iff_shifted_classI r hr y).2
  intro A L hL
  let hB : 2 ≤ r ^ L := wall_two_le_pow r L hr hL
  change WallClassI (r ^ L) hB (y * (r : ℝ) ^ A)
  intro d
  let v : Fin L → Fin r :=
    fun i => (finFunctionFinEquiv.symm d) (Fin.rev i)
  have hIndex : wallWordIndex r L v = d.val := by
    rw [wallRetained_wordIndex_reverse]
    change
      (finFunctionFinEquiv
        (fun i : Fin L =>
          (finFunctionFinEquiv.symm d) (Fin.rev (Fin.rev i)))).val =
        d.val
    simp only [Fin.rev_rev, Equiv.apply_symm_apply]
  have hEncoded :
      (⟨wallWordIndex r L v, wallWordIndex_lt_pow r L v⟩ :
        Fin (r ^ L)) = d :=
    Fin.ext hIndex
  have hLpos : 0 < L := by omega
  have hStep :=
    Agafonov.IsNormal.stepBlockFrequency_tendsto
      (by omega : 0 < r) hNormal (List.ofFn v)
      (by simpa only [List.length_ofFn] using hLpos) A
  have hCount (Q : ℕ) :
      Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
        [d] Q =
      Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v)
        L A Q := by
    have h := wallRetained_stepBlock_eq_groupedCount
      r hr y A L hLpos v Q
    rw [hEncoded] at h
    exact h.symm
  have hFun :
      (fun Q : ℕ =>
        (Agafonov.blockCount
          (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
          [d] Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        (Agafonov.stepBlockCount (wallDigit r hr y) (List.ofFn v)
          L A Q : ℝ) / (Q : ℝ)) := by
    funext Q
    rw [hCount Q]
  change Tendsto
    (fun Q : ℕ =>
      (Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ A))
        [d] Q : ℝ) / (Q : ℝ))
    atTop (𝓝 (((r ^ L : ℕ) : ℝ)⁻¹))
  rw [hFun]
  simpa only [Nat.cast_pow, List.length_ofFn] using hStep

end

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallRetainedBlocks_nonmax
#print axioms Agafonov.Wall1949.wallRetainedBlocks_projectedCounts
#print axioms Agafonov.Wall1949.wallRetainedBlocks_wordFrequency
#print axioms Agafonov.Wall1949.wallRetainedBlockReal_digit
#print axioms Agafonov.Wall1949.wallRetainedBlocks_classIII


