module
public import Agafonov.Wall1949.WallTheoremSeven
public import Agafonov.NivenEquivalence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Phase counts for retained subblocks

Wall (1949), Section 3, extension of Theorem 7.
-/

open Filter Topology Classical
open scoped BigOperators
namespace Agafonov.Wall1949
noncomputable section

def wallRetainedIndex (k m j : ℕ) : ℕ :=
  k * (j / m) + j % m

/-- The digit at a position of the stream of retained subblocks.
Wall (1949), Section 3, extension of Theorem 7. -/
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

def wallRetainedPlace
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
        simpa only [dite_eq_left hj, Finset.mem_singleton] using hmatch
      · dsimp [allowed]
        simp [hj]
    · intro hv i
      have hj : retain i ∈ R :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hmember := hv (retain i)
      change v (retain i) ∈ allowed (retain i) at hmember
      dsimp [allowed] at hmember
      simp only [dite_eq_left hj, Finset.mem_singleton] at hmember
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
theorem wallRetained_phase_limit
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

end

end Agafonov.Wall1949
