import Agafonov.Wall1949.WallDigitExtraction
import Agafonov.UniformFrequency
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wall 1949, Section 3, Theorem 7: extracting every k-th digit

D. D. Wall, *Normal numbers* (1949), Section 3, Theorem 7: if `x` is of
Class III in radix `r`, then for every step `k ≥ 1` and offset `s` the real
whose base-`r` digits are the digits of `x` at positions `s + k j` is again of
Class III (`wallTheoremSeven`). The proof follows the accepted paper proof:
aligned superblocks of length `K` from any shift have frequency `r^(-K)`
(`wallSuperblock_frequency`, from Class II at the power radix `r^K`); the exact
projection identity of `WallDigitExtraction` and the `r^((k-1)L)` compatible
fillers give every word of length `L` frequency `r^(-L)` in the extracted
stream (`wallEveryKthDigit_wordFrequency`); the extracted stream has
arbitrarily late digits below `r - 1` (`wallEveryKthDigit_nonmax`), so it is
the canonical expansion of its series (`wallEveryKthDigitReal_digit`).
-/

open Filter Topology Classical
open scoped BigOperators

namespace Agafonov.Wall1949

noncomputable section

/-- A one-letter word has its digit as positional value.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_singletonIndex
    (B : ℕ) (d : Fin B) :
    wallWordIndex B 1 (fun _ : Fin 1 => d) = d.val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp

/-- One length-K source block at arbitrary offset A is the same
event as a one-digit cylinder in radix r^K.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_superblock_iff_groupedDigit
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
    simp only [WallCylinder, wallSeven_singletonIndex,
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
private theorem wallSeven_singletonBlockCount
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

/-- The exact superblock count is a one-symbol count in the
larger radix, including arbitrary initial offsets.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_superblock_eq_singletonCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r)
    (Q : ℕ) :
    wallSuperblockCount r hr x A K v Q =
      Agafonov.blockCount
        (wallDigit (r ^ K) (wall_two_le_pow r K hr (by omega))
          (x * (r : ℝ) ^ A))
        [⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩] Q := by
  classical
  rw [wallSeven_singletonBlockCount]
  unfold wallSuperblockCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right
    (fun _ => wallSeven_superblock_iff_groupedDigit
      r hr x A K hK v t)

/-- Every complete source superblock has the uniform radix-power
frequency, even after an arbitrary initial source shift.
Wall (1949), Section 3, Theorem 7. -/
theorem wallSuperblock_frequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r) :
    Tendsto
      (fun Q : ℕ =>
        (wallSuperblockCount r hr x A K v Q : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ K)⁻¹)) := by
  let hB : 2 ≤ r ^ K := wall_two_le_pow r K hr (by omega)
  let d : Fin (r ^ K) :=
    ⟨wallWordIndex r K v, wallWordIndex_lt_pow r K v⟩
  have hClassII : WallClassII (r ^ K) hB
      (x * (r : ℝ) ^ A) :=
    (wallClassIII_iff_shifted_classII r hr x).mp hx A K (by omega)
  have hNormal : Agafonov.IsNormal
      (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A)) :=
    (wallClassII_iff_isNormal (r ^ K) hB
      (x * (r : ℝ) ^ A)).mp hClassII
  have hBpos : 0 < r ^ K := by omega
  have hFreq :=
    ((Agafonov.isNormal_iff_all_word_frequencies hBpos
      (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))).mp hNormal)
        1 (fun _ : Fin 1 => d)
  have hList : List.ofFn (fun _ : Fin 1 => d) = [d] := by
    simp [List.ofFn_succ]
  have hCount (Q : ℕ) :
      wallSuperblockCount r hr x A K v Q =
        Agafonov.blockCount
          (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))
          [d] Q :=
    wallSeven_superblock_eq_singletonCount r hr x A K hK v Q
  have hFun :
      (fun Q : ℕ =>
        (wallSuperblockCount r hr x A K v Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        (Agafonov.blockCount
          (wallDigit (r ^ K) hB (x * (r : ℝ) ^ A))
          (List.ofFn (fun _ : Fin 1 => d)) Q : ℝ) / (Q : ℝ)) := by
    funext Q
    rw [hCount Q, hList]
  rw [hFun]
  simpa only [Nat.cast_pow, pow_one] using hFreq



/-- If k phase counts have the same limiting frequency and the
unaccounted-for phase remainder consists of at most one item per phase,
the original ungrouped count has that limiting frequency.
Wall (1949), Section 3, Theorem 7, quotient/remainder step. -/
private theorem wallSeven_phase_frequency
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



/-- The retained coordinates are the first positions in each
successive length-k source packet. Wall (1949), Section 3,
Theorem 7. -/
private def wallSeven_retainPlace
    (k L : ℕ) (hk : 0 < k) (i : Fin L) : Fin (k * L) :=
  ⟨k * i.val, Nat.mul_lt_mul_of_pos_left i.isLt hk⟩

/-- Retained positions from distinct output digits are distinct.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_retainPlace_injective
    (k L : ℕ) (hk : 0 < k) :
    Function.Injective (wallSeven_retainPlace k L hk) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  change k * i.val = k * j.val at hval
  exact Nat.eq_of_mul_eq_mul_left hk hval

/-- The number of compatible filler words is exactly r raised
to the number of discarded coordinates. The proof counts the
Cartesian product of admissible digits at each source place.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_fillerWords_card
    (r k L : ℕ) (hk : 0 < k) (w : Fin L → Fin r) :
    (wallFillerWords r k L hk w).card = r ^ ((k - 1) * L) := by
  classical
  let retain : Fin L → Fin (k * L) :=
    wallSeven_retainPlace k L hk
  have hInjective : Function.Injective retain :=
    wallSeven_retainPlace_injective k L hk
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
    have hkOne : k - 1 + 1 = k := Nat.sub_add_cancel hk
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
      wallFillerWords r k L hk w =
        Fintype.piFinset allowed := by
    ext v
    simp only [wallFillerWords, Finset.mem_filter, Finset.mem_univ,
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
    (wallFillerWords r k L hk w).card =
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


/-- A projected aligned count is exactly the sum of the counts
of all compatible full source superblocks, at any source offset.
Wall (1949), Section 3, Theorem 7, finite projection identity. -/
private theorem wallSeven_projectedCount_eq_superblock_sum
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (A k L : ℕ) (hk : 0 < k)
    (w : Fin L → Fin r) (Q : ℕ) :
    wallProjectedCount r hr x A k L w Q =
      ∑ v ∈ wallFillerWords r k L hk w,
        wallSuperblockCount r hr x A (k * L) v Q := by
  classical
  unfold wallProjectedCount wallSuperblockCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _ht
  let full : Fin (k * L) → Fin r :=
    fun j => wallDigit r hr x (A + (k * L) * t + j.val)
  have hpoint (i : Fin L) :
      wallDigit r hr x (A + k * (L * t + i.val)) =
        full (wallSeven_retainPlace k L hk i) := by
    have hidx : A + k * (L * t + i.val) =
        A + (k * L) * t + k * i.val := by ring
    exact congrArg (wallDigit r hr x) hidx
  have hpred :
      (∀ i : Fin L,
        wallDigit r hr x (A + k * (L * t + i.val)) = w i) ↔
      full ∈ wallFillerWords r k L hk w := by
    simp only [wallFillerWords, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h i
      exact (hpoint i).symm.trans (h i)
    · intro h i
      exact (hpoint i).trans (h i)
  have hmatch (v : Fin (k * L) → Fin r) :
      (∀ j : Fin (k * L),
        wallDigit r hr x (A + (k * L) * t + j.val) = v j) ↔
        v = full := by
    constructor
    · intro h
      funext j
      exact (h j).symm
    · intro h j
      rw [h]
  calc
    (if ∀ i : Fin L,
        wallDigit r hr x (A + k * (L * t + i.val)) = w i
      then (1 : ℕ) else 0) =
        (if full ∈ wallFillerWords r k L hk w then (1 : ℕ) else 0) :=
      if_congr hpred rfl rfl
    _ = ∑ v ∈ wallFillerWords r k L hk w,
          if v = full then (1 : ℕ) else 0 := by
      rw [Finset.sum_ite_eq']
    _ = ∑ v ∈ wallFillerWords r k L hk w,
          if ∀ j : Fin (k * L),
            wallDigit r hr x (A + (k * L) * t + j.val) = v j
          then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      exact if_congr (hmatch v).symm rfl rfl




/-- The uniform mass of a fiber of compatible source superblocks
is the uniform mass of one extracted L-word, provided the
independent filler-coordinate count is available.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_fillerMass
    (r k L : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (w : Fin L → Fin r)
    (hcard : (wallFillerWords r k L hk w).card =
      r ^ ((k - 1) * L)) :
    (∑ _v ∈ wallFillerWords r k L hk w,
        ((r : ℝ) ^ (k * L))⁻¹) =
      ((r : ℝ) ^ L)⁻¹ := by
  classical
  let S := wallFillerWords r k L hk w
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

/-- One projected output-start phase has the required frequency
once the number of compatible fillers is fixed.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_projectedPhase_frequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (w : Fin L → Fin r)
    (hcard : (wallFillerWords r k L hk w).card =
      r ^ ((k - 1) * L))
    (t : Fin L) :
    Tendsto
      (fun Q : ℕ =>
        ((∑ v ∈ wallFillerWords r k L hk w,
          wallSuperblockCount r hr x (s + k * t.val)
            (k * L) v Q : ℕ) : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
  classical
  let S := wallFillerWords r k L hk w
  have hK : 0 < k * L := Nat.mul_pos hk hL
  have hFinite :
      Tendsto
        (fun Q : ℕ =>
          ∑ v ∈ S,
            (wallSuperblockCount r hr x
              (s + k * t.val) (k * L) v Q : ℝ) / (Q : ℝ))
        atTop
        (𝓝 (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹)) :=
    tendsto_finsetSum S
      (fun v _ => wallSuperblock_frequency
        r hr x hx (s + k * t.val) (k * L) hK v)
  have hMass :
      (∑ _v ∈ S, ((r : ℝ) ^ (k * L))⁻¹) =
        ((r : ℝ) ^ L)⁻¹ :=
    wallSeven_fillerMass r k L hr hk w hcard
  rw [hMass] at hFinite
  have hCount (Q : ℕ) :
      (((∑ v ∈ S, wallSuperblockCount r hr x
          (s + k * t.val) (k * L) v Q : ℕ) : ℝ) / (Q : ℝ)) =
        ∑ v ∈ S,
          (wallSuperblockCount r hr x
            (s + k * t.val) (k * L) v Q : ℝ) / (Q : ℝ) := by
    simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact hFinite.congr' (.of_forall (fun Q => (hCount Q).symm))



/-- The exact projected all-start count coincides with the
ordinary sliding-word count of the selected digit stream.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_startCount_eq_blockCount
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (s k L : ℕ) (w : Fin L → Fin r) (N : ℕ) :
    wallEveryKthStartCount r hr x s k L w N =
      Agafonov.blockCount
        (fun j => wallDigit r hr x (s + k * j))
        (List.ofFn w) N := by
  classical
  unfold wallEveryKthStartCount
  rw [← Nat.count_eq_card_filter_range
    (fun j : ℕ => ∀ i : Fin L,
      wallDigit r hr x (s + k * (j + i.val)) = w i) N]
  rw [Nat.count]
  unfold Agafonov.blockCount
  apply List.countP_congr
  intro j _
  simp only [Agafonov.prefixList, List.length_ofFn,
    beq_iff_eq, decide_eq_true_eq, List.ofFn_inj,
    funext_iff]
  exact Iff.rfl

/-- The full all-start frequency calculation follows from the exact
finite projection identity, the uniform superblock frequency and
the compatible-filler cardinality.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_wordFrequency_of_fillerCard
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k : ℕ) (hk : 0 < k) (L : ℕ) (hL : 0 < L)
    (hFill : ∀ w : Fin L → Fin r,
      (wallFillerWords r k L hk w).card =
        r ^ ((k - 1) * L)) :
    Agafonov.WordFrequencyUniform
      (fun j => wallDigit r hr x (s + k * j)) L := by
  classical
  intro w
  let S := wallFillerWords r k L hk w
  let p : ℕ → Fin L → ℕ :=
    fun Q t => ∑ v ∈ S,
      wallSuperblockCount r hr x (s + k * t.val)
        (k * L) v Q
  let q : ℕ → Fin L → ℕ :=
    fun N t =>
      if t.val < N % L then
        (if ∀ i : Fin L,
          wallDigit r hr x
            (s + k * (L * (N / L) + t.val + i.val)) = w i
        then 1 else 0)
      else 0
  let f : ℕ → ℕ := wallEveryKthStartCount r hr x s k L w
  have hphase (t : Fin L) :
      Tendsto (fun Q : ℕ => (p Q t : ℝ) / (Q : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
    change Tendsto
      (fun Q : ℕ =>
        ((∑ v ∈ wallFillerWords r k L hk w,
          wallSuperblockCount r hr x
            (s + k * t.val) (k * L) v Q : ℕ) : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹))
    exact wallSeven_projectedPhase_frequency
      r hr x hx s k L hk hL w (hFill w) t
  have hq (N : ℕ) (t : Fin L) : q N t ≤ 1 := by
    dsimp [q]
    split_ifs <;> omega
  have hFull (N : ℕ) :
      (∑ t : Fin L, p (N / L) t) =
        ∑ t ∈ Finset.range L,
          ∑ v ∈ S,
            wallSuperblockCount r hr x (s + k * t)
              (k * L) v (N / L) := by
    change
      (∑ t : Fin L, ∑ v ∈ S,
        wallSuperblockCount r hr x (s + k * t.val)
          (k * L) v (N / L)) =
      ∑ t ∈ Finset.range L, ∑ v ∈ S,
        wallSuperblockCount r hr x (s + k * t)
          (k * L) v (N / L)
    exact Fin.sum_univ_eq_sum_range
      (fun t : ℕ => ∑ v ∈ S,
        wallSuperblockCount r hr x (s + k * t)
          (k * L) v (N / L)) L
  have hTail (N : ℕ) :
      (∑ t : Fin L, q N t) =
        ∑ t ∈ Finset.range (N % L),
          if ∀ i : Fin L,
            wallDigit r hr x
              (s + k * (L * (N / L) + t + i.val)) = w i
          then 1 else 0 := by
    calc
      (∑ t : Fin L, q N t) =
          ∑ t ∈ Finset.range L,
            if t < N % L then
              (if ∀ i : Fin L,
                wallDigit r hr x
                  (s + k * (L * (N / L) + t + i.val)) = w i
              then 1 else 0)
            else 0 := by
              change
                (∑ t : Fin L,
                  if t.val < N % L then
                    (if ∀ i : Fin L,
                      wallDigit r hr x
                        (s + k * (L * (N / L) + t.val + i.val)) = w i
                    then 1 else 0)
                  else 0) =
                ∑ t ∈ Finset.range L,
                  if t < N % L then
                    (if ∀ i : Fin L,
                      wallDigit r hr x
                        (s + k * (L * (N / L) + t + i.val)) = w i
                    then 1 else 0)
                  else 0
              exact Fin.sum_univ_eq_sum_range
                (fun t : ℕ =>
                  if t < N % L then
                    (if ∀ i : Fin L,
                      wallDigit r hr x
                        (s + k * (L * (N / L) + t + i.val)) = w i
                    then 1 else 0)
                  else 0) L
      _ = ∑ t ∈ (Finset.range L).filter (fun t => t < N % L),
            if ∀ i : Fin L,
              wallDigit r hr x
                (s + k * (L * (N / L) + t + i.val)) = w i
            then 1 else 0 := by
              rw [Finset.sum_filter]
      _ = ∑ t ∈ Finset.range (N % L),
            if ∀ i : Fin L,
              wallDigit r hr x
                (s + k * (L * (N / L) + t + i.val)) = w i
            then 1 else 0 := by
              congr 1
              ext t
              simp only [Finset.mem_filter, Finset.mem_range]
              have hmod := Nat.mod_lt N hL
              omega
  have heq (N : ℕ) :
      f N =
        (∑ t : Fin L, p (N / L) t) +
          ∑ t : Fin L, q N t := by
    change wallEveryKthStartCount r hr x s k L w N = _
    rw [wallEveryKthDigit_projectedCounts
      r hr x s k L N hk hL w, ← hFull N, ← hTail N]
  have hlimit :
      Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ))
        atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) :=
    wallSeven_phase_frequency L hL p q f
      (((r : ℝ) ^ L)⁻¹) hphase hq heq
  have hCount (N : ℕ) :
      f N =
        Agafonov.blockCount
          (fun j => wallDigit r hr x (s + k * j))
          (List.ofFn w) N :=
    wallSeven_startCount_eq_blockCount r hr x s k L w N
  have hFun :
      (fun N : ℕ =>
        (Agafonov.blockCount
          (fun j => wallDigit r hr x (s + k * j))
          (List.ofFn w) N : ℝ) / (N : ℝ)) =
      (fun N : ℕ => (f N : ℝ) / (N : ℝ)) := by
    funext N
    rw [hCount N]
  rw [hFun]
  exact hlimit



/-- All-start frequency of an extracted word, including the empty
word, follows from the exact projected counts and filler cardinality.
Wall (1949), Section 3, Theorem 7. -/
theorem wallEveryKthDigit_wordFrequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k : ℕ) (hk : 0 < k) (L : ℕ) :
    Agafonov.WordFrequencyUniform
      (fun j => wallDigit r hr x (s + k * j)) L := by
  by_cases hL : L = 0
  · subst L
    exact Agafonov.wordFrequencyUniform_zero _
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL
    exact wallSeven_wordFrequency_of_fillerCard
      r hr x hx s k hk L hLpos
      (fun w => wallSeven_fillerWords_card r k L hk w)

/-- Phase-aligned projected occurrences have frequency r^(-L).
The complete source blocks are summed over exactly their compatible
fillers, with Q as the denominator.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_alignedFrequency
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (A k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (w : Fin L → Fin r) :
    Tendsto
      (fun Q : ℕ =>
        (wallProjectedCount r hr x A k L w Q : ℝ) / (Q : ℝ))
      atTop (𝓝 (((r : ℝ) ^ L)⁻¹)) := by
  let S := wallFillerWords r k L hk w
  have ht :=
    wallSeven_projectedPhase_frequency
      r hr x hx A k L hk hL w
      (wallSeven_fillerWords_card r k L hk w)
      (⟨0, hL⟩ : Fin L)
  have hCount (Q : ℕ) :
      wallProjectedCount r hr x A k L w Q =
        ∑ v ∈ S,
          wallSuperblockCount r hr x A (k * L) v Q :=
    wallSeven_projectedCount_eq_superblock_sum
      r hr x A k L hk w Q
  have hFun :
      (fun Q : ℕ =>
        (wallProjectedCount r hr x A k L w Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        ((∑ v ∈ S,
          wallSuperblockCount r hr x A (k * L) v Q : ℕ) : ℝ) / (Q : ℝ)) := by
    funext Q
    rw [hCount Q]
  rw [hFun]
  simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using ht


/-- Every positive-frequency superblock occurs arbitrarily far
into the source digit stream. Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_superblock_exists_late
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (A K : ℕ) (hK : 0 < K) (v : Fin K → Fin r) :
    ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧
      ∀ i : Fin K,
        wallDigit r hr x (A + K * t + i.val) = v i := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (by omega : 0 < r)
  have hlimpos : 0 < ((r : ℝ) ^ K)⁻¹ :=
    inv_pos.mpr (pow_pos hrpos _)
  have hfreq := wallSuperblock_frequency r hr x hx A K hK v
  intro N
  by_contra hnone
  have hBound (Q : ℕ) :
      wallSuperblockCount r hr x A K v Q ≤ N := by
    classical
    unfold wallSuperblockCount
    have hs :
        (Finset.range Q).filter (fun t =>
          ∀ i : Fin K,
            wallDigit r hr x (A + K * t + i.val) = v i) ⊆
          Finset.range N := by
      intro t ht
      have hword := (Finset.mem_filter.mp ht).2
      have htlt : t < N := by
        by_contra hnot
        exact hnone ⟨t, Nat.le_of_not_gt hnot, hword⟩
      exact Finset.mem_range.mpr htlt
    simpa using Finset.card_le_card hs
  have hzero :
      Tendsto
        (fun Q : ℕ =>
          (wallSuperblockCount r hr x A K v Q : ℝ) / (Q : ℝ))
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_bdd_div_atTop_nhds_zero
      (.of_forall (fun Q => Nat.cast_nonneg
        (wallSuperblockCount r hr x A K v Q)))
      (.of_forall (fun Q => Nat.cast_le.mpr (hBound Q)))
      tendsto_natCast_atTop_atTop
  have hEq : ((r : ℝ) ^ K)⁻¹ = 0 :=
    tendsto_nhds_unique hfreq hzero
  exact (ne_of_gt hlimpos) hEq

/-- In every arithmetic progression of positive step, a Class-III
number has arbitrarily late digits strictly below the maximal
radix digit. Wall (1949), Section 3, Theorem 7. -/
theorem wallEveryKthDigit_nonmax
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k : ℕ) (hk : 0 < k) :
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      (wallDigit r hr x (s + k * j)).val < r - 1 := by
  intro N
  let v : Fin k → Fin r := fun _ => ⟨0, by omega⟩
  obtain ⟨t, ht, hword⟩ :=
    wallSeven_superblock_exists_late r hr x hx s k hk v N
  refine ⟨t, ht, ?_⟩
  have hz := congrArg Fin.val (hword (⟨0, hk⟩ : Fin k))
  have hzero : (wallDigit r hr x (s + k * t)).val = 0 := by
    change (wallDigit r hr x (s + k * t + 0)).val = 0 at hz
    simpa only [Nat.add_zero] using hz
  omega

/-- The real formed by selecting one digit every k places has exactly
those canonical radix digits, even at terminating-expansion
boundaries. Wall (1949), Section 3, Theorem 7. -/
theorem wallEveryKthDigitReal_digit
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k : ℕ) (hk : 0 < k) (n : ℕ) :
    wallDigit r hr (wallEveryKthDigitReal r hr x s k) n =
      wallDigit r hr x (s + k * n) := by
  change wallDigit r hr
    (wallDigitsReal r hr
      (fun j => wallDigit r hr x (s + k * j))) n =
      wallDigit r hr x (s + k * n)
  exact wallDigitsReal_digit r hr
    (fun j => wallDigit r hr x (s + k * j))
    (wallEveryKthDigit_nonmax r hr x hx s k hk) n


/-- An oldest-to-newest digit word is recovered from the
finite-numeral equivalence applied in reverse coordinate order.
Wall (1949), Section 3, Theorem 7. -/
private theorem wallSeven_wordIndex_reverse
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

/-- Selecting every k-th digit after any initial offset preserves
Wall Class III. The proof checks every output shift and every power
radix using aligned projected-word frequencies, then identifies
the canonical real digits of the extracted series.
Wall (1949), Section 3, Theorem 7. -/
theorem wallTheoremSeven
    (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : WallClassIII r hr x)
    (s k : ℕ) (hk : 0 < k) :
    WallClassIII r hr (wallEveryKthDigitReal r hr x s k) := by
  classical
  let y : ℝ := wallEveryKthDigitReal r hr x s k
  apply (wallClassIII_iff_shifted_classI r hr y).2
  intro σ L hL
  have hLpos : 0 < L := by omega
  let hB : 2 ≤ r ^ L := wall_two_le_pow r L hr hL
  change WallClassI (r ^ L) hB (y * (r : ℝ) ^ σ)
  intro d
  let v : Fin L → Fin r :=
    fun i => (finFunctionFinEquiv.symm d) (Fin.rev i)
  have hIndex : wallWordIndex r L v = d.val := by
    rw [wallSeven_wordIndex_reverse]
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
  have hMatch (t : ℕ) :
      (∀ i : Fin L,
        wallDigit r hr x
          ((s + k * σ) + k * (L * t + i.val)) = v i) ↔
      wallDigit (r ^ L) hB (y * (r : ℝ) ^ σ) t = d := by
    have hCanonical :
        (∀ i : Fin L,
          wallDigit r hr y (σ + L * t + i.val) = v i) ↔
        (∀ i : Fin L,
          wallDigit r hr x
            (s + k * (σ + L * t + i.val)) = v i) := by
      simp only [y, wallEveryKthDigitReal_digit
        r hr x hx s k hk]
    have hReindex :
        (∀ i : Fin L,
          wallDigit r hr x
            (s + k * (σ + L * t + i.val)) = v i) ↔
        (∀ i : Fin L,
          wallDigit r hr x
            ((s + k * σ) + k * (L * t + i.val)) = v i) := by
      have hidx (i : Fin L) :
          s + k * (σ + L * t + i.val) =
            (s + k * σ) + k * (L * t + i.val) := by ring
      constructor
      · intro h i
        simpa only [hidx i] using h i
      · intro h i
        simpa only [hidx i] using h i
    have hGroup :
        (∀ i : Fin L,
          wallDigit r hr y (σ + L * t + i.val) = v i) ↔
        wallDigit (r ^ L) hB (y * (r : ℝ) ^ σ) t = d := by
      have hg :=
        wallSeven_superblock_iff_groupedDigit
          r hr y σ L hLpos v t
      rw [hEncoded] at hg
      exact hg
    exact (hReindex.symm.trans hCanonical.symm).trans hGroup
  have hCount (Q : ℕ) :
      Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ σ))
        [d] Q =
      wallProjectedCount r hr x (s + k * σ) k L v Q := by
    rw [wallSeven_singletonBlockCount]
    unfold wallProjectedCount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right (fun _ => (hMatch t).symm)
  have hProjected :=
    wallSeven_alignedFrequency
      r hr x hx (s + k * σ) k L hk hLpos v
  have hFun :
      (fun Q : ℕ =>
        (Agafonov.blockCount
          (wallDigit (r ^ L) hB (y * (r : ℝ) ^ σ))
          [d] Q : ℝ) / (Q : ℝ)) =
      (fun Q : ℕ =>
        (wallProjectedCount r hr x (s + k * σ) k L v Q : ℝ) /
          (Q : ℝ)) := by
    funext Q
    rw [hCount Q]
  change Tendsto
    (fun Q : ℕ =>
      (Agafonov.blockCount
        (wallDigit (r ^ L) hB (y * (r : ℝ) ^ σ))
        [d] Q : ℝ) / (Q : ℝ))
    atTop (𝓝 (((r ^ L : ℕ) : ℝ)⁻¹))
  rw [hFun]
  simpa only [Nat.cast_pow] using hProjected

end

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallSuperblock_frequency
#print axioms Agafonov.Wall1949.wallEveryKthDigit_wordFrequency
#print axioms Agafonov.Wall1949.wallEveryKthDigit_nonmax
#print axioms Agafonov.Wall1949.wallEveryKthDigitReal_digit
#print axioms Agafonov.Wall1949.wallTheoremSeven
