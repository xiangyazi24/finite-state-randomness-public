import Agafonov.Wall1949.WallRealBridges
import Agafonov.UniformFrequency
import Agafonov.NivenCounts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Agafonov.Wall1949

private theorem wallWordIndex_reverse_encoding
    (B k : ℕ) (w : Fin k → Fin B) :
    wallWordIndex B k w =
      (finFunctionFinEquiv (fun i : Fin k => w (Fin.rev i))).val := by
  rw [finFunctionFinEquiv_apply]
  unfold wallWordIndex
  apply Fintype.sum_equiv (Fin.revPerm (n := k))
    (fun i : Fin k => (w i).val * B ^ (k - (i.val + 1)))
    (fun i : Fin k => (w (Fin.rev i)).val * B ^ i.val)
  intro i
  have hi : k - (i.val + 1) = (Fin.rev i).val := by
    dsimp [Fin.rev]
  simp only [Fin.revPerm_apply, Fin.rev_rev, hi]

private theorem wallWordIndex_injective (B k : ℕ) :
    Function.Injective (wallWordIndex B k) := by
  intro u v huv
  have hrev :
      finFunctionFinEquiv (fun i : Fin k => u (Fin.rev i)) =
        finFunctionFinEquiv (fun i : Fin k => v (Fin.rev i)) := by
    apply Fin.ext
    simpa only [← wallWordIndex_reverse_encoding] using huv
  have heq := finFunctionFinEquiv.injective hrev
  funext i
  have hi := congrFun heq (Fin.rev i)
  simpa only [Fin.rev_rev] using hi

/-- Every length-k radix-B word encodes an integer below B^k.
Wall (1949), Theorem 2, positional grouping step. -/
theorem wallWordIndex_lt_pow
    (B k : ℕ) (w : Fin k → Fin B) :
    wallWordIndex B k w < B ^ k := by
  have h := (finFunctionFinEquiv
    (fun i : Fin k => w (Fin.rev i))).isLt
  simpa only [wallWordIndex_reverse_encoding] using h

private theorem wallWordIndex_singleton (D : ℕ) (d : Fin D) :
    wallWordIndex D 1 (fun _ : Fin 1 => d) = d.val := by
  unfold wallWordIndex
  rw [Fin.sum_univ_castSucc]
  simp

private theorem wallGroupedCylinder (B k : ℕ)
    (w : Fin k → Fin B) (hQ : wallWordIndex B k w < B ^ k)
    (y : ℝ) :
    WallCylinder (B ^ k) 1
      (fun _ : Fin 1 => (⟨wallWordIndex B k w, hQ⟩ : Fin (B ^ k))) y ↔
      WallCylinder B k w y := by
  simp only [WallCylinder, wallWordIndex_singleton, pow_one, Nat.cast_pow]

/-- W2-P: the large-base digit at phase s is the encoded k-block.
Wall (1949), Theorem 2, grouping of consecutive digits. -/
theorem wallGroupedDigit
    (B k : ℕ) (hB : 2 ≤ B)
    (hC : 2 ≤ B ^ k) (x : ℝ) (s : Fin k) (t : ℕ) :
    (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val) t).val =
      wallWordIndex B k
        (fun i : Fin k => wallDigit B hB x (k * t + s.val + i.val)) := by
  let w : Fin k → Fin B :=
    fun i => wallDigit B hB x (k * t + s.val + i.val)
  have hword :
      ∀ i : Fin k, wallDigit B hB x (k * t + s.val + i.val) = w i :=
    fun _ => rfl
  have hsmall :
      WallCylinder B k w (x * (B : ℝ) ^ (k * t + s.val)) :=
    (wallWord_iff_cylinder B hB x (k * t + s.val) k w).mp hword
  have hQ : wallWordIndex B k w < B ^ k :=
    wallWordIndex_lt_pow B k w
  let d : Fin (B ^ k) := ⟨wallWordIndex B k w, hQ⟩
  have hshift :
      (x * (B : ℝ) ^ s.val) * ((B ^ k : ℕ) : ℝ) ^ t =
        x * (B : ℝ) ^ (k * t + s.val) := by
    simp only [Nat.cast_pow, pow_mul, pow_add]
    ring
  have hlarge :
      WallCylinder (B ^ k) 1 (fun _ : Fin 1 => d)
        ((x * (B : ℝ) ^ s.val) * ((B ^ k : ℕ) : ℝ) ^ t) := by
    rw [hshift]
    exact (wallGroupedCylinder B k w hQ _).mpr hsmall
  have hlargeDigit :=
    (wallWord_iff_cylinder (B ^ k) hC
      (x * (B : ℝ) ^ s.val) t 1 (fun _ : Fin 1 => d)).mpr hlarge
  simpa only [Fin.val_zero, Nat.add_zero, d, w] using
    congrArg Fin.val (hlargeDigit (0 : Fin 1))

private theorem wallSingletonIndicator_value
    (D : ℕ) (f : ℕ → Fin D) (q : ℕ) (hq : q < D) (n : ℕ) :
    Agafonov.blockIndicator f [⟨q, hq⟩] n =
      if (f n).val = q then 1 else 0 := by
  simp [Agafonov.blockIndicator, Agafonov.prefixList, Fin.ext_iff]

private theorem wallGroupedBlockIndicator
    (B k : ℕ) (hB : 2 ≤ B)
    (hC : 2 ≤ B ^ k) (x : ℝ) (w : Fin k → Fin B)
    (hQ : wallWordIndex B k w < B ^ k) (s : Fin k) (t : ℕ) :
    Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w)
        (k * t + s.val) =
      Agafonov.blockIndicator
        (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
        [⟨wallWordIndex B k w, hQ⟩] t := by
  let u : Fin k → Fin B :=
    fun i => wallDigit B hB x (k * t + s.val + i.val)
  have hpoint :
      (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val) t).val =
        wallWordIndex B k u := by
    simpa only [u] using wallGroupedDigit B k hB hC x s t
  by_cases hmatch : u = w
  · have hwindow :
        Agafonov.prefixList
            (fun j => wallDigit B hB x (k * t + s.val + j)) k =
          List.ofFn w := by
      simpa only [Agafonov.prefixList, u] using congrArg List.ofFn hmatch
    have hcode :
        (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val) t).val =
          wallWordIndex B k w := by
      rw [hpoint, hmatch]
    rw [wallSingletonIndicator_value]
    simp [Agafonov.blockIndicator, List.length_ofFn, hwindow, hcode]
  · have hwindow :
        Agafonov.prefixList
            (fun j => wallDigit B hB x (k * t + s.val + j)) k ≠
          List.ofFn w := by
      intro h
      apply hmatch
      exact List.ofFn_injective (by
        simpa only [Agafonov.prefixList, u] using h)
    have hcode :
        (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val) t).val ≠
          wallWordIndex B k w := by
      intro h
      apply hmatch
      apply wallWordIndex_injective B k
      exact hpoint.symm.trans h
    rw [wallSingletonIndicator_value]
    simp [Agafonov.blockIndicator, List.length_ofFn, hwindow, hcode]

private theorem wallSum_range_mul_by_Fin (f : ℕ → ℕ) (k M : ℕ) :
    (∑ j ∈ Finset.range (k * M), f j) =
      ∑ s : Fin k, ∑ t ∈ Finset.range M, f (k * t + s.val) := by
  calc
    (∑ j ∈ Finset.range (k * M), f j) =
        ∑ t ∈ Finset.range M, ∑ s ∈ Finset.range k, f (t * k + s) := by
      rw [Nat.mul_comm k M]
      exact Agafonov.sum_range_mul_eq_blocks f M k
    _ = ∑ s ∈ Finset.range k, ∑ t ∈ Finset.range M, f (k * t + s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.mul_comm t k]
    _ = ∑ s : Fin k, ∑ t ∈ Finset.range M, f (k * t + s.val) :=
      (Fin.sum_univ_eq_sum_range
        (fun s => ∑ t ∈ Finset.range M, f (k * t + s)) k).symm

private theorem wallSum_short_tail (f : ℕ → ℕ)
    (k M u : ℕ) (hu : u ≤ k) :
    (∑ s ∈ Finset.range u, f (k * M + s)) =
      ∑ s : Fin k, (if s.val < u then f (k * M + s.val) else 0) := by
  have hfilter :
      (Finset.range k).filter (fun s => s < u) = Finset.range u := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hs
      exact hs.2
    · intro hs
      exact ⟨lt_of_lt_of_le hs hu, hs⟩
  calc
    (∑ s ∈ Finset.range u, f (k * M + s)) =
        ∑ s ∈ (Finset.range k).filter (fun s => s < u),
          f (k * M + s) := by rw [hfilter]
    _ = ∑ s ∈ Finset.range k,
        (if s < u then f (k * M + s) else 0) := by
      rw [Finset.sum_filter]
    _ = ∑ s : Fin k,
        (if s.val < u then f (k * M + s.val) else 0) :=
      (Fin.sum_univ_eq_sum_range
        (fun s => if s < u then f (k * M + s) else 0) k).symm

private theorem wallSum_range_split (f : ℕ → ℕ)
    (k N : ℕ) (hk : 0 < k) :
    (∑ j ∈ Finset.range N, f j) =
      (∑ s : Fin k, ∑ t ∈ Finset.range (N / k),
        f (k * t + s.val)) +
      (∑ s : Fin k,
        (if s.val < N % k then f (k * (N / k) + s.val) else 0)) := by
  have hN : N = k * (N / k) + N % k := by
    have h := Nat.mod_add_div N k
    omega
  calc
    (∑ j ∈ Finset.range N, f j) =
        (∑ j ∈ Finset.range (k * (N / k)), f j) +
          (∑ s ∈ Finset.range (N % k), f (k * (N / k) + s)) := by
      conv_lhs => rw [hN]
      rw [Finset.sum_range_add]
    _ = (∑ s : Fin k, ∑ t ∈ Finset.range (N / k),
          f (k * t + s.val)) +
        (∑ s : Fin k,
          (if s.val < N % k then f (k * (N / k) + s.val) else 0)) := by
      rw [wallSum_range_mul_by_Fin f k (N / k)]
      congr 1
      exact wallSum_short_tail f k (N / k) (N % k)
        (Nat.mod_lt N hk).le

/-- W2-P: the exact count at k*M starts is the sum of k phase counts.
Wall (1949), Theorem 2, repaired all-start counting convention. -/
theorem wallGroupedCount_exact
    (B k M : ℕ) (hB : 2 ≤ B)
    (hC : 2 ≤ B ^ k)
    (x : ℝ) (w : Fin k → Fin B) :
    Agafonov.blockCount (wallDigit B hB x) (List.ofFn w) (k * M) =
      ∑ s : Fin k,
        Agafonov.blockCount
          (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
          [⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩] M := by
  calc
    Agafonov.blockCount (wallDigit B hB x) (List.ofFn w) (k * M) =
        ∑ s : Fin k, ∑ t ∈ Finset.range M,
          Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w)
            (k * t + s.val) := by
      rw [Agafonov.blockCount_eq_sum]
      exact wallSum_range_mul_by_Fin
        (fun j => Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w) j)
        k M
    _ = ∑ s : Fin k, ∑ t ∈ Finset.range M,
          Agafonov.blockIndicator
            (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
            [⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩] t := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      exact wallGroupedBlockIndicator B k hB hC x w (wallWordIndex_lt_pow B k w) s t
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (Agafonov.blockCount_eq_sum
        (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
        [⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩] M).symm

/-- W2-P: exact arbitrary-N quotient/remainder identity.
Wall (1949), Theorem 2; the last N mod k starts are counted once. -/
theorem wallGroupedCount_general
    (B k N : ℕ) (hB : 2 ≤ B)
    (hC : 2 ≤ B ^ k)
    (x : ℝ) (w : Fin k → Fin B) :
    Agafonov.blockCount (wallDigit B hB x) (List.ofFn w) N =
      (∑ s : Fin k,
        Agafonov.blockCount
          (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
          [⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩] (N / k)) +
      (∑ s : Fin k,
        (if s.val < N % k ∧
              (wallDigit (B ^ k) hC
                (x * (B : ℝ) ^ s.val) (N / k)).val =
                  wallWordIndex B k w
        then 1 else 0)) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      norm_num at hC
    · exact hpos
  calc
    Agafonov.blockCount (wallDigit B hB x) (List.ofFn w) N =
        (∑ s : Fin k, ∑ t ∈ Finset.range (N / k),
          Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w)
            (k * t + s.val)) +
        (∑ s : Fin k,
          (if s.val < N % k then
            Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w)
              (k * (N / k) + s.val) else 0)) := by
      rw [Agafonov.blockCount_eq_sum]
      exact wallSum_range_split
        (fun j => Agafonov.blockIndicator (wallDigit B hB x) (List.ofFn w) j)
        k N hk
    _ = (∑ s : Fin k,
          Agafonov.blockCount
            (wallDigit (B ^ k) hC (x * (B : ℝ) ^ s.val))
            [⟨wallWordIndex B k w, wallWordIndex_lt_pow B k w⟩] (N / k)) +
        (∑ s : Fin k,
          (if s.val < N % k ∧
                (wallDigit (B ^ k) hC
                  (x * (B : ℝ) ^ s.val) (N / k)).val =
                    wallWordIndex B k w
          then 1 else 0)) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro s _
        rw [Agafonov.blockCount_eq_sum]
        apply Finset.sum_congr rfl
        intro t _
        exact wallGroupedBlockIndicator B k hB hC x w (wallWordIndex_lt_pow B k w) s t
      · apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s.val < N % k
        · simpa only [hs, true_and, ↓reduceIte, wallSingletonIndicator_value] using
            (wallGroupedBlockIndicator B k hB hC x w (wallWordIndex_lt_pow B k w) s (N / k))
        · simp [hs]

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallWordIndex_lt_pow
#print axioms Agafonov.Wall1949.wallGroupedDigit
#print axioms Agafonov.Wall1949.wallGroupedCount_exact
#print axioms Agafonov.Wall1949.wallGroupedCount_general
