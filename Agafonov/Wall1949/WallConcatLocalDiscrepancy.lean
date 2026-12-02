import Agafonov.Wall1949.WallDeBruijnSubexponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local discrepancy of concatenated de Bruijn cycles

The finite step of the corrected Section 5 concatenation theorem of
Wall (1949), plan row W9-K. For a prefix length `N` inside the block
`i` (`wallBlockStart n i ≤ N ≤ wallBlockStart n (i + 1)`) and a word of
length `k ≤ n i`, the count of the word in the concatenated stream differs
from `N / 2^k` by at most `δ N` plus the completed-cycle errors, the
exceptional term of the local de Bruijn prefix estimate, the half-window
term and the seam term. The `δ N` term comes from the current incomplete
cycle and is kept proportional to `N`, not to the block start.
-/

namespace Agafonov.Wall1949

open scoped BigOperators Classical

/-- The total discrepancy of the completed cyclic periods is bounded by
the sum of their individual cyclic-prefix errors.
Wall (1949), Section 5, completed-period counting estimate. -/
private theorem wallConcat_completed_cycle_sum_bound
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Fin 2) (i : ℕ) :
    |((∑ j ∈ Finset.range i,
        wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j) : ℕ) : ℝ) -
      (∑ j ∈ Finset.range i,
        ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k)| ≤
      ∑ j ∈ Finset.range i, wallConcatCycleError (n j) k := by
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range i,
        (((wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j) : ℕ) : ℝ) -
          ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k)| ≤
        ∑ j ∈ Finset.range i,
          |((wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j) : ℕ) : ℝ) -
            ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range i, wallConcatCycleError (n j) k := by
      apply Finset.sum_le_sum
      intro j _hj
      exact wallConcatCycleError_bound
        (n j) k (2 ^ n j) hk le_rfl (c j) (hc j) w

/-- The expected masses of the completed periods and the current
incomplete period add to the expected mass of the whole prefix.
Wall (1949), Section 5, concatenation length decomposition. -/
private theorem wallConcat_expected_mass_identity
    (n : ℕ → ℕ) (i N k : ℕ)
    (hlo : wallBlockStart n i ≤ N) :
    (∑ j ∈ Finset.range i,
      ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k) +
      ((N - wallBlockStart n i : ℕ) : ℝ) / (2 : ℝ) ^ k =
        (N : ℝ) / (2 : ℝ) ^ k := by
  have hstart :
      (wallBlockStart n i : ℝ) =
        ∑ j ∈ Finset.range i, ((2 ^ n j : ℕ) : ℝ) := by
    simp only [wallBlockStart, Nat.cast_sum]
  have hN :
      wallBlockStart n i + (N - wallBlockStart n i) = N :=
    Nat.add_sub_of_le hlo
  have hNreal :
      (N : ℝ) =
        (wallBlockStart n i : ℝ) +
          ((N - wallBlockStart n i : ℕ) : ℝ) := by
    exact_mod_cast hN.symm
  have hsum :
      (∑ j ∈ Finset.range i,
        ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k) =
          (wallBlockStart n i : ℝ) / (2 : ℝ) ^ k := by
    calc
      _ = (∑ j ∈ Finset.range i, ((2 ^ n j : ℕ) : ℝ)) *
            ((2 : ℝ) ^ k)⁻¹ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      _ = (wallBlockStart n i : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
        rw [← hstart]
      _ = _ := by
        rw [div_eq_mul_inv]
  calc
    _ = (wallBlockStart n i : ℝ) / (2 : ℝ) ^ k +
          ((N - wallBlockStart n i : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      rw [hsum]
    _ = ((wallBlockStart n i : ℝ) +
          ((N - wallBlockStart n i : ℕ) : ℝ)) / (2 : ℝ) ^ k := by
      rw [add_div]
    _ = (N : ℝ) / (2 : ℝ) ^ k := by
      rw [← hNreal]

/-- The concatenated count is controlled by the completed-cycle errors,
the local de Bruijn prefix error, and the block-boundary seam cost.
The local exceptional-prefix contribution is kept as δ times the
actual local length before using that this length is at most N.
Wall (1949), Section 5, corrected local concatenation discrepancy. -/
theorem wallConcat_local_discrepancy
    (n : ℕ → ℕ) (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Fin 2)
    (δ : ℝ) (hδ : 0 < δ) (i N : ℕ)
    (hkn : k ≤ n i)
    (hlo : wallBlockStart n i ≤ N)
    (hhi : N ≤ wallBlockStart n (i + 1)) :
    |(Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
      (N : ℝ) / (2 : ℝ) ^ k| ≤
      δ * (N : ℝ) +
        ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
          (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
            Real.exp (-2 * δ ^ 2 *
              ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
          ((n i - k : ℕ) : ℝ) / 2 +
          (k * (i + 1) : ℝ)) := by
  let L : ℕ := N - wallBlockStart n i
  let P : ℝ :=
    ((∑ j ∈ Finset.range i,
      wallCyclicPrefixCount (n j) k (c j) w (2 ^ n j) : ℕ) : ℝ)
  let Q : ℝ :=
    (wallCyclicPrefixCount (n i) k (c i) w L : ℝ)
  let E : ℝ :=
    ∑ j ∈ Finset.range i,
      ((2 ^ n j : ℕ) : ℝ) / (2 : ℝ) ^ k
  let R : ℝ := (L : ℝ) / (2 : ℝ) ^ k
  have hL : L ≤ 2 ^ n i := by
    rw [wallBlockStart_succ] at hhi
    dsimp [L]
    omega
  have hLleN : L ≤ N := by
    dsimp [L]
    exact Nat.sub_le _ _
  have hdecomp :
      |(Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
        (P + Q)| ≤ (k * (i + 1) : ℝ) := by
    have h := wallConcat_count_decomposition n c w i N hlo hhi
    dsimp [P, Q]
    rw [Nat.cast_add] at h
    exact h
  have hcompleted :
      |P - E| ≤
        ∑ j ∈ Finset.range i, wallConcatCycleError (n j) k := by
    dsimp [P, E]
    exact wallConcat_completed_cycle_sum_bound n c hc hk w i
  have hlocal :
      |Q - R| ≤
        δ * (L : ℝ) +
          (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
            Real.exp (-2 * δ ^ 2 *
              ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
          ((n i - k : ℕ) : ℝ) / 2 := by
    dsimp [Q, R, L]
    exact wallDeBruijn_local_prefix_bound
      (n i) k (N - wallBlockStart n i) hk hkn hL
      (c i) (hc i) w δ hδ
  have hexpected :
      E + R = (N : ℝ) / (2 : ℝ) ^ k := by
    dsimp [E, R, L]
    exact wallConcat_expected_mass_identity n i N k hlo
  have hsplit :
      (P + Q) - (N : ℝ) / (2 : ℝ) ^ k =
        (P - E) + (Q - R) := by
    rw [← hexpected]
    ring
  have hcombined :
      |(P + Q) - (N : ℝ) / (2 : ℝ) ^ k| ≤
        (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
          (δ * (L : ℝ) +
            (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
              Real.exp (-2 * δ ^ 2 *
                ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
            ((n i - k : ℕ) : ℝ) / 2) := by
    rw [hsplit]
    calc
      |(P - E) + (Q - R)| ≤ |P - E| + |Q - R| :=
        abs_add_le _ _
      _ ≤
          (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
            (δ * (L : ℝ) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * δ ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2) :=
        add_le_add hcompleted hlocal
  have hdelta :
      δ * (L : ℝ) ≤ δ * (N : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    exact_mod_cast hLleN
  calc
    |(Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
        (N : ℝ) / (2 : ℝ) ^ k| ≤
        |(Agafonov.blockCount (wallConcatStream n c) (List.ofFn w) N : ℝ) -
          (P + Q)| +
        |(P + Q) - (N : ℝ) / (2 : ℝ) ^ k| :=
      abs_sub_le _ _ _
    _ ≤
        (k * (i + 1) : ℝ) +
          ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
            (δ * (L : ℝ) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * δ ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2)) :=
      add_le_add hdecomp hcombined
    _ ≤
        (k * (i + 1) : ℝ) +
          ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
            (δ * (N : ℝ) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * δ ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2)) := by
      exact add_le_add le_rfl
        (add_le_add le_rfl (add_le_add (add_le_add hdelta le_rfl) le_rfl))
    _ =
        δ * (N : ℝ) +
          ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
            (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
              Real.exp (-2 * δ ^ 2 *
                ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
            ((n i - k : ℕ) : ℝ) / 2 +
            (k * (i + 1) : ℝ)) := by
      ring

#print axioms Agafonov.Wall1949.wallConcat_local_discrepancy

end Agafonov.Wall1949
