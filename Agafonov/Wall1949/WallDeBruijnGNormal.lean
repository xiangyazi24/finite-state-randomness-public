import Agafonov.Wall1949.WallConcatLocalDiscrepancy
import Agafonov.Wall1949.WallConditionG
import Agafonov.Wall1949.WallDeBruijnGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Concatenated de Bruijn cycles under condition (G)

The corrected Section 5 concatenation theorem of Wall (1949), plan row W9-K,
in its strongest proved form. If the block orders satisfy `j ≤ n j` and the
subexponential condition (G), the concatenation of cyclic de Bruijn
sequences of orders `n 0, n 1, …` is normal, and the binary real it defines
is in Wall's Class II. A strictly increasing order sequence with
`(n (i+1) - n i) / n (i+1) → 0` satisfies (G). The finite step is the local
discrepancy bound; the limit argument keeps the current incomplete cycle's
error proportional to the prefix length.
-/
namespace Agafonov.Wall1949

open Filter Topology
open scoped BigOperators Classical

private theorem wallBlockStart_mono_for_normality
    (n : ℕ → ℕ) : Monotone (wallBlockStart n) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
      calc
        wallBlockStart n i ≤ wallBlockStart n j := ih
        _ ≤ wallBlockStart n (j + 1) := by
          rw [wallBlockStart_succ]
          exact Nat.le_add_right _ _

private theorem wallBlockIndex_ge_of_start_le
    (n : ℕ → ℕ) (I N : ℕ)
    (hN : wallBlockStart n I ≤ N) :
    I ≤ wallBlockIndex n N := by
  have hidx :=
    (wallBlockIndex_eq_iff n N (wallBlockIndex n N)).mp rfl
  by_contra hnot
  have hlt : wallBlockIndex n N < I := Nat.lt_of_not_ge hnot
  have hsucc : wallBlockIndex n N + 1 ≤ I := Nat.succ_le_iff.mpr hlt
  have hmono := wallBlockStart_mono_for_normality n hsucc
  omega

private theorem wallConcatStream_isNormal_of_local_errors
    (n : ℕ → ℕ)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i))
    (horder : ∀ j, j ≤ n j)
    (herrors :
      ∀ k : ℕ, 1 ≤ k →
        ∀ δ ε : ℝ, 0 < δ → 0 < ε →
          ∀ᶠ i : ℕ in atTop,
            (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * δ ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2 +
              ((k * (i + 1) : ℕ) : ℝ) ≤
                ε * (wallBlockStart n i : ℝ)) :
    Agafonov.IsNormal (wallConcatStream n c) := by
  intro w e he
  cases w with
  | nil =>
      refine ⟨0, ?_⟩
      intro N _
      have hzero :
          Agafonov.blockCount (wallConcatStream n c) [] N = N := by
        simp [Agafonov.blockCount, Agafonov.prefixList]
      simp [hzero]
  | cons a tail =>
      let k : ℕ := (a :: tail).length
      let v : Fin k → Fin 2 := (a :: tail).get
      have hk : 1 ≤ k := by simp [k]
      have hlist : List.ofFn v = a :: tail := List.ofFn_get _
      have heR : (0 : ℝ) < (e : ℝ) := by
        exact_mod_cast he
      have hp : (0 : ℝ) < (2 : ℝ) ^ k :=
        pow_pos (by norm_num) _
      let scale : ℝ := (e : ℝ) * (2 : ℝ) ^ k
      have hscale : 0 < scale := by
        dsimp [scale]
        exact mul_pos heR hp
      let eta : ℝ := scale⁻¹ / 2
      have heta : 0 < eta := by
        dsimp [eta]
        exact div_pos (inv_pos.mpr hscale) (by norm_num)
      obtain ⟨I₀, hI₀⟩ :=
        Filter.eventually_atTop.mp (herrors k hk eta eta heta heta)
      let I : ℕ := max I₀ k
      have hI₀I : I₀ ≤ I := le_max_left _ _
      have hkI : k ≤ I := le_max_right _ _
      have hevent :
          ∀ᶠ N : ℕ in atTop,
            e * (2 ^ k * Agafonov.blockCount
              (wallConcatStream n c) (a :: tail) N) ≤ e * N + N ∧
            e * N ≤
              e * (2 ^ k * Agafonov.blockCount
                (wallConcatStream n c) (a :: tail) N) + N := by
        filter_upwards [eventually_ge_atTop (wallBlockStart n I)]
          with N hN
        let i : ℕ := wallBlockIndex n N
        have hi : I ≤ i :=
          wallBlockIndex_ge_of_start_le n I N hN
        have hidx :
            wallBlockStart n i ≤ N ∧
              N < wallBlockStart n (i + 1) := by
          simpa [i] using
            (wallBlockIndex_eq_iff n N (wallBlockIndex n N)).mp rfl
        have hki : k ≤ n i :=
          le_trans (le_trans hkI hi) (horder i)
        have hsmall :
            (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * eta ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2 +
              ((k * (i + 1) : ℕ) : ℝ) ≤
                eta * (wallBlockStart n i : ℝ) :=
          hI₀ i (hI₀I.trans hi)
        have hseam :
            ((k * (i + 1) : ℕ) : ℝ) =
              (k * (i + 1) : ℝ) := by
          norm_cast
        have hother :
            (∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
              (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                Real.exp (-2 * eta ^ 2 *
                  ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
              ((n i - k : ℕ) : ℝ) / 2 +
              (k * (i + 1) : ℝ) ≤
                eta * (wallBlockStart n i : ℝ) := by
          rw [← hseam]
          exact hsmall
        have hdisc := wallConcat_local_discrepancy
          n c hc hk v eta heta i N hki hidx.1 hidx.2.le
        rw [hlist] at hdisc
        have hbd :
            |(Agafonov.blockCount
                (wallConcatStream n c) (a :: tail) N : ℝ) -
              (N : ℝ) / (2 : ℝ) ^ k| ≤
                scale⁻¹ * (N : ℝ) := by
          calc
            _ ≤ eta * (N : ℝ) +
                ((∑ j ∈ Finset.range i, wallConcatCycleError (n j) k) +
                  (2 * (k : ℝ)) * ((2 ^ n i : ℕ) : ℝ) *
                    Real.exp (-2 * eta ^ 2 *
                      ((n i - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
                  ((n i - k : ℕ) : ℝ) / 2 +
                  (k * (i + 1) : ℝ)) := hdisc
            _ ≤ eta * (N : ℝ) +
                eta * (wallBlockStart n i : ℝ) :=
              add_le_add le_rfl hother
            _ ≤ eta * (N : ℝ) + eta * (N : ℝ) :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hidx.1) heta.le)
            _ = scale⁻¹ * (N : ℝ) := by
              dsimp [eta]
              ring
        have hupper := (abs_le.mp hbd).2
        have hlower := (abs_le.mp hbd).1
        have hscale_cancel : scale * scale⁻¹ = 1 :=
          mul_inv_cancel₀ hscale.ne'
        have hdenom :
            scale * ((N : ℝ) / (2 : ℝ) ^ k) =
              (e : ℝ) * (N : ℝ) := by
          dsimp [scale]
          field_simp [hp.ne']
        have hpoint :
            scale *
                ((Agafonov.blockCount
                  (wallConcatStream n c) (a :: tail) N : ℝ) -
                  (N : ℝ) / (2 : ℝ) ^ k) =
              (e : ℝ) * (2 : ℝ) ^ k *
                  (Agafonov.blockCount
                    (wallConcatStream n c) (a :: tail) N : ℝ) -
                (e : ℝ) * (N : ℝ) := by
          rw [mul_sub, hdenom]
        have hUpperScaled :
            (e : ℝ) * (2 : ℝ) ^ k *
                (Agafonov.blockCount
                  (wallConcatStream n c) (a :: tail) N : ℝ) -
              (e : ℝ) * (N : ℝ) ≤ (N : ℝ) := by
          have hh := mul_le_mul_of_nonneg_left hupper hscale.le
          rw [hpoint, ← mul_assoc, hscale_cancel, one_mul] at hh
          exact hh
        have hLowerScaled :
            -(N : ℝ) ≤
              (e : ℝ) * (2 : ℝ) ^ k *
                  (Agafonov.blockCount
                    (wallConcatStream n c) (a :: tail) N : ℝ) -
                (e : ℝ) * (N : ℝ) := by
          have hh := mul_le_mul_of_nonneg_left hlower hscale.le
          rw [hpoint, mul_neg, ← mul_assoc, hscale_cancel, one_mul] at hh
          exact hh
        constructor
        · have hh :
              ((e * (2 ^ k * Agafonov.blockCount
                (wallConcatStream n c) (a :: tail) N) : ℕ) : ℝ) ≤
                ((e * N + N : ℕ) : ℝ) := by
            push_cast
            nlinarith [hUpperScaled]
          exact_mod_cast hh
        · have hh :
              ((e * N : ℕ) : ℝ) ≤
                ((e * (2 ^ k * Agafonov.blockCount
                  (wallConcatStream n c) (a :: tail) N) + N : ℕ) : ℝ) := by
            push_cast
            nlinarith [hLowerScaled]
          exact_mod_cast hh
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
      exact ⟨N, hN⟩

/-- Condition (G), together with the lower bound on the block orders,
makes the concatenation of cyclic de Bruijn periods normal.
Wall (1949), Section 5, corrected concatenation theorem W9-K. -/
theorem wallConcatStream_isNormal_conditionG
    (n : ℕ → ℕ) (hG : WallConditionG n)
    (horder : ∀ j, j ≤ n j)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i)) :
    Agafonov.IsNormal (wallConcatStream n c) :=
  wallConcatStream_isNormal_of_local_errors n c hc horder
    (fun k hk δ ε hδ hε =>
      wallConditionG_other_errors_small
        n hG horder k hk δ ε hδ hε)

/-- Under condition (G), the binary real defined by the concatenated
de Bruijn cycles belongs to Wall Class II.
Wall (1949), Section 5, corrected Class-II conclusion. -/
theorem wallConcatStream_classII_conditionG
    (n : ℕ → ℕ) (hG : WallConditionG n)
    (horder : ∀ j, j ≤ n j)
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i)) :
    WallClassII 2 (by decide)
      (wallDigitsReal 2 (by decide) (wallConcatStream n c)) :=
  wallBinaryReal_classII_of_normal (wallConcatStream n c)
    (wallConcatStream_isNormal_conditionG n hG horder c hc)

/-- A vanishing relative increment of successive orders implies
normality of the concatenated de Bruijn stream.
Wall (1949), Section 5, corrected growth criterion W9-K. -/
theorem wallConcatStream_isNormal_of_ratio
    (n : ℕ → ℕ) (hstrict : StrictMono n)
    (hratio : Tendsto
      (fun i : ℕ =>
        ((n (i + 1) : ℝ) - (n i : ℝ)) / (n (i + 1) : ℝ))
      atTop (𝓝 0))
    (c : ∀ i, Fin (2 ^ n i) → Fin 2)
    (hc : ∀ i, IsCyclicDeBruijn (n i) (c i)) :
    Agafonov.IsNormal (wallConcatStream n c) := by
  have horder : ∀ j, j ≤ n j := hstrict.id_le
  exact wallConcatStream_isNormal_conditionG n
    (wallConditionG_of_ratio n hstrict hratio) horder c hc

#print axioms Agafonov.Wall1949.wallConcatStream_isNormal_conditionG
#print axioms Agafonov.Wall1949.wallConcatStream_classII_conditionG
#print axioms Agafonov.Wall1949.wallConcatStream_isNormal_of_ratio

end Agafonov.Wall1949
