import Agafonov.Wall1949.WallDeBruijnLocal
import Agafonov.Wall1949.WallWindowMGF
import Agafonov.Wall1949.WallDeBruijnGrowth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Subexponential de Bruijn concatenation estimates


The first three results give the disjoint-window Hoeffding tail, its
transport to exceptional starts of a de Bruijn cycle, and the resulting
uniform local-prefix discrepancy estimate. The subexponential
concatenation criterion is recorded below as an open proof obligation.
-/


namespace Agafonov.Wall1949


open scoped BigOperators Classical


/-- The two-sided Hoeffding bound for centered counts of pairwise
disjoint windows in a uniform binary word. Wall (1949), Section 5. -/
theorem wallUniform_disjoint_tail
    (n k : ℕ) (hkn : k ≤ n)
    (s : Finset (Fin (n - k + 1)))
    (w : Fin k → Fin 2)
    (hs : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' →
      j.val + k ≤ j'.val ∨ j'.val + k ≤ j.val)
    (a : ℝ) (ha : 0 < a) :
    (((Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun u => a <
        |∑ j ∈ s, (wallUniformWordIndicator n k hkn w j u -
          ((2 : ℝ) ^ k)⁻¹)|)).card : ℝ) ≤
      2 * (2 : ℝ) ^ n *
        Real.exp (-2 * a ^ 2 / (s.card : ℝ)) := by
  classical
  by_cases hsne : s.Nonempty
  · exact wallUniform_disjoint_tail_of_mgf n k hkn s hsne w a ha
      (fun t => wallUniform_disjoint_mgf n k hkn w s hs t)
  · have hsEq : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hsne ⟨j, hj⟩
    have hnot : ¬ a < (0 : ℝ) := not_lt_of_ge ha.le
    have hcard :
        (Finset.univ.filter
          (fun u : Fin n → Fin 2 =>
            a < |∑ j ∈ s,
              (wallUniformWordIndicator n k hkn w j u -
                ((2 : ℝ) ^ k)⁻¹)|)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      have hu'' : a < (0 : ℝ) := by
        simpa [hsEq] using hu'
      exact hnot hu''
    rw [hcard, hsEq]
    simp


private theorem wallUniform_residue_class_tail
    (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (w : Fin k → Fin 2) (δ : ℝ) (hδ : 0 < δ)
    (h : Fin k) :
    (((Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun u =>
        δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) <
          |∑ j : Fin (n - k + 1),
            (if j.val % k = h.val then
              wallUniformWordIndicator n k hkn w j u -
                ((2 : ℝ) ^ k)⁻¹ else 0)|)).card : ℝ) ≤
      (2 : ℝ) * ((2 ^ n : ℕ) : ℝ) *
        Real.exp (-2 * δ ^ 2 *
          ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
  classical
  let s : Finset (Fin (n - k + 1)) :=
    Finset.univ.filter (fun j => j.val % k = h.val)
  have hq : 0 < n - k + 1 := by omega
  have hqR : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hq
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast hk
  have hthreshold :
      0 < δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) :=
    div_pos (mul_pos hδ hqR) hkR
  have hsum (u : Fin n → Fin 2) :
      (∑ j ∈ s,
        (wallUniformWordIndicator n k hkn w j u -
          ((2 : ℝ) ^ k)⁻¹)) =
      ∑ j : Fin (n - k + 1),
        (if j.val % k = h.val then
          wallUniformWordIndicator n k hkn w j u -
            ((2 : ℝ) ^ k)⁻¹ else 0) := by
    dsimp [s]
    rw [Finset.sum_filter]
  have hdisjoint :
      ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' →
        j.val + k ≤ j'.val ∨ j'.val + k ≤ j.val := by
    intro j hj j' hj' hjne
    exact wallUniform_residue_windows_disjoint
      (n - k + 1) k hk h j j'
      (Finset.mem_filter.mp hj).2
      (Finset.mem_filter.mp hj').2 hjne
  by_cases hsne : s.Nonempty
  · have htail := wallUniform_disjoint_tail n k hkn s w
      hdisjoint
      (δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) hthreshold
    have htail' :
        (((Finset.univ : Finset (Fin n → Fin 2)).filter
          (fun u =>
            δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) <
              |∑ j : Fin (n - k + 1),
                (if j.val % k = h.val then
                  wallUniformWordIndicator n k hkn w j u -
                    ((2 : ℝ) ^ k)⁻¹ else 0)|)).card : ℝ) ≤
          2 * ((2 ^ n : ℕ) : ℝ) *
            Real.exp (-2 *
              (δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 /
              (s.card : ℝ)) := by
      simpa only [hsum, Nat.cast_pow, Nat.cast_ofNat] using htail
    have hcardNat : s.card ≤ n - k + 1 := by
      calc
        s.card ≤ (Finset.univ : Finset (Fin (n - k + 1))).card :=
          Finset.card_le_univ s
        _ = n - k + 1 := by simp
    have hcardLe : (s.card : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardNat
    have hcardPos : (0 : ℝ) < (s.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hsne
    have hqcard :
        ((n - k + 1 : ℕ) : ℝ) * (s.card : ℝ) ≤
          ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      calc
        _ ≤ ((n - k + 1 : ℕ) : ℝ) *
            ((n - k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcardLe hqR.le
        _ = _ := by ring
    have hcoeff :
        δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2 ≤
          (δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 /
            (s.card : ℝ) := by
      rw [le_div_iff₀ hcardPos]
      field_simp [hkR.ne']
      nlinarith [
        mul_le_mul_of_nonneg_left hqcard (sq_nonneg δ)]
    have hexp :
        Real.exp (-2 *
          (δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 /
            (s.card : ℝ)) ≤
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 2)
      calc
        _ = -(2 * ((δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 /
              (s.card : ℝ))) := by ring
        _ ≤ -(2 * (δ ^ 2 * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2)) :=
          neg_le_neg h2
        _ = _ := by ring
    calc
      (((Finset.univ : Finset (Fin n → Fin 2)).filter
        (fun u =>
          δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) <
            |∑ j : Fin (n - k + 1),
              (if j.val % k = h.val then
                wallUniformWordIndicator n k hkn w j u -
                  ((2 : ℝ) ^ k)⁻¹ else 0)|)).card : ℝ)
          ≤ 2 * ((2 ^ n : ℕ) : ℝ) *
            Real.exp (-2 *
              (δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 /
              (s.card : ℝ)) := htail'
      _ ≤ 2 * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity
  · have hsEq : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hsne ⟨j, hj⟩
    have hcard :
        (Finset.univ.filter
          (fun u : Fin n → Fin 2 =>
            δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) <
              |∑ j : Fin (n - k + 1),
                (if j.val % k = h.val then
                  wallUniformWordIndicator n k hkn w j u -
                    ((2 : ℝ) ^ k)⁻¹ else 0)|)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      rw [← hsum u] at hu'
      have hfalse :
          ¬ δ * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) < (0 : ℝ) :=
        not_lt_of_ge hthreshold.le
      exact hfalse (by simpa [hsEq] using hu')
    rw [hcard]
    simp
    positivity


/-- For a de Bruijn cycle, the number of cyclic starts whose moving
mean differs from the target frequency by more than δ has the
Hoeffding bound obtained from its residue classes. Wall (1949),
Section 5, corrected concatenation argument. -/
theorem wallDeBruijn_exceptional_starts
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) (δ : ℝ) (hδ : 0 < δ) :
    (((Finset.range (2 ^ n)).filter
      (fun t =>
        δ < |wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹|)).card : ℝ) ≤
      (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
        Real.exp (-2 * δ ^ 2 *
          ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) := by
  have hk0 : 0 < k := by omega
  have huniform :=
    wallUniform_movingMean_tail_of_residue_tails
      n k hk0 hkn w δ
      (fun h => wallUniform_residue_class_tail n k hk0 hkn w δ hδ h)
  exact wallDeBruijn_exceptional_starts_of_uniform_tail
    n k hkn c hc w δ huniform


/-- The local cyclic-prefix discrepancy follows from the exceptional
start count and the moving-average boundary estimate. Wall (1949),
Section 5, corrected concatenation argument. -/
theorem wallDeBruijn_local_prefix_bound
    (n k L : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) (δ : ℝ) (hδ : 0 < δ) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        (L : ℝ) / (2 : ℝ) ^ k| ≤
      δ * (L : ℝ) +
        (2 * k : ℝ) * ((2 ^ n : ℕ) : ℝ) *
          Real.exp (-2 * δ ^ 2 *
            ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) +
        ((n - k : ℕ) : ℝ) / 2 := by
  exact wallDeBruijn_local_prefix_bound_of_exceptional
    n k L hL c w δ hδ.le
    (wallDeBruijn_exceptional_starts n k hk hkn c hc w δ hδ)





#print axioms wallUniform_disjoint_tail
#print axioms wallDeBruijn_exceptional_starts
#print axioms wallDeBruijn_local_prefix_bound


end Agafonov.Wall1949
