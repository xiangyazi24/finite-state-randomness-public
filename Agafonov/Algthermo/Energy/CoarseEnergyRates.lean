module
public import Agafonov.Algthermo.Energy.TropicalCoarseCellCover
public import Agafonov.Algthermo.ComponentGibbsEquilibria
@[expose] public section

/-!
# Energy bounds from coarse cells

The complete-component cover in §4 of *Partition functions of finite-state
energies and loss of normality* gives an additive energy estimate. The
loss from cells traversing several components depends on the state count.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

private theorem coarseCellProduct_le {b d n : ℕ} {M : WeightedEdges b d}
    (s : Fin n → Option (Finset (Fin d))) (hs : CoarseCellAssignment M s)
    (mass : Fin n → ℝ) (u δ : ℝ) (hδ : 0 ≤ δ)
    (hnonneg : ∀ i, 0 ≤ mass i)
    (hbound : ∀ i, mass i ≤ (2 : ℝ) ^ (u + if s i = none then δ else 0)) :
    (∏ i, mass i) ≤ (2 : ℝ) ^ ((n : ℝ) * u + (d - 1 : ℕ) * δ) := by
  classical
  calc
    (∏ i, mass i) ≤ ∏ i, (2 : ℝ) ^ (u + if s i = none then δ else 0) :=
      Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => hbound i)
    _ = (2 : ℝ) ^ ((n : ℝ) * u +
        (↑(∑ i, if s i = none then (1 : ℕ) else 0) : ℝ) * δ) := by
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum,
        Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ ≤ _ := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.2) hδ) _)

/-- If each restricted cell has energy at most `u` and each unrestricted
cell at most `u + δ`, then only `d - 1` copies of `δ` are charged. The
matrix case also charges the logarithm of a finite assignment count. -/
theorem energy_le_of_coarseCellMass {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation) (cells : List (List (Fin b)))
    (hcell : cells.flatten ≠ []) (bad : List (Fin b))
    (hbad : ∀ p : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates p) →
      ∀ x y, ¬ M.supports (M.tropicalClassStates p) bad x y)
    (hfactors : ∀ i : Fin cells.length, ∃ u w, cells.get i = u ++ bad ++ w)
    (u δ : ℝ) (hδ : 0 ≤ δ)
    (hbound : ∀ (i : Fin cells.length) (s : Option (Finset (Fin d))),
      (∀ J, s = some J → M.CompleteComponent J) →
      (match mode with
        | .matrixProduct => matrixCoarseCellMass M (cells.get i) s
        | .tropical => tropicalCoarseCellMass M (cells.get i) s) ≤
          (2 : ℝ) ^ (u + if s = none then δ else 0)) :
    M.energy mode cells.flatten ≤
      (cells.length : ℝ) * u + (d - 1 : ℕ) * δ +
        (cells.length : ℝ) * logBits ((1 + 2 ^ d : ℕ) : ℝ) := by
  classical
  let R := (cells.length : ℝ) * u + (d - 1 : ℕ) * δ
  let B : ℝ := ((1 + 2 ^ d : ℕ) : ℝ)
  have hB : 1 ≤ B := by
    dsimp [B]
    exact_mod_cast (Nat.le_add_right 1 (2 ^ d))
  have hlog : 0 ≤ logBits B :=
    div_nonneg (Real.log_nonneg hB) (Real.log_nonneg (by norm_num))
  have hBexp : (2 : ℝ) ^ logBits B = B := by
    unfold logBits
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      Real.exp_log (zero_lt_one.trans_le hB)]
  cases mode with
  | matrixProduct =>
      let S := (Finset.univ : Finset (Fin cells.length → Option (Finset (Fin d)))).filter
        (CoarseCellAssignment M)
      have hsum := matrixMass_le_coarseCellCover_of_forbiddenFactor M cells
        (fun h => hcell (h ▸ rfl)) bad hbad hfactors
      have hm (s) (hs : s ∈ S) :
          (∏ i, matrixCoarseCellMass M (cells.get i) (s i)) ≤ (2 : ℝ) ^ R := by
        have hs := (Finset.mem_filter.mp hs).2
        apply coarseCellProduct_le s hs _ u δ hδ
        · intro i
          cases s i <;> exact matrixMass_nonneg _ _
        · intro i
          exact hbound i (s i) (hs.1 i)
      have hcard : (S.card : ℝ) ≤ B ^ cells.length := by
        dsimp [B, S]
        exact_mod_cast (card_coarseCellAssignments_le (n := cells.length) M)
      have hs : (∑ s ∈ S, ∏ i, matrixCoarseCellMass M (cells.get i) (s i)) ≤
          B ^ cells.length * (2 : ℝ) ^ R := by
        calc
          _ ≤ ∑ _s ∈ S, (2 : ℝ) ^ R := Finset.sum_le_sum hm
          _ = (S.card : ℝ) * (2 : ℝ) ^ R := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by norm_num) _)
      have hexp : B ^ cells.length * (2 : ℝ) ^ R =
          (2 : ℝ) ^ (R + (cells.length : ℝ) * logBits B) := by
        have hBpow : B ^ cells.length = (2 : ℝ) ^ ((cells.length : ℝ) * logBits B) := by
          rw [mul_comm (cells.length : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)
            (logBits B) (cells.length : ℝ), hBexp, Real.rpow_natCast]
        calc
          _ = (2 : ℝ) ^ ((cells.length : ℝ) * logBits B) * (2 : ℝ) ^ R :=
            congrArg (fun x : ℝ => x * (2 : ℝ) ^ R) hBpow
          _ = (2 : ℝ) ^ R * (2 : ℝ) ^ ((cells.length : ℝ) * logBits B) := mul_comm _ _
          _ = _ := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) R _).symm
      rw [hexp] at hs
      rw [matrixMass_eq_energyExponential M hM cells.flatten hcell] at hsum
      exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hsum.trans hs)
  | tropical =>
      obtain ⟨s, hs, hm⟩ := tropicalWordMass_le_coarseCellCover_of_forbiddenFactor
        M hM cells bad hbad hfactors
      have hp : (∏ i, tropicalCoarseCellMass M (cells.get i) (s i)) ≤ (2 : ℝ) ^ R := by
        apply coarseCellProduct_le s hs _ u δ hδ
        · intro i
          cases s i with
          | none => exact M.tropicalWordMass_nonneg _
          | some J => exact tropicalFilteredMass_nonneg M _ _
        · intro i
          exact hbound i (s i) (hs.1 i)
      rw [M.tropicalWordMass_eq_energy hM] at hm
      exact ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hm.trans hp)).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hlog))


end Agafonov.Algthermo.Energy
