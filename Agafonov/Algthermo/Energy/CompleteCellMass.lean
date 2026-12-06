module
public import Agafonov.Algthermo.Energy.ReturnClusterEnergy
public import Agafonov.Algthermo.Energy.TropicalCoarseCellCover
public import Agafonov.Algthermo.Energy.ChannelLengthBound
public import Agafonov.Algthermo.ComponentGibbsEquilibria
@[expose] public section

/-!
# Complete-component masses after a return

The first return puts any surviving suffix into a marker cluster. This
decomposition is used by the coarse-cell argument of §4 of *Partition
functions of finite-state energies and loss of normality*.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

private theorem exists_columnCluster_of_return_end {b d : ℕ} (M : WeightedEdges b d)
    {v u : List (Fin b)} {J : Finset (Fin d)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) {i j : Fin d}
    (hu : v <:+ u) (h : M.supports J u i j) :
    ∃ C ∈ M.columnClusters J v, j ∈ C := by
  obtain ⟨w, rfl⟩ := hu
  obtain ⟨k, _, hkj⟩ := (supports_append_iff M J w v i j).1 h
  obtain ⟨C, hC, _, hj⟩ := (marker_supports_iff_exists_cluster M hJ hv k j).1 hkj
  exact ⟨C, hC, hj⟩

private theorem matrixCellEntry_le_unrestricted {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (w : List (Fin b)) (i j : Fin d) :
    matrixEntryMass (restrictEdges M J) i w j ≤ matrixEntryMass M i w j := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
      simp only [matrixEntryMass]
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul
      · unfold matrixEdgeMass
        change (if i ∈ J ∧ k ∈ J then M.weight i a k else none).elim 0 _ ≤ _
        split <;> first | exact le_rfl | exact matrixEdgeMass_nonneg M i a k
      · exact ih k
      · exact matrixEntryMass_nonneg _ _ _ _
      · exact matrixEdgeMass_nonneg _ _ _ _

/-- The matrix mass of a restricted cell is bounded by the first-return
mass times the largest suffix channel mass. -/
theorem matrixCellMassFactor {b d : ℕ} (M : WeightedEdges b d)
    {v u w : List (Fin b)} {J : Finset (Fin d)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (hu : v <:+ u) (R : ℝ) (hR : 0 ≤ R)
    (hsuf : ∀ C ∈ M.columnClusters J v, matrixChannelMass M J C w ≤ R) :
    matrixCoarseCellMass M (u ++ w) (some J) ≤ matrixMass M u * R := by
  let N := restrictEdges M J
  have hu' : u ≠ [] := by
    intro h
    have hl := hu.length_le
    rw [h, List.length_nil] at hl
    exact hv.1 (List.length_eq_zero_iff.mp (Nat.le_zero.mp hl))
  have hmass : matrixCoarseCellMass M (u ++ w) (some J) =
      matrixChannelMass M J Finset.univ (u ++ w) := by
    simp only [matrixCoarseCellMass, matrixChannelMass, matrixMass]
  rw [hmass, matrixChannelMass_append, matrixMass_eq_entrySum, Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  change (∑ i, matrixEntryMass N i u j) * _ ≤ _
  by_cases hpos : ∃ i, 0 < matrixEntryMass N i u j
  · obtain ⟨i, hi⟩ := hpos
    obtain ⟨C, hC, hj⟩ := exists_columnCluster_of_return_end M hJ hv hu
      ((matrixRestrictedEntry_pos_iff M J u hu' i j).1 hi)
    have hw : matrixMassFrom N j w ≤ matrixChannelMass M J C w :=
      Finset.single_le_sum (fun k _ => matrixMassFrom_nonneg N k w) hj
    exact mul_le_mul (Finset.sum_le_sum fun i _ => matrixCellEntry_le_unrestricted M J u i j)
      (hw.trans (hsuf C hC)) (matrixMassFrom_nonneg N j w)
      (Finset.sum_nonneg fun i _ => matrixEntryMass_nonneg M u i j)
  · have hzero : (∑ i, matrixEntryMass N i u j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact le_antisymm (le_of_not_gt fun hp => hpos ⟨i, hp⟩) (matrixEntryMass_nonneg _ _ _ _)
    rw [hzero, zero_mul]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => matrixEntryMass_nonneg M u i j) hR

/-- The first-return decomposition also bounds the max-product mass. -/
theorem tropicalCellMassFactor {b d : ℕ} (M : WeightedEdges b d)
    {v u w : List (Fin b)} {J : Finset (Fin d)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (hu : v <:+ u) (R : ℝ) (hR : 0 ≤ R)
    (hsuf : ∀ C ∈ M.columnClusters J v, tropicalChannelMass M J C w ≤ R) :
    tropicalCoarseCellMass M (u ++ w) (some J) ≤ M.tropicalWordMass u * R := by
  change tropicalBoundaryMass M J (fun _ => True) (fun _ => True) (u ++ w) ≤ _
  apply tropicalBoundaryMass_append_le M J _ _ u w (mul_nonneg (M.tropicalWordMass_nonneg u) hR)
  intro j
  let L := tropicalBoundaryMass M J (fun _ => True) (· = j) u
  change L * _ ≤ _
  have hL : 0 ≤ L := tropicalFilteredMass_nonneg M u _
  by_cases hpos : 0 < L
  · obtain ⟨i, j', _, hj', hij⟩ :=
      (tropicalBoundaryMass_pos_iff M J (fun _ => True) (· = j) u).1 hpos
    have hij' : M.supports J u i j := hj' ▸ hij
    obtain ⟨C, hC, hj⟩ := exists_columnCluster_of_return_end M hJ hv hu hij'
    have hleft : L ≤ M.tropicalWordMass u := by
      apply tropicalFilteredMass_le M u _ (M.tropicalWordMass_nonneg u)
      intro q hq _
      exact M.tropicalRunMass_le_wordMass u q hq
    have hright : tropicalBoundaryMass M J (· = j) (fun _ => True) w ≤
        tropicalChannelMass M J C w := by
      apply tropicalFilteredMass_le M w _ (tropicalFilteredMass_nonneg M w _)
      intro q hq hq'
      exact run_le_tropicalFilteredMass M w _ q hq ⟨hq'.1.symm ▸ hj, hq'.2.2⟩
    exact mul_le_mul hleft (hright.trans (hsuf C hC))
      (tropicalFilteredMass_nonneg M w _) (M.tropicalWordMass_nonneg u)
  · rw [le_antisymm (le_of_not_gt hpos) hL, zero_mul]
    exact mul_nonneg (M.tropicalWordMass_nonneg u) hR

private theorem completeCell_two_rpow_logBits {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ logBits x = x := by
  unfold logBits
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_log hx]

/-- The energy of a marker-terminated prefix and a common bound on
suffix channel energies bound each complete-component cell mass. -/
theorem completeCellMass_le_returnClusterEnergy {b d : ℕ} (M : WeightedEdges b d)
    (hM : M.Complete) (mode : EnergyAggregation)
    {v u : List (Fin b)} {J : Finset (Fin d)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (hu : v <:+ u) (Y : List (ReturnLetter v))
    (hw : (Y.map Subtype.val).flatten ≠ []) (E : ℝ)
    (hE : ∀ C ∈ M.columnClusters J v, returnClusterEnergy M mode J C Y ≤ E) :
    (match mode with
      | .matrixProduct => matrixCoarseCellMass M (u ++ (Y.map Subtype.val).flatten) (some J)
      | .tropical => tropicalCoarseCellMass M (u ++ (Y.map Subtype.val).flatten) (some J)) ≤
      (2 : ℝ) ^ (M.energy mode u + E) := by
  let w := (Y.map Subtype.val).flatten
  have hu' : u ≠ [] := by
    intro h
    have hl := hu.length_le
    rw [h, List.length_nil] at hl
    exact hv.1 (List.length_eq_zero_iff.mp (Nat.le_zero.mp hl))
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hpos : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos (by norm_num) _
  cases mode with
  | matrixProduct =>
      rw [← matrixMass_eq_energyExponential M hM u hu']
      apply matrixCellMassFactor M hJ hv hu ((2 : ℝ) ^ E) hpos.le
      intro C hC
      by_cases hm : 0 < matrixChannelMass M J C w
      · have h := hE C hC
        change (if w = [] then 0 else _) ≤ E at h
        rw [ite_eq_right hw, matrixRunSize_eq_logChannelMass M J C w hw] at h
        rw [← completeCell_two_rpow_logBits hm]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      · exact (le_of_not_gt hm).trans hpos.le
  | tropical =>
      rw [← M.tropicalWordMass_eq_energy hM]
      apply tropicalCellMassFactor M hJ hv hu ((2 : ℝ) ^ E) hpos.le
      intro C hC
      by_cases hm : 0 < tropicalChannelMass M J C w
      · have h := hE C hC
        change (if w = [] then 0 else _) ≤ E at h
        let C' : ↥(M.columnClusters J v) := ⟨C, hC⟩
        have hY : ∀ y ∈ Y.map Subtype.val, FirstReturnWord v y := by
          intro y hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          exact z.property
        have hr := returnOrbit_permitted_run M hJ hv C' (Y.map Subtype.val) hY
          (returnOrbit_self_mem M hJ hv C')
        rw [ite_eq_right hw, tropicalRunSize_eq_logChannelMass M J C w hr] at h
        rw [← completeCell_two_rpow_logBits hm]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      · exact (le_of_not_gt hm).trans hpos.le

/-- Energy from one cluster is bounded by the unrestricted energy on
the same return concatenation. -/
theorem returnClusterEnergy_le_energy {b d : ℕ} (M : WeightedEdges b d)
    (mode : EnergyAggregation) {v : List (Fin b)} {J : Finset (Fin d)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v)
    (C : ↥(M.columnClusters J v)) (Y : List (ReturnLetter v)) :
    returnClusterEnergy M mode J C.val Y ≤ M.energy mode (Y.map Subtype.val).flatten := by
  let w := (Y.map Subtype.val).flatten
  have hY : ∀ y ∈ Y.map Subtype.val, FirstReturnWord v y := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
    exact z.property
  have hr := returnOrbit_permitted_run M hJ hv C (Y.map Subtype.val) hY
    (returnOrbit_self_mem M hJ hv C)
  have hle := runSize_le_of_imp M mode w
    (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J) (fun _ => True) hr (fun _ _ => trivial)
  change (if w = [] then 0 else _) ≤ M.energy mode w
  by_cases hw : w = []
  · simp [hw, WeightedEdges.energy]
  · have he : M.energy mode w = M.runSize mode w (fun _ => True) := by
      cases hew : w with
      | nil => exact (hw hew).elim
      | cons a t => rfl
    rw [ite_eq_right hw, he]
    exact hle


end Agafonov.Algthermo.Energy
