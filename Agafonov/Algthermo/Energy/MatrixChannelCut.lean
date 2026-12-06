module
public import Agafonov.Algthermo.Energy.ChannelMass
public import Agafonov.Algthermo.Energy.BooleanStructure
@[expose] public section

/-!
# Matrix-product cuts on return channels

The marker-column comparison in §4 of *Partition functions of finite-state
energies and loss of normality* gives a uniform logarithmic error for
cutting a matrix-product channel at a return boundary.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

variable {b d : ℕ} (M : WeightedEdges b d)

private theorem matrixColumnCluster_subset {J C : Finset (Fin d)} {v : List (Fin b)}
    (hC : C ∈ M.columnClusters J v) : C ⊆ J := by
  classical
  unfold WeightedEdges.columnClusters at hC
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hC).2
  rw [← hi]
  exact Finset.filter_subset _ _

private theorem matrixChannelMass_nil (J C : Finset (Fin d)) :
    matrixChannelMass M J C [] = (C.card : ℝ) := by
  simp only [matrixChannelMass, matrixMassFrom, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem matrixRunSize_nil_eq_logChannelMass (J C : Finset (Fin d)) (hCJ : C ⊆ J) :
    M.runSize .matrixProduct [] (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J) =
      logBits (matrixChannelMass M J C []) := by
  classical
  let e : Fin d ↪ (Fin 1 → Fin d) := ⟨fun i _ => i, fun a b h => congrFun h 0⟩
  let L : Finset (Fin 1 → Fin d) :=
    Finset.univ.filter fun q => M.Legal [] q ∧ q 0 ∈ C ∧ ∀ t, q t ∈ J
  have hL : L = C.map e := by
    ext q
    constructor
    · intro hq
      have hqC : q 0 ∈ C := (Finset.mem_filter.mp hq).2.2.1
      refine Finset.mem_map.mpr ⟨q 0, hqC, ?_⟩
      funext t
      have ht : t = 0 := Fin.eq_zero t
      exact congrArg q ht.symm
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun t => Fin.elim0 t, hi, fun _ => hCJ hi⟩
  unfold WeightedEdges.runSize
  simp only [List.length_nil, Fin.sum_univ_zero, Real.rpow_zero]
  change logBits (∑ _q ∈ L, (1 : ℝ)) = _
  rw [hL, Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one, matrixChannelMass_nil]

private theorem matrixRunSize_eq_logClusterMass {J : Finset (Fin d)} {v : List (Fin b)}
    (C : ↥(M.columnClusters J v)) (w : List (Fin b)) :
    M.runSize .matrixProduct w (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J) =
      logBits (matrixChannelMass M J C.val w) := by
  cases w with
  | nil =>
    exact matrixRunSize_nil_eq_logChannelMass M J C.val (matrixColumnCluster_subset M C.property)
  | cons x w => exact matrixRunSize_eq_logChannelMass M J C.val (x :: w) (List.cons_ne_nil _ _)

private theorem matrixChannelMass_pos_of_permutation {J : Finset (Fin d)} {v w : List (Fin b)}
    {σ : Equiv.Perm ↥(M.columnClusters J v)} (hσ : IsReturnPermutation M J v w σ)
    (C : ↥(M.columnClusters J v)) : 0 < matrixChannelMass M J C.val w := by
  by_cases hw : w = []
  · rw [hw, matrixChannelMass_nil]
    exact Nat.cast_pos.mpr (columnCluster_nonempty M C.property).card_pos
  · obtain ⟨j, hj⟩ := columnCluster_nonempty M (σ C).property
    obtain ⟨i, hi, hij⟩ := (hσ C j).2 hj
    exact matrixChannelMass_pos_of_supports M J C.val w hw hi hij

private theorem matrixCut_logBits_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logBits x ≤ logBits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

private theorem matrixCut_logBits_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBits (x * y) = logBits x + logBits y := by
  unfold logBits
  rw [Real.log_mul hx.ne' hy.ne', add_div]

/-- Matrix-product channel energies have a uniform additive cut defect
whenever the two words induce the prescribed cluster permutations. -/
theorem exists_matrixRunSize_cut {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u w : List (Fin b))
      (σ τ : Equiv.Perm ↥(M.columnClusters J v)),
      IsReturnPermutation M J v (u ++ v) σ → IsReturnPermutation M J v w τ →
      ∀ C : ↥(M.columnClusters J v),
        let a := M.runSize .matrixProduct (u ++ v) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        let b := M.runSize .matrixProduct w (fun q => q 0 ∈ (σ C).val ∧ ∀ t, q t ∈ J)
        let c := M.runSize .matrixProduct ((u ++ v) ++ w) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        c ≤ a + b ∧ a + b ≤ c + K := by
  obtain ⟨R, hR, hcomp⟩ := matrixChannelColumn_marker_comparable M J v hv.1
  let S : ℝ := max 1 ((d : ℝ) * R)
  have hS : 1 ≤ S := le_max_left _ _
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hK : 0 ≤ logBits S :=
    div_nonneg (Real.log_nonneg hS) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  refine ⟨logBits S, hK, ?_⟩
  intro u w σ τ hσ hτ C
  have hu : u ++ v ≠ [] := fun h => hv.1 (List.append_eq_nil_iff.mp h).2
  have hcol : ∀ j ∈ (σ C).val, ∀ k ∈ (σ C).val,
      matrixChannelColumn M J C.val (u ++ v) j ≤ R * matrixChannelColumn M J C.val (u ++ v) k := by
    intro j hj k hk
    exact hcomp C.val u j k (fun i hij =>
      (marker_row_iff_mem_of_meets M hJ hv (σ C).property hj hij k).2 hk)
  obtain ⟨hupper, hlower⟩ :=
    matrixChannel_cut_of_columnComparison M J C.val (σ C).val (u ++ v) w hu R hR (hσ C) hcol
  let A := matrixChannelMass M J C.val (u ++ v)
  let B := matrixChannelMass M J (σ C).val w
  let Z := matrixChannelMass M J C.val ((u ++ v) ++ w)
  have hA : 0 < A := matrixChannelMass_pos_of_permutation M hσ C
  have hB : 0 < B := matrixChannelMass_pos_of_permutation M hτ (σ C)
  have hZ : 0 < Z := matrixChannelMass_pos_of_permutation M (returnPermutation_append M hσ hτ) C
  have hcardNat := Finset.card_le_card (Finset.subset_univ (σ C).val)
  have hcard : ((σ C).val.card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show (σ C).val.card ≤ d by simpa only [Finset.card_univ, Fintype.card_fin] using hcardNat)
  have hSZ : A * B ≤ S * Z := hlower.trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard hR.le).trans (le_max_right _ _)) hZ.le)
  have h₁ : logBits Z ≤ logBits A + logBits B := by
    rw [← matrixCut_logBits_mul hA hB]
    exact matrixCut_logBits_mono hZ hupper
  have h₂ : logBits A + logBits B ≤ logBits Z + logBits S := by
    rw [← matrixCut_logBits_mul hA hB, add_comm (logBits Z), ← matrixCut_logBits_mul hSpos hZ]
    exact matrixCut_logBits_mono (mul_pos hA hB) hSZ
  simpa only [matrixRunSize_eq_logClusterMass] using And.intro h₁ h₂

end Agafonov.Algthermo.Energy
