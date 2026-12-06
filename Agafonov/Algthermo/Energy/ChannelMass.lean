module
public import Agafonov.Algthermo.Energy.CommonMarker
public import Agafonov.Algthermo.AutomatonDimensionJump
@[expose] public section

/-!
# Masses of restricted matrix-product channels

The cut estimate in §4 of *Partition functions of finite-state energies and
loss of normality* uses entry masses on the graph restricted to one
component. Terminal columns originating in the same marker rectangle are
comparable by the ratio of positive marker entry masses.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

noncomputable section

private theorem matrixEntryMass_hasRun {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (i j : Fin d)
    (h : 0 < matrixEntryMass M i w j) :
    ∃ q, M.Legal w q ∧ q 0 = i ∧ q (Fin.last w.length) = j := by
  induction w generalizing i with
  | nil =>
      by_cases he : i = j
      · exact ⟨fun _ => i, fun t => Fin.elim0 t, rfl, he⟩
      · simp [matrixEntryMass, he] at h
  | cons a w ih =>
      obtain ⟨k, hk, ht⟩ := matrixEntryMass_positiveStep M i j a w h
      obtain ⟨q, hq, hq0, hqj⟩ := ih k ht
      have ha : (M.weight i a k).isSome = true := by
        cases he : M.weight i a k with
        | none => simp [matrixEdgeMass, he] at hk
        | some _ => rfl
      let p : Fin ((a :: w).length + 1) → Fin d := Fin.cons i q
      refine ⟨p, ?_, Fin.cons_zero _ _, ?_⟩
      · intro t
        refine Fin.cases ?_ (fun s => ?_) t
        · change (M.weight i a (q 0)).isSome = true
          rwa [hq0]
        · change (M.weight (q s.castSucc) (w.get s) (q s.succ)).isSome = true
          exact hq s
      · change q (Fin.last w.length) = j
        exact hqj

private theorem restrictedRun_last {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (w : List (Fin b)) (hw : w ≠ [])
    (q : Fin (w.length + 1) → Fin d) (hq : (restrictEdges M J).Legal w q) :
    q (Fin.last w.length) ∈ J := by
  have hn := List.length_pos_iff.mpr hw
  let i : Fin w.length := ⟨w.length - 1, by omega⟩
  have hi := hq i
  change (if q i.castSucc ∈ J ∧ q i.succ ∈ J then
    M.weight (q i.castSucc) (w.get i) (q i.succ) else none).isSome = true at hi
  split at hi
  next h =>
    have he : i.succ = Fin.last w.length := Fin.ext (by
      change w.length - 1 + 1 = w.length
      omega)
    exact he ▸ h.2
  next _ => cases hi

/-- On a nonempty word the positive entries of the restricted matrix are
exactly the internal path supports. -/
theorem matrixRestrictedEntry_pos_iff {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (w : List (Fin b)) (hw : w ≠ []) (i j : Fin d) :
    0 < matrixEntryMass (restrictEdges M J) i w j ↔ M.supports J w i j := by
  let N := restrictEdges M J
  constructor
  · intro h
    obtain ⟨q, hq, hqi, hqj⟩ := matrixEntryMass_hasRun N w i j h
    have hr := (restrictedRun_iff M J w q).mp
      ⟨hq, restrictedRun_last M J w hw q hq⟩
    exact ⟨q, hr.1, hr.2, hqi, hqj⟩
  · rintro ⟨q, hq, hstay, hqi, hqj⟩
    have hN := ((restrictedRun_iff M J w q).mpr ⟨hq, hstay⟩).1
    simpa only [hqi, hqj] using matrixEntryMass_pos_of_legal N w q hN

/-- Sum-product mass originating in a fixed cluster, with the final state
free and the internal states restricted to the component. -/
def matrixChannelMass {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) : ℝ :=
  ∑ i ∈ C, matrixMassFrom (restrictEdges M J) i w

private def runHeadEquiv (d n : ℕ) :
    (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) where
  toFun v := Fin.cons v.1 v.2
  invFun q := (q 0, fun i => q i.succ)
  left_inv v := by simp
  right_inv q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Taking the logarithm of the restricted sum recovers the channel
observable appearing in the frozen variance criterion. -/
theorem matrixRunSize_eq_logChannelMass {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) (hw : w ≠ []) :
    M.runSize .matrixProduct w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J) =
      logBits (matrixChannelMass M J C w) := by
  let N := restrictEdges M J
  unfold WeightedEdges.runSize
  apply congrArg logBits
  rw [Finset.sum_filter]
  symm
  change (∑ i ∈ C, matrixMassFrom N i w) = _
  have hsum : (∑ i ∈ C, matrixMassFrom N i w) =
      ∑ q : Fin (w.length + 1) → Fin d,
        if q 0 ∈ C then matrixTupleMass N w q else 0 := by
    rw [← (runHeadEquiv d w.length).sum_comp
      (fun q => if q 0 ∈ C then matrixTupleMass N w q else 0), Fintype.sum_prod_type]
    change _ = ∑ i : Fin d, ∑ q : Fin w.length → Fin d,
      if (Fin.cons (α := fun _ : Fin (w.length + 1) => Fin d) i q) 0 ∈ C then
        matrixTupleMass N w (Fin.cons i q) else 0
    simp only [Fin.cons_zero]
    rw [← Finset.sum_subset (Finset.subset_univ C)
      (fun i _ hi => Finset.sum_eq_zero fun q _ => ite_eq_right hi)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [ite_eq_left hi, matrixMassFrom_eq_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hN : N.Legal w q
  · have hr := (restrictedRun_iff M J w q).mp
      ⟨hN, restrictedRun_last M J w hw q hN⟩
    have hwgt (i : Fin w.length) :
        N.weight (q i.castSucc) (w.get i) (q i.succ) =
          M.weight (q i.castSucc) (w.get i) (q i.succ) := by
      change (if q i.castSucc ∈ J ∧ q i.succ ∈ J then
        M.weight (q i.castSucc) (w.get i) (q i.succ) else none) = _
      rw [ite_eq_left ⟨hr.2 _, hr.2 _⟩]
    rw [matrixTupleMass_eq N, ite_eq_left hN]
    simp_rw [hwgt]
    simp [hr.1, hr.2]
  · have hfail : ¬ (M.Legal w q ∧ (q 0 ∈ C ∧ ∀ t, q t ∈ J)) :=
      fun h => hN ((restrictedRun_iff M J w q).mpr ⟨h.1, h.2.2⟩).1
    simp [matrixTupleMass_eq N, hN, hfail]

/-- The contribution of paths from the starting cluster to a specified
terminal state. -/
def matrixChannelColumn {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) (j : Fin d) : ℝ :=
  ∑ i ∈ C, matrixEntryMass (restrictEdges M J) i w j

private theorem matrixChannelColumn_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) (j : Fin d) :
    0 ≤ matrixChannelColumn M J C w j :=
  Finset.sum_nonneg (fun i _ => matrixEntryMass_nonneg _ w i j)

/-- The channel column's support is the union of the corresponding
Boolean columns from the starting states. -/
theorem matrixChannelColumn_pos_iff {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) (hw : w ≠ []) (j : Fin d) :
    0 < matrixChannelColumn M J C w j ↔ ∃ i ∈ C, M.supports J w i j := by
  unfold matrixChannelColumn
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => matrixEntryMass_nonneg _ w i j)]
  exact exists_congr (fun i => and_congr_right (fun _ =>
    matrixRestrictedEntry_pos_iff M J w hw i j))

/-- Any internal run from the starting cluster gives positive total
channel mass. -/
theorem matrixChannelMass_pos_of_supports {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (w : List (Fin b)) (hw : w ≠ [])
    {i j : Fin d} (hi : i ∈ C) (h : M.supports J w i j) :
    0 < matrixChannelMass M J C w := by
  unfold matrixChannelMass
  simp_rw [matrixMassFrom_eq_entrySum]
  rw [Finset.sum_comm]
  have hj : 0 < matrixChannelColumn M J C w j :=
    (matrixChannelColumn_pos_iff M J C w hw j).mpr ⟨i, hi, h⟩
  exact hj.trans_le (Finset.single_le_sum
    (fun k _ => matrixChannelColumn_nonneg M J C w k) (Finset.mem_univ j))

/-- Matrix multiplication gives the column mass after appending a word. -/
theorem matrixChannelColumn_append {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (u v : List (Fin b)) (j : Fin d) :
    matrixChannelColumn M J C (u ++ v) j =
      ∑ k : Fin d, matrixChannelColumn M J C u k * matrixEntryMass (restrictEdges M J) k v j := by
  unfold matrixChannelColumn
  simp_rw [matrixEntryMass_append, Finset.sum_mul]
  exact Finset.sum_comm

/-- All active columns in one marker rectangle have comparable mass
after arbitrary words ending in that marker. -/
theorem matrixChannelColumn_marker_comparable {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (v : List (Fin b)) (hv : v ≠ []) :
    ∃ R : ℝ, 0 < R ∧ ∀ (C : Finset (Fin d)) (u : List (Fin b)) (j k : Fin d),
      (∀ i, M.supports J v i j → M.supports J v i k) →
      matrixChannelColumn M J C (u ++ v) j ≤ R * matrixChannelColumn M J C (u ++ v) k := by
  let B (i j : Fin d) := matrixEntryMass (restrictEdges M J) i v j
  let f (z : Fin d × Fin d × Fin d) := B z.1 z.2.1 / B z.1 z.2.2
  let R : ℝ := 1 + ∑ z, f z
  have hf (z : Fin d × Fin d × Fin d) : 0 ≤ f z :=
    div_nonneg (matrixEntryMass_nonneg _ _ _ _) (matrixEntryMass_nonneg _ _ _ _)
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun z _ => hf z))
  refine ⟨R, hR, ?_⟩
  intro C u j k hrow
  rw [matrixChannelColumn_append, matrixChannelColumn_append, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h : B i j ≤ R * B i k := by
    by_cases hpos : 0 < B i j
    · have hk : 0 < B i k := (matrixRestrictedEntry_pos_iff M J v hv i k).2
        (hrow i ((matrixRestrictedEntry_pos_iff M J v hv i j).1 hpos))
      apply (div_le_iff₀ hk).1
      exact (Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ (i,j,k))).trans
        (le_add_of_nonneg_left zero_le_one)
    · rw [le_antisymm (le_of_not_gt hpos) (matrixEntryMass_nonneg _ _ _ _)]
      exact mul_nonneg hR.le (matrixEntryMass_nonneg _ _ _ _)
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left h (matrixChannelColumn_nonneg M J C u i)

/-- A cut through a terminal column gives the exact matrix channel
composition formula. -/
theorem matrixChannelMass_append {b d : ℕ} (M : WeightedEdges b d)
    (J C : Finset (Fin d)) (u v : List (Fin b)) :
    matrixChannelMass M J C (u ++ v) =
      ∑ j : Fin d, matrixChannelColumn M J C u j * matrixMassFrom (restrictEdges M J) j v := by
  let B i w j := matrixEntryMass (restrictEdges M J) i w j
  let f (i j k : Fin d) := B i u j * B j v k
  calc
    _ = ∑ i ∈ C, ∑ k : Fin d, ∑ j : Fin d, f i j k := by
      simp only [matrixChannelMass, matrixMassFrom_eq_entrySum, matrixEntryMass_append, f, B]
    _ = ∑ i ∈ C, ∑ j : Fin d, ∑ k : Fin d, f i j k :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ j : Fin d, ∑ i ∈ C, ∑ k : Fin d, f i j k := Finset.sum_comm
    _ = _ := by
      simp only [matrixChannelColumn, matrixMassFrom_eq_entrySum, Finset.sum_mul, Finset.mul_sum, f, B]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- If the cut columns lie in one terminal rectangle and its positive
entries are comparable, concatenation multiplies the channel masses up
to the rectangle size and the entry comparison constant. -/
theorem matrixChannel_cut_of_columnComparison {b d : ℕ} (M : WeightedEdges b d)
    (J C D : Finset (Fin d)) (u v : List (Fin b)) (hu : u ≠ []) (R : ℝ)
    (_hR : 0 < R)
    (hD : ∀ j, (∃ i ∈ C, M.supports J u i j) ↔ j ∈ D)
    (hcomp : ∀ j ∈ D, ∀ k ∈ D,
      matrixChannelColumn M J C u j ≤ R * matrixChannelColumn M J C u k) :
    matrixChannelMass M J C (u ++ v) ≤
      matrixChannelMass M J C u * matrixChannelMass M J D v ∧
    matrixChannelMass M J C u * matrixChannelMass M J D v ≤
      ((D.card : ℝ) * R) * matrixChannelMass M J C (u ++ v) := by
  classical
  let f := matrixChannelColumn M J C u
  let g (j : Fin d) := matrixMassFrom (restrictEdges M J) j v
  have hf (j : Fin d) : 0 ≤ f j := matrixChannelColumn_nonneg M J C u j
  have hg (j : Fin d) : 0 ≤ g j := matrixMassFrom_nonneg _ j v
  have fzero (j : Fin d) (hj : j ∉ D) : f j = 0 :=
    le_antisymm (le_of_not_gt (fun h => hj ((hD j).mp
      ((matrixChannelColumn_pos_iff M J C u hu j).mp h)))) (hf j)
  have hm : matrixChannelMass M J C u = ∑ j ∈ D, f j := by
    unfold matrixChannelMass
    simp_rw [matrixMassFrom_eq_entrySum]
    rw [Finset.sum_comm]
    exact (Finset.sum_subset (Finset.subset_univ D) (fun j _ hj => fzero j hj)).symm
  have hp : matrixChannelMass M J C (u ++ v) = ∑ j ∈ D, f j * g j := by
    rw [matrixChannelMass_append]
    exact (Finset.sum_subset (Finset.subset_univ D)
      (fun j _ hj => by change f j * g j = 0; rw [fzero j hj, zero_mul])).symm
  rw [hp, hm]
  change (∑ j ∈ D, f j * g j) ≤ (∑ j ∈ D, f j) * (∑ j ∈ D, g j) ∧
    (∑ j ∈ D, f j) * (∑ j ∈ D, g j) ≤
      ((D.card : ℝ) * R) * (∑ j ∈ D, f j * g j)
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => hf k) hj) (hg j))
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hg j)
    calc
      (∑ k ∈ D, f k) ≤ ∑ _k ∈ D, R * f j :=
        Finset.sum_le_sum (fun k hk => hcomp k hk j hj)
      _ = ((D.card : ℝ) * R) * f j := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end
end Agafonov.Algthermo.Energy
