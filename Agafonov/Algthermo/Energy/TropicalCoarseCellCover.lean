module
public import Agafonov.Algthermo.Energy.CoarseCellCover
public import Agafonov.Algthermo.Energy.TropicalChannelCut
@[expose] public section

/-!
# Coarse-cell cover of the max-product mass

This extends the coarse-cell argument of Lemma Rates(c) to Remark T.

An optimal coarse boundary sequence has positive entries throughout.
The admissible assignment for the same matrix-product boundary sequence
gives a bound on its max-product weight by one product of cell masses.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

noncomputable section

variable {b d : ℕ} (M : WeightedEdges b d)

private abbrev tropicalCoarseEntry (w : List (Fin b)) (i j : Fin d) : ℝ :=
  tropicalBoundaryMass M Finset.univ (· = i) (· = j) w

/-- The max-product mass for a coarse cell with its specified status. -/
def tropicalCoarseCellMass (w : List (Fin b)) : Option (Finset (Fin d)) → ℝ
  | none => M.tropicalWordMass w
  | some J => tropicalBoundaryMass M J (fun _ => True) (fun _ => True) w

private theorem tropicalCoarseEntry_nonneg (w : List (Fin b)) (i j : Fin d) :
    0 ≤ tropicalCoarseEntry M w i j :=
  tropicalFilteredMass_nonneg M w _

private theorem tropicalCoarseEntry_pos_supports (w : List (Fin b)) (i j : Fin d)
    (h : 0 < tropicalCoarseEntry M w i j) : M.supports Finset.univ w i j := by
  obtain ⟨p,q,hi,hj,hs⟩ :=
    (tropicalBoundaryMass_pos_iff M Finset.univ (· = i) (· = j) w).1 h
  simpa only [hi,hj] using hs

private theorem tropicalCoarseEntry_nil_le (i j : Fin d) :
    tropicalCoarseEntry M [] i j ≤ 1 := by
  apply tropicalFilteredMass_le M [] _ zero_le_one
  intro q _ _
  simp only [WeightedEdges.tropicalRunWeight, List.length_nil, Fin.sum_univ_zero, Real.rpow_zero, le_refl]

private theorem exists_tropicalCoarsePath (cells : List (List (Fin b))) (i j : Fin d)
    (hpos : 0 < tropicalCoarseEntry M cells.flatten i j) :
    ∃ q : Fin (cells.length + 1) → Fin d, q 0 = i ∧ q (Fin.last cells.length) = j ∧
      (∀ k : Fin cells.length, 0 < tropicalCoarseEntry M (cells.get k) (q k.castSucc) (q k.succ)) ∧
      tropicalCoarseEntry M cells.flatten i j ≤
        ∏ k, tropicalCoarseEntry M (cells.get k) (q k.castSucc) (q k.succ) := by
  induction cells generalizing i with
  | nil =>
    obtain ⟨q, _, _, hi, hj⟩ := tropicalCoarseEntry_pos_supports M [] i j hpos
    refine ⟨fun _ => i, rfl, hi.symm.trans hj, fun k => Fin.elim0 k, ?_⟩
    simpa only [List.length_nil, List.flatten_nil, Fin.prod_univ_zero] using
      tropicalCoarseEntry_nil_le M i j
  | cons u cells ih =>
    let f (k : Fin d) := tropicalCoarseEntry M u i k * tropicalCoarseEntry M cells.flatten k j
    have hsplit : tropicalCoarseEntry M (u ++ cells.flatten) i j =
        sSup (insert 0 (Set.range f)) :=
      tropicalBoundaryMass_append M Finset.univ (· = i) (· = j) u cells.flatten
    have hmem : sSup (insert 0 (Set.range f)) ∈ insert 0 (Set.range f) :=
      Set.Nonempty.csSup_mem ⟨0, Set.mem_insert _ _⟩ ((Set.finite_range f).insert _)
    rw [← hsplit] at hmem
    rcases Set.mem_insert_iff.mp hmem with hzero | ⟨k, hk⟩
    · exact (hpos.ne' hzero).elim
    · have hprod : 0 < tropicalCoarseEntry M u i k * tropicalCoarseEntry M cells.flatten k j := by
        change 0 < f k
        rw [hk]
        exact hpos
      have hpos' := (mul_pos_iff.mp hprod).resolve_right fun h =>
        (not_lt_of_ge (tropicalCoarseEntry_nonneg M u i k)) h.1
      obtain ⟨r,hr0,hrend,hrpos,hrbound⟩ := ih k hpos'.2
      let q : Fin (cells.length + 2) → Fin d := Fin.cons i r
      have hq0 : q 0 = i := rfl
      have hqsucc (l : Fin (cells.length+1)) : q l.succ = r l := rfl
      refine ⟨q,hq0,?_,?_,?_⟩
      · change q (Fin.last cells.length).succ = j
        rw [hqsucc,hrend]
      · intro t
        refine Fin.cases ?_ (fun k' => ?_) t
        · change 0 < tropicalCoarseEntry M u (q 0) (q (0 : Fin (cells.length+1)).succ)
          rw [hq0,hqsucc,hr0]
          exact hpos'.1
        · change 0 < tropicalCoarseEntry M (cells.get k')
            (q k'.castSucc.succ) (q k'.succ.succ)
          rw [hqsucc,hqsucc]
          exact hrpos k'
      · let e (l : Fin (cells.length+1)) :=
          tropicalCoarseEntry M ((u :: cells).get l) (q l.castSucc) (q l.succ)
        change tropicalCoarseEntry M (u ++ cells.flatten) i j ≤ ∏ l, e l
        rw [← hk, Fin.prod_univ_succ e]
        change f k ≤ tropicalCoarseEntry M u (q 0) (q (0 : Fin (cells.length+1)).succ) *
          ∏ l : Fin cells.length, tropicalCoarseEntry M (cells.get l)
            (q l.castSucc.succ) (q l.succ.succ)
        simp only [hq0,hqsucc,hr0,f]
        exact mul_le_mul_of_nonneg_left hrbound hpos'.1.le

private theorem tropicalCellEntry_le_of_matrixEntry_eq (w : List (Fin b)) (i j : Fin d)
    (s : Option (Finset (Fin d))) (hs : ∀ J, s = some J → M.CompleteComponent J)
    (hpos : 0 < matrixEntryMass M i w j)
    (he : matrixCoarseCellEntry M w i j s = matrixEntryMass M i w j) :
    tropicalCoarseEntry M w i j ≤ tropicalCoarseCellMass M w s := by
  cases s with
  | none =>
    apply tropicalFilteredMass_le M w _ (M.tropicalWordMass_nonneg w)
    intro q hq _
    exact M.tropicalRunMass_le_wordMass w q hq
  | some J =>
    have hJ := hs J rfl
    by_cases hw : w = []
    · subst w
      apply (tropicalCoarseEntry_nil_le M i j).trans
      obtain ⟨p, q, r, hr, hrs, _, _⟩ := hJ.2 []
      have hwt : (2 : ℝ) ^ M.tropicalRunWeight [] r = 1 := by
        simp only [WeightedEdges.tropicalRunWeight, List.length_nil, Fin.sum_univ_zero, Real.rpow_zero]
      rw [← hwt]
      exact run_le_tropicalFilteredMass M [] _ r hr ⟨trivial, trivial, hrs⟩
    · have hentry : 0 < matrixEntryMass (restrictEdges M J) i w j := by
        change 0 < matrixCoarseCellEntry M w i j (some J)
        rwa [he]
      obtain ⟨r, _, hrs, hri, hrj⟩ := (matrixRestrictedEntry_pos_iff M J w hw i j).1 hentry
      have hi : i ∈ J := hri ▸ hrs 0
      have hj : j ∈ J := hrj ▸ hrs (Fin.last w.length)
      obtain ⟨⟨p, rfl⟩, _⟩ := (completeComponent_iff_tropicalClass M J).1 hJ
      apply tropicalFilteredMass_le M w _ (tropicalFilteredMass_nonneg M w _)
      intro q hq hq'
      have hstay := M.tropicalRun_inClass_of_endpoints p w q hq
        (hq'.1.symm ▸ hi) (hq'.2.1.symm ▸ hj)
      exact run_le_tropicalFilteredMass M w _ q hq ⟨trivial, trivial, hstay⟩

/-- A common forbidden factor in each cell lets a single admissible
product dominate the full max-product mass. -/
theorem tropicalWordMass_le_coarseCellCover_of_forbiddenFactor (hM : M.Complete)
    (cells : List (List (Fin b))) (bad : List (Fin b))
    (hbad : ∀ p : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates p) →
      ∀ x y, ¬ M.supports (M.tropicalClassStates p) bad x y)
    (hfactors : ∀ i : Fin cells.length, ∃ u w, cells.get i = u ++ bad ++ w) :
    ∃ s : Fin cells.length → Option (Finset (Fin d)), CoarseCellAssignment M s ∧
      M.tropicalWordMass cells.flatten ≤ ∏ i, tropicalCoarseCellMass M (cells.get i) (s i) := by
  obtain ⟨z, hz, hw⟩ := M.exists_tropicalMaximizer hM cells.flatten
  let i := z 0
  let j := z (Fin.last cells.flatten.length)
  have hbound : (2 : ℝ) ^ M.tropicalRunWeight cells.flatten z ≤
      tropicalCoarseEntry M cells.flatten i j :=
    run_le_tropicalFilteredMass M cells.flatten _ z hz ⟨rfl, rfl, fun _ => Finset.mem_univ _⟩
  have hpos : 0 < tropicalCoarseEntry M cells.flatten i j :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hbound
  obtain ⟨q, _, _, hqpos, hqbound⟩ := exists_tropicalCoarsePath M cells i j hpos
  have hqmatrix (k : Fin cells.length) :
      0 < matrixEntryMass M (q k.castSucc) (cells.get k) (q k.succ) := by
    obtain ⟨r, hr, _, hr0, hrend⟩ := tropicalCoarseEntry_pos_supports M (cells.get k)
      (q k.castSucc) (q k.succ) (hqpos k)
    simpa only [hr0, hrend] using matrixEntryMass_pos_of_legal M (cells.get k) r hr
  have hforbid (k : Fin cells.length) (p : Fin d) (hp : ¬ M.CompleteComponent (M.tropicalClassStates p))
      (x y : Fin d) : ¬ M.supports (M.tropicalClassStates p) (cells.get k) x y := by
    intro hxy
    obtain ⟨u, w, hw⟩ := hfactors k
    rw [hw] at hxy
    obtain ⟨l, hl, _⟩ := (supports_append_iff M _ (u ++ bad) w _ _).1 hxy
    obtain ⟨k', _, hk'⟩ := (supports_append_iff M _ u bad _ _).1 hl
    exact hbad p hp k' l hk'
  obtain ⟨s, hs, hsq⟩ := exists_coarseCellAssignment_of_positiveEntries M cells q hqmatrix hforbid
  refine ⟨s, hs, ?_⟩
  rw [M.tropicalWordMass_eq_energy hM, ← hw]
  apply hbound.trans (hqbound.trans ?_)
  apply Finset.prod_le_prod₀
  · intro k _
    exact (hqpos k).le
  · intro k _
    exact tropicalCellEntry_le_of_matrixEntry_eq M (cells.get k) (q k.castSucc) (q k.succ)
      (s k) (fun J hJ => hs.1 k J hJ) (hqmatrix k) (hsq k)

end
end Agafonov.Algthermo.Energy
