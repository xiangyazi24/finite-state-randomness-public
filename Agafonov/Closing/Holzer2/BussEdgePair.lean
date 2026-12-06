module
public import Agafonov.Closing.Holzer2.BussEdgeProgram
@[expose] public section

/-!
# Observe and compare one Buss coordinate pair

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Two marked reads reuse the index and mirrors. The digit comparison
then scans the original coordinate fields together.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private abbrev pairPlacement (k : ℕ) := bussCanonicalEdgePlacement k

private theorem pairPositionInjective {k : ℕ} {s t : Fin 2} {i j : Fin k}
    (h : (pairPlacement k).position s i = (pairPlacement k).position t j) : s = t ∧ i = j := by
  have hv := congrArg Fin.val h
  change 9 + s.val * k + i.val = 9 + t.val * k + j.val at hv
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · by_contra hne
    fin_cases s <;> fin_cases t <;> simp at hne hv <;> omega
  · apply Fin.ext
    fin_cases s <;> fin_cases t <;> simp at hv <;> omega

private theorem pairPositionNeRuler {k : ℕ} (side : Fin 2) (i : Fin k) :
    (pairPlacement k).position side i ≠ (pairPlacement k).savedRuler := by
  intro h
  have hv := congrArg Fin.val h
  change 9 + side.val * k + i.val = 9 + 2 * k at hv
  have hi := i.isLt
  fin_cases side <;> simp at hv <;> omega

private theorem pairCopyNeRuler (k : ℕ) :
    (pairPlacement k).copyMirror ≠ (pairPlacement k).savedRuler := by
  intro h
  have hv := congrArg Fin.val h
  change 10 + 2 * k = 9 + 2 * k at hv
  omega

private theorem pairRulerOutside {k : ℕ} (side : Fin 2) (i : Fin k) :
    ¬ ∃ a, (pairPlacement k).probeMap side i a = (pairPlacement k).savedRuler := by
  rintro ⟨a, h⟩
  have hv := congrArg Fin.val h
  fin_cases a
  · change 0 % (11 + 2 * k + 2) = 9 + 2 * k at hv
    rw [Nat.zero_mod] at hv
    omega
  · change 1 % (11 + 2 * k + 2) = 9 + 2 * k at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < 11 + 2 * k + 2)] at hv
    omega
  · change 2 % (11 + 2 * k + 2) = 9 + 2 * k at hv
    rw [Nat.mod_eq_of_lt (by omega : 2 < 11 + 2 * k + 2)] at hv
    omega
  · exact pairCopyNeRuler k h
  · exact pairPositionNeRuler side i h
  · change 11 + 2 * k = 9 + 2 * k at hv
    omega

private theorem pairPositionOutside {k : ℕ} (side other : Fin 2) (i j : Fin k)
    (hne : other ≠ side ∨ j ≠ i) :
    ¬ ∃ a, (pairPlacement k).probeMap side i a = (pairPlacement k).position other j := by
  rintro ⟨a, h⟩
  have hv := congrArg Fin.val h
  fin_cases a
  · change 0 % (11 + 2 * k + 2) = 9 + other.val * k + j.val at hv
    rw [Nat.zero_mod] at hv
    omega
  · change 1 % (11 + 2 * k + 2) = 9 + other.val * k + j.val at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < 11 + 2 * k + 2)] at hv
    omega
  · change 2 % (11 + 2 * k + 2) = 9 + other.val * k + j.val at hv
    rw [Nat.mod_eq_of_lt (by omega : 2 < 11 + 2 * k + 2)] at hv
    omega
  · change 10 + 2 * k = 9 + other.val * k + j.val at hv
    have hj := j.isLt
    fin_cases other <;> simp at hv <;> omega
  · obtain ⟨hs, hi⟩ := pairPositionInjective h
    exact hne.elim (fun hn => hn hs.symm) (fun hn => hn hi.symm)
  · change 11 + 2 * k = 9 + other.val * k + j.val at hv
    have hj := j.isLt
    fin_cases other <;> simp at hv <;> omega

private theorem pairRulerNonzero (k : ℕ) : (pairPlacement k).savedRuler ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 9 + 2 * k = 0 at hv
  omega

private theorem pairCopyNonzero (k : ℕ) : (pairPlacement k).copyMirror ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 10 + 2 * k = 0 at hv
  omega

private theorem pairQueryNonzero (k : ℕ) : (pairPlacement k).queryMirror ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 11 + 2 * k = 0 at hv
  omega

private theorem pairPositionNonzero {k : ℕ} (s : Fin 2) (i : Fin k) :
    (pairPlacement k).position s i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 9 + s.val * k + i.val = 0 at hv
  omega

private theorem pairCopyNePosition {k : ℕ} (s : Fin 2) (i : Fin k) :
    (pairPlacement k).copyMirror ≠ (pairPlacement k).position s i := by
  intro h
  have hv := congrArg Fin.val h
  change 10 + 2 * k = 9 + s.val * k + i.val at hv
  have hi := i.isLt
  fin_cases s <;> simp at hv <;> omega

private theorem pairQueryNePosition {k : ℕ} (s : Fin 2) (i : Fin k) :
    (pairPlacement k).queryMirror ≠ (pairPlacement k).position s i := by
  intro h
  have hv := congrArg Fin.val h
  change 11 + 2 * k = 9 + s.val * k + i.val at hv
  have hi := i.isLt
  fin_cases s <;> simp at hv <;> omega

/-- Zipping coordinates of equal width retains both coordinate words. -/
theorem bussEdgePair_zip {xs ys : List Bool} (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs ∧ (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length = ys.length := by simpa only [List.length_cons, Nat.succ.injEq] using h
      obtain ⟨hx, hy⟩ := ih (ys := ys) hl
      change x :: (xs.zip ys).map Prod.fst = x :: xs ∧ y :: (xs.zip ys).map Prod.snd = y :: ys
      rw [hx, hy]
      exact ⟨rfl, rfl⟩

/-- Run both coordinate observations and one paired comparison. The scanned
coordinates return to their first blanks and the work heads can be reused. -/
theorem bussCanonicalEdgePair_run {k q : ℕ} (i : Fin k) (w left right : List Bool)
    (e time : ℕ) (candidate : Option Bool)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 (11 + 2 * k))
    (hleft : left.length = e + 2) (hright : right.length = e + 2)
    (hleftHead : before.heads ((bussCanonicalEdgePlacement k).position 0 i) = e + 2)
    (hrightHead : before.heads ((bussCanonicalEdgePlacement k).position 1 i) = e + 2)
    (hleftCells : before.cells ((bussCanonicalEdgePlacement k).position 0 i) = fun p => left[p]?.map Sum.inl)
    (hrightCells : before.cells ((bussCanonicalEdgePlacement k).position 1 i) = fun p => right[p]?.map Sum.inl)
    (hrulerHead : before.heads (bussCanonicalEdgePlacement k).savedRuler = e + 1)
    (hrulerCells : before.cells (bussCanonicalEdgePlacement k).savedRuler = bussRulerIndexTape e)
    (hindex : before.heads 0 = 0)
    (hcopy : before.heads (bussCanonicalEdgePlacement k).copyMirror = 0)
    (hquery : before.heads (bussCanonicalEdgePlacement k).queryMirror = 0)
    (hcopyCells : before.cells (bussCanonicalEdgePlacement k).copyMirror = bussRulerMirrorTape)
    (hqueryCells : before.cells (bussCanonicalEdgePlacement k).queryMirror = bussRulerMirrorTape)
    (hblank : ∀ p ≥ e + 2, before.cells 0 p = none) :
    let T := bussCanonicalEdgePlacement k
    let pairs := left.zip right
    let data₁ := bussEdgeSetProbe (bussEdgeSetOne before.data 0 i (decide (bussLowValue left = 1))) 0 i
      (Agafonov.Closing.Holzer.markedQuery w (bussLowValue left))
    let data₂ := bussEdgeSetProbe (bussEdgeSetOne data₁ 1 i (decide (bussLowValue right = 1))) 1 i
      (Agafonov.Closing.Holzer.markedQuery w (bussLowValue right))
    ∃ steps after, steps ≤ 19 * e + 78 ∧
      BussStagesRun w candidate
        (bussEdgeObservePosition T 0 i ++ bussEdgeObservePosition T 1 i ++ [bussEdgeCompareStage T i])
        time before steps after ∧
      after.data = bussEdgeSetComparison data₂ i (pairs.foldl bussComparisonStep bussComparisonStart) ∧
      after.heads 0 = 0 ∧ after.heads T.copyMirror = 0 ∧ after.heads T.queryMirror = 0 ∧
      after.heads T.savedRuler = e + 1 ∧
      (∀ side j, after.heads (T.position side j) = before.heads (T.position side j)) ∧
      (∀ p ≥ e + 2, after.cells 0 p = none) ∧
      (∀ j, j ≠ 0 → after.cells j = before.cells j) := by
  let T := pairPlacement k
  let pairs := left.zip right
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hp (side : Fin 2) : T.probeMap side i 0 = 0 ∧ T.probeMap side i 3 = T.copyMirror ∧
      T.probeMap side i 4 = T.position side i ∧ T.probeMap side i 5 = T.queryMirror :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a, mid, ha, haRun, haData, haIndex, haCopy, haPos, haQuery, haBlank, haCells, haHeads⟩ :=
    bussEdgeObservePosition_run T 0 i w left e time candidate before hleft (hp 0).1 (hp 0).2.1
      (hp 0).2.2.1 (hp 0).2.2.2 (pairPositionNeRuler 0 i) (pairCopyNeRuler k)
      hrulerHead hrulerCells (hleftHead.trans hleft.symm) hleftCells
      hindex hcopy hquery hcopyCells hqueryCells (by simpa only [hleft] using hblank)
  obtain ⟨b, endProbe, hb, hbRun, hbData, hbIndex, hbCopy, hbPos, hbQuery, hbBlank, hbCells, hbHeads⟩ :=
    bussEdgeObservePosition_run T 1 i w right e (time + a) candidate mid hright (hp 1).1 (hp 1).2.1
      (hp 1).2.2.1 (hp 1).2.2.2 (pairPositionNeRuler 1 i) (pairCopyNeRuler k)
      ((haHeads _ (pairRulerOutside 0 i)).trans hrulerHead)
      ((haCells _ (pairRulerNonzero k)).trans hrulerCells)
      ((haHeads _ (pairPositionOutside 0 1 i i (Or.inl (Ne.symm h01)))).trans (hrightHead.trans hright.symm))
      ((haCells _ (pairPositionNonzero 1 i)).trans hrightCells)
      haIndex haCopy haQuery ((haCells _ (pairCopyNonzero k)).trans hcopyCells)
      ((haCells _ (pairQueryNonzero k)).trans hqueryCells) (by simpa only [hleft, hright] using haBlank)
  obtain ⟨hfst, hsnd⟩ := bussEdgePair_zip (hleft.trans hright.symm)
  have hpairs : pairs.length = e + 2 := by
    have h := congrArg List.length hfst
    rw [List.length_map, hleft] at h
    exact h
  have hhead₀ : endProbe.heads (T.compareMap i 4) = 0 :=
    (hbHeads _ (pairPositionOutside 1 0 i i (Or.inl h01))).trans haPos
  have hc₄ : endProbe.cells (T.compareMap i 4) = fun p => pairs[p]?.map (fun a => Sum.inl a.1) := by
    change endProbe.cells (T.position 0 i) = _
    rw [hbCells _ (pairPositionNonzero 0 i), haCells _ (pairPositionNonzero 0 i), hleftCells, ← hfst]
    funext p
    rewrite [List.getElem?_map, Option.map_map]
    rfl
  have hc₅ : endProbe.cells (T.compareMap i 5) = fun p => pairs[p]?.map (fun a => Sum.inl a.2) := by
    change endProbe.cells (T.position 1 i) = _
    rw [hbCells _ (pairPositionNonzero 1 i), haCells _ (pairPositionNonzero 1 i), hrightCells, ← hsnd]
    funext p
    rewrite [List.getElem?_map, Option.map_map]
    rfl
  obtain ⟨after, hcRun, hcData, hcLeft, hcRight, hcHeads, hcCells⟩ :=
    bussEdgeCompareStage_run T i w (time + (a + b)) candidate pairs endProbe hhead₀ hbPos hc₄ hc₅
  change ∀ j, j ≠ T.position 0 i → j ≠ T.position 1 i →
    after.heads j = endProbe.heads j at hcHeads
  change after.heads (T.position 0 i) = pairs.length at hcLeft
  change after.heads (T.position 1 i) = pairs.length at hcRight
  refine ⟨a + b + (pairs.length + 2), after, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hab := haRun.append hbRun
    have habc := hab.append hcRun
    simpa only [List.append_assoc] using habc
  · rw [hcData, hbData, haData]
  · exact (hcHeads _ (Ne.symm (pairPositionNonzero 0 i)) (Ne.symm (pairPositionNonzero 1 i))).trans hbIndex
  · exact (hcHeads _ (pairCopyNePosition 0 i) (pairCopyNePosition 1 i)).trans hbCopy
  · exact (hcHeads _ (pairQueryNePosition 0 i) (pairQueryNePosition 1 i)).trans hbQuery
  · exact (hcHeads _ (Ne.symm (pairPositionNeRuler 0 i)) (Ne.symm (pairPositionNeRuler 1 i))).trans
      ((hbHeads _ (pairRulerOutside 1 i)).trans ((haHeads _ (pairRulerOutside 0 i)).trans hrulerHead))
  · intro side j
    by_cases he : j = i
    · subst j
      fin_cases side
      · exact hcLeft.trans (hpairs.trans hleftHead.symm)
      · exact hcRight.trans (hpairs.trans hrightHead.symm)
    · have hn₀ : T.position side j ≠ T.position 0 i := fun h => he (pairPositionInjective h).2
      have hn₁ : T.position side j ≠ T.position 1 i := fun h => he (pairPositionInjective h).2
      exact (hcHeads _ hn₀ hn₁).trans
        ((hbHeads _ (pairPositionOutside 1 side i j (Or.inr he))).trans
          (haHeads _ (pairPositionOutside 0 side i j (Or.inr he))))
  · rw [hcCells]
    simpa only [hright] using hbBlank
  · intro j hj
    rw [hcCells, hbCells _ hj, haCells _ hj]


end

end Agafonov.Closing.Holzer2
