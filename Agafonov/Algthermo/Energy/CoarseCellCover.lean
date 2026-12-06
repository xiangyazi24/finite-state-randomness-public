module
public import Agafonov.Algthermo.Energy.ChannelMass
public import Agafonov.Algthermo.Energy.CompleteComponents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
@[expose] public section

/-!
# Coarse-cell cover of the matrix-product mass

In the orbit-rate argument of §4 of *Partition functions of finite-state
energies and loss of normality*, a cell without a component change has
an internal path in one complete component. Matrix multiplication
sums over the coarse boundary states. Dropping compatibility between
adjacent endpoints bounds the mass for a status assignment by a product.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

noncomputable section

private def coarsePathProduct {d n : ℕ} (E : Fin n → Fin d → Fin d → ℝ)
    (q : Fin (n + 1) → Fin d) : ℝ :=
  ∏ i, E i (q i.castSucc) (q i.succ)

private theorem coarsePathProduct_nonneg {d n : ℕ}
    (E : Fin n → Fin d → Fin d → ℝ) (hE : ∀ i p q, 0 ≤ E i p q)
    (q : Fin (n + 1) → Fin d) : 0 ≤ coarsePathProduct E q :=
  Finset.prod_nonneg fun i _ => hE i _ _

private theorem coarsePathProduct_cons {d n : ℕ} (E : Fin (n + 1) → Fin d → Fin d → ℝ)
    (p : Fin d) (q : Fin (n + 1) → Fin d) :
    coarsePathProduct E (Fin.cons p q) =
      E 0 p (q 0) * coarsePathProduct (fun i => E i.succ) q := by
  unfold coarsePathProduct
  exact Fin.prod_univ_succ _

private theorem matrixMassFrom_append_entry {b d : ℕ} (M : WeightedEdges b d)
    (p : Fin d) (u w : List (Fin b)) :
    matrixMassFrom M p (u ++ w) =
      ∑ q : Fin d, matrixEntryMass M p u q * matrixMassFrom M q w := by
  rw [matrixMassFrom_eq_entrySum M (u ++ w) p]
  simp_rw [matrixEntryMass_append]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.mul_sum, ← matrixMassFrom_eq_entrySum]

private theorem matrixMassFrom_eq_coarsePathSum {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) (p : Fin d) :
    matrixMassFrom M p cells.flatten = ∑ q : Fin cells.length → Fin d,
      coarsePathProduct (fun i p r => matrixEntryMass M p (cells.get i) r) (Fin.cons p q) := by
  induction cells generalizing p with
  | nil => simp [matrixMassFrom, coarsePathProduct]
  | cons u cells ih =>
    change matrixMassFrom M p (u ++ cells.flatten) = _
    rw [matrixMassFrom_append_entry]
    let e := Fin.consEquiv (fun _ : Fin (cells.length + 1) => Fin d)
    have he (q : Fin d × (Fin cells.length → Fin d)) : e q = Fin.cons q.1 q.2 := rfl
    let f (q : Fin (cells.length + 1) → Fin d) :=
      coarsePathProduct (fun i p r => matrixEntryMass M p ((u :: cells).get i) r) (Fin.cons p q)
    change _ = ∑ q, f q
    rw [← e.sum_comp f, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [f]
    rw [he, coarsePathProduct_cons]
    rfl

private theorem matrixMass_eq_coarsePathSum {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) :
    matrixMass M cells.flatten = ∑ q : Fin (cells.length + 1) → Fin d,
      coarsePathProduct (fun i p r => matrixEntryMass M p (cells.get i) r) q := by
  unfold matrixMass
  simp_rw [matrixMassFrom_eq_coarsePathSum]
  let E (i : Fin cells.length) (p q : Fin d) := matrixEntryMass M p (cells.get i) q
  calc
    _ = ∑ pq : Fin d × (Fin cells.length → Fin d), coarsePathProduct E (Fin.cons pq.1 pq.2) :=
      (Fintype.sum_prod_type' (fun p q => coarsePathProduct E (Fin.cons p q))).symm
    _ = _ := (Fin.consEquiv (fun _ : Fin (cells.length + 1) => Fin d)).sum_comp
      (fun q => coarsePathProduct E q)

private theorem coarsePathSum_le_product {d n : ℕ} (hn : 0 < n)
    (E : Fin n → Fin d → Fin d → ℝ) (hE : ∀ i p q, 0 ≤ E i p q) :
    (∑ q : Fin (n + 1) → Fin d, coarsePathProduct E q) ≤
      ∏ i, ∑ p : Fin d, ∑ q : Fin d, E i p q := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    let e : (Fin (n + 2) → Fin d) ↪ (Fin (n + 1) → Fin d × Fin d) :=
      ⟨fun q i => (q i.castSucc, q i.succ), by
        intro p q hpq
        funext i
        refine Fin.lastCases ?_ (fun t => ?_) i
        · exact congrArg Prod.snd (congrFun hpq (Fin.last n))
        · exact congrArg Prod.fst (congrFun hpq t)⟩
    let g (i : Fin (n + 1)) (pq : Fin d × Fin d) := E i pq.1 pq.2
    calc
      _ = ∑ a ∈ Finset.univ.map e, ∏ i, g i (a i) := by
        rw [Finset.sum_map]
        rfl
      _ ≤ ∑ a : Fin (n + 1) → Fin d × Fin d, ∏ i, g i (a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ =>
          Finset.prod_nonneg fun i _ => hE i (a i).1 (a i).2)
      _ = ∏ i, ∑ pq : Fin d × Fin d, g i pq := (Fintype.prod_sum g).symm
      _ = _ := by simp only [Fintype.sum_prod_type, g]

/-- The matrix mass assigned to a cell, either unrestricted or internal
to the component recorded in its status. -/
def matrixCoarseCellMass {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) : Option (Finset (Fin d)) → ℝ
  | none => matrixMass M w
  | some J => matrixMass (restrictEdges M J) w

/-- The endpoint-resolved entry corresponding to a cell status. -/
def matrixCoarseCellEntry {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p q : Fin d) : Option (Finset (Fin d)) → ℝ
  | none => matrixEntryMass M p w q
  | some J => matrixEntryMass (restrictEdges M J) p w q

private theorem matrixCoarseCellEntry_nonneg {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p q : Fin d) (s : Option (Finset (Fin d))) :
    0 ≤ matrixCoarseCellEntry M w p q s := by
  cases s <;> exact matrixEntryMass_nonneg _ _ _ _

private theorem matrixCoarseCellMass_eq_sum {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (s : Option (Finset (Fin d))) :
    matrixCoarseCellMass M w s = ∑ p : Fin d, ∑ q : Fin d, matrixCoarseCellEntry M w p q s := by
  cases s <;> exact matrixMass_eq_entrySum _ _

/-- Allowed assignments use only complete components and at most
d minus one unrestricted cells. -/
def CoarseCellAssignment {b d n : ℕ} (M : WeightedEdges b d)
    (s : Fin n → Option (Finset (Fin d))) : Prop :=
  (∀ i J, s i = some J → M.CompleteComponent J) ∧
    (∑ i, if s i = none then (1 : ℕ) else 0) ≤ d - 1

private theorem restrictEdges_univ_eq {b d : ℕ} (M : WeightedEdges b d) :
    restrictEdges M Finset.univ = M := by
  cases M with
  | mk weight =>
    unfold restrictEdges
    congr
    funext i a j
    simp only [Finset.mem_univ, and_self, ite_true]

private theorem matrixEntry_pos_supports_univ {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) (p q : Fin d) (h : 0 < matrixEntryMass M p w q) :
    M.supports Finset.univ w p q := by
  by_cases hw : w = []
  · subst w
    have hpq : p = q := by
      by_contra hn
      simp only [matrixEntryMass, ite_eq_right hn, lt_irrefl] at h
    exact ⟨fun _ => p, fun i => Fin.elim0 i, fun _ => Finset.mem_univ _, rfl, hpq⟩
  · exact (matrixRestrictedEntry_pos_iff M Finset.univ w hw p q).1
      (by simpa only [restrictEdges_univ_eq] using h)

private theorem matrixEdge_restricted_le {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (p q : Fin d) (a : Fin b) :
    matrixEdgeMass (restrictEdges M J) p a q ≤ matrixEdgeMass M p a q := by
  unfold matrixEdgeMass
  change (if p ∈ J ∧ q ∈ J then M.weight p a q else none).elim 0 _ ≤ _
  split
  · exact le_rfl
  · exact matrixEdgeMass_nonneg M p a q

private theorem matrixEntry_restricted_le {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (w : List (Fin b)) (p q : Fin d) :
    matrixEntryMass (restrictEdges M J) p w q ≤ matrixEntryMass M p w q := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [matrixEntryMass]
    apply Finset.sum_le_sum
    intro r _
    exact mul_le_mul (matrixEdge_restricted_le M J p r a) (ih r)
      (matrixEntryMass_nonneg _ _ _ _) (matrixEdgeMass_nonneg _ _ _ _)

/-- Prescribing both endpoints in the same SCC retains every contributing
run and hence retains the entire matrix entry. -/
theorem matrixEntry_restricted_eq_of_class {b d : ℕ} (M : WeightedEdges b d)
    (s : Fin d) (w : List (Fin b)) (p q : Fin d)
    (hp : p ∈ M.tropicalClassStates s) (hq : q ∈ M.tropicalClassStates s) :
    matrixEntryMass (restrictEdges M (M.tropicalClassStates s)) p w q = matrixEntryMass M p w q := by
  let J := M.tropicalClassStates s
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [matrixEntryMass]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hx : 0 < matrixEdgeMass M p a r * matrixEntryMass M r w q
    · have hh := (mul_pos_iff.mp hx).resolve_right fun h =>
        (not_lt_of_ge (matrixEdgeMass_nonneg M p a r)) h.1
      have hpr : M.tropicalReaches p r := by
        apply M.tropicalReaches_edge p r a
        cases he : M.weight p a r with
        | none => simp [matrixEdgeMass, he] at hh
        | some _ => rfl
      have hrq := (exists_supports_univ_iff_tropicalReaches M r q).1
        ⟨w, matrixEntry_pos_supports_univ M w r q hh.2⟩
      have hr : r ∈ J := (M.mem_tropicalClassStates s r).2
        ⟨M.tropicalReaches_trans ((M.mem_tropicalClassStates s p).1 hp).1 hpr,
          M.tropicalReaches_trans hrq ((M.mem_tropicalClassStates s q).1 hq).2⟩
      have he : matrixEdgeMass (restrictEdges M J) p a r = matrixEdgeMass M p a r := by
        unfold matrixEdgeMass
        change (if p ∈ J ∧ r ∈ J then M.weight p a r else none).elim 0 _ = _
        rw [ite_eq_left ⟨hp, hr⟩]
      rw [he, ih r hr]
    · have hz : matrixEdgeMass M p a r * matrixEntryMass M r w q = 0 :=
        le_antisymm (le_of_not_gt hx)
          (mul_nonneg (matrixEdgeMass_nonneg _ _ _ _) (matrixEntryMass_nonneg _ _ _ _))
      rw [hz]
      apply le_antisymm _ (mul_nonneg (matrixEdgeMass_nonneg _ _ _ _) (matrixEntryMass_nonneg _ _ _ _))
      exact (mul_le_mul (matrixEdge_restricted_le M J p r a)
        (matrixEntry_restricted_le M J w r q) (matrixEntryMass_nonneg _ _ _ _)
        (matrixEdgeMass_nonneg _ _ _ _)).trans_eq hz

private theorem coarseRankDrops_bound {n : ℕ} (r : Fin (n + 1) → ℕ)
    (hr : ∀ i : Fin n, r i.succ ≤ r i.castSucc) :
    (∑ i : Fin n, if r i.succ = r i.castSucc then (0 : ℕ) else 1) + r (Fin.last n) ≤ r 0 := by
  induction n with
  | zero =>
    have he : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [Fin.sum_univ_zero, Nat.zero_add, he]
  | succ n ih =>
    let s : Fin (n + 1) → ℕ := fun i => r i.succ
    have htail := ih s (fun i => hr i.succ)
    have hhead : (if s 0 = r 0 then (0 : ℕ) else 1) + s 0 ≤ r 0 := by
      have h := hr (0 : Fin (n + 1))
      change s 0 ≤ r 0 at h
      split <;> omega
    rw [Fin.sum_univ_succ]
    change ((if s 0 = r 0 then (0 : ℕ) else 1) +
      ∑ i : Fin n, if s i.succ = s i.castSucc then (0 : ℕ) else 1) +
        s (Fin.last n) ≤ r 0
    omega

/-- Every sequence of positive coarse entries has an allowed assignment
preserving every entry. A unit of rank is lost in each unrestricted cell. -/
theorem exists_coarseCellAssignment_of_positiveEntries {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) (q : Fin (cells.length + 1) → Fin d)
    (hpos : ∀ i : Fin cells.length,
      0 < matrixEntryMass M (q i.castSucc) (cells.get i) (q i.succ))
    (hforbid : ∀ i : Fin cells.length, ∀ p : Fin d,
      ¬ M.CompleteComponent (M.tropicalClassStates p) →
        ∀ x y, ¬ M.supports (M.tropicalClassStates p) (cells.get i) x y) :
    ∃ s : Fin cells.length → Option (Finset (Fin d)), CoarseCellAssignment M s ∧
      ∀ i, matrixCoarseCellEntry M (cells.get i) (q i.castSucc) (q i.succ) (s i) =
        matrixEntryMass M (q i.castSucc) (cells.get i) (q i.succ) := by
  let r (i : Fin (cells.length + 1)) := M.tropicalReachRank (q i)
  let s (i : Fin cells.length) : Option (Finset (Fin d)) :=
    if r i.succ = r i.castSucc then some (M.tropicalClassStates (q i.castSucc)) else none
  have hsupp (i : Fin cells.length) := matrixEntry_pos_supports_univ M (cells.get i)
    (q i.castSucc) (q i.succ) (hpos i)
  have hreach (i : Fin cells.length) :=
    (exists_supports_univ_iff_tropicalReaches M (q i.castSucc) (q i.succ)).1
      ⟨cells.get i, hsupp i⟩
  have hsame (i : Fin cells.length) (hi : r i.succ = r i.castSucc) :
      M.supports (M.tropicalClassStates (q i.castSucc)) (cells.get i) (q i.castSucc) (q i.succ) :=
    supports_tropicalClass_of_rank_eq M (hsupp i) hi.symm
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro i J hi
    by_cases he : r i.succ = r i.castSucc
    · have hJ : M.tropicalClassStates (q i.castSucc) = J := by
        simpa only [s, ite_eq_left he, Option.some.injEq] using hi
      rw [← hJ]
      by_contra hn
      exact hforbid i (q i.castSucc) hn _ _ (hsame i he)
    · simp only [s, ite_eq_right he, reduceCtorEq] at hi
  · have hcount : (∑ i, if s i = none then (1 : ℕ) else 0) =
        ∑ i : Fin cells.length, if r i.succ = r i.castSucc then (0 : ℕ) else 1 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases he : r i.succ = r i.castSucc
        · simp only [s, ite_eq_left he, reduceCtorEq, ite_false]
        · simp only [s, ite_eq_right he, ite_true]
    rw [hcount]
    have hbound := coarseRankDrops_bound r (fun i => M.tropicalReachRank_le (hreach i))
    have hpos' : 0 < r (Fin.last cells.length) :=
      reachabilityRank_pos M (q (Fin.last cells.length))
    have hle : r 0 ≤ d := M.tropicalReachRank_le_card (q 0)
    omega
  · intro i
    by_cases he : r i.succ = r i.castSucc
    · have hback : M.tropicalReaches (q i.succ) (q i.castSucc) := by
        by_contra hn
        exact (ne_of_lt (M.tropicalReachRank_lt (hreach i) hn)) he
      have hj : q i.succ ∈ M.tropicalClassStates (q i.castSucc) :=
        (M.mem_tropicalClassStates _ _).2 ⟨hreach i, hback⟩
      simpa only [s, ite_eq_left he, matrixCoarseCellEntry] using
        matrixEntry_restricted_eq_of_class M (q i.castSucc) (cells.get i) (q i.castSucc)
          (q i.succ) (M.tropicalClassStates_self _) hj
    · simp only [s, ite_eq_right he, matrixCoarseCellEntry]

/-- A finite family of assignments gives a matrix-mass cover whenever it
preserves each sequence of positive entries across the cell boundaries. -/
theorem matrixMass_le_coarseCellCover_of_coverage {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) (hcell : cells ≠ [])
    (A : Finset (Fin cells.length → Option (Finset (Fin d))))
    (hcover : ∀ q : Fin (cells.length + 1) → Fin d,
      (∀ i, 0 < matrixEntryMass M (q i.castSucc) (cells.get i) (q i.succ)) →
      ∃ s ∈ A, ∀ i,
        matrixCoarseCellEntry M (cells.get i) (q i.castSucc) (q i.succ) (s i) =
          matrixEntryMass M (q i.castSucc) (cells.get i) (q i.succ)) :
    matrixMass M cells.flatten ≤ ∑ s ∈ A, ∏ i, matrixCoarseCellMass M (cells.get i) (s i) := by
  let E (i : Fin cells.length) (p q : Fin d) := matrixEntryMass M p (cells.get i) q
  let F (s : Fin cells.length → Option (Finset (Fin d))) (i : Fin cells.length) (p q : Fin d) :=
    matrixCoarseCellEntry M (cells.get i) p q (s i)
  have hF s i p q : 0 ≤ F s i p q := matrixCoarseCellEntry_nonneg M (cells.get i) p q (s i)
  calc
    matrixMass M cells.flatten = ∑ q, coarsePathProduct E q := matrixMass_eq_coarsePathSum M cells
    _ ≤ ∑ q, ∑ s ∈ A, coarsePathProduct (F s) q := by
      apply Finset.sum_le_sum
      intro q _
      by_cases hq : 0 < coarsePathProduct E q
      · have hentries (i : Fin cells.length) : 0 < E i (q i.castSucc) (q i.succ) := by
          by_contra hn
          have hz := le_antisymm (le_of_not_gt hn)
            (matrixEntryMass_nonneg M (cells.get i) (q i.castSucc) (q i.succ))
          have hzero : coarsePathProduct E q = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
          exact hq.ne' hzero
        obtain ⟨s, hs, hentry⟩ := hcover q hentries
        have heq : coarsePathProduct E q = coarsePathProduct (F s) q := by
          apply Finset.prod_congr rfl
          intro i _
          exact (hentry i).symm
        rw [heq]
        exact Finset.single_le_sum
          (fun t _ => coarsePathProduct_nonneg (F t) (hF t) q) hs
      · exact (le_of_not_gt hq).trans
          (Finset.sum_nonneg fun s _ => coarsePathProduct_nonneg (F s) (hF s) q)
    _ = ∑ s ∈ A, ∑ q, coarsePathProduct (F s) q := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      simpa only [matrixCoarseCellMass_eq_sum, F] using
        coarsePathSum_le_product (List.length_pos_iff.mpr hcell) (F s) (hF s)

/-- A cover by complete components and at most d minus one unrestricted
cells bounds the full matrix-product mass. -/
theorem matrixMass_le_coarseCellCover {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) (hcell : cells ≠ [])
    (hforbid : ∀ i : Fin cells.length, ∀ p : Fin d,
      ¬ M.CompleteComponent (M.tropicalClassStates p) →
        ∀ x y, ¬ M.supports (M.tropicalClassStates p) (cells.get i) x y) :
    matrixMass M cells.flatten ≤
      ∑ s ∈ Finset.univ.filter (CoarseCellAssignment M),
        ∏ i, matrixCoarseCellMass M (cells.get i) (s i) := by
  apply matrixMass_le_coarseCellCover_of_coverage M cells hcell
  intro q hpos
  obtain ⟨s, hs, he⟩ := exists_coarseCellAssignment_of_positiveEntries M cells q hpos hforbid
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, he⟩

/-- Containing one common forbidden factor in every cell supplies the
incomplete-component exclusion required by the cover. -/
theorem matrixMass_le_coarseCellCover_of_forbiddenFactor {b d : ℕ} (M : WeightedEdges b d)
    (cells : List (List (Fin b))) (hcell : cells ≠ []) (bad : List (Fin b))
    (hbad : ∀ p : Fin d, ¬ M.CompleteComponent (M.tropicalClassStates p) →
      ∀ x y, ¬ M.supports (M.tropicalClassStates p) bad x y)
    (hfactors : ∀ i : Fin cells.length, ∃ u w, cells.get i = u ++ bad ++ w) :
    matrixMass M cells.flatten ≤
      ∑ s ∈ Finset.univ.filter (CoarseCellAssignment M),
        ∏ i, matrixCoarseCellMass M (cells.get i) (s i) := by
  apply matrixMass_le_coarseCellCover M cells hcell
  intro i p hp x y hxy
  obtain ⟨u, w, hw⟩ := hfactors i
  rw [hw] at hxy
  obtain ⟨k, hk, _⟩ := (supports_append_iff M _ (u ++ bad) w _ _).1 hxy
  obtain ⟨j, _, hj⟩ := (supports_append_iff M _ u bad _ _).1 hk
  exact hbad p hp j k hj

/-- The number of admissible assignments is bounded solely by the number
of states and the number of coarse cells. -/
theorem card_coarseCellAssignments_le {b d n : ℕ} (M : WeightedEdges b d) :
    ((Finset.univ : Finset (Fin n → Option (Finset (Fin d)))).filter
      (CoarseCellAssignment M)).card ≤ (1 + 2 ^ d) ^ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n → Option (Finset (Fin d))))
    (CoarseCellAssignment M)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_option,
    Fintype.card_finset, Fintype.card_fin, Nat.add_comm] using h

end
end Agafonov.Algthermo.Energy
