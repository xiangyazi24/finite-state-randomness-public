module
public import Agafonov.Algthermo.Energy.TropicalChannelMass
public import Agafonov.Algthermo.Energy.CommonMarker
public import Agafonov.Algthermo.Energy.BooleanStructure
@[expose] public section

/-!
# Max-product cuts on return channels

The return-channel cut in §5 of *Partition functions of finite-state
energies and loss of normality* follows from maximizing over the
state at the cut. The marker rectangles make terminal columns
comparable by a constant determined by the marker weights.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo
open scoped BigOperators Classical

noncomputable section

variable {b d : ℕ} (M : WeightedEdges b d)

/-- Max-product mass inside a component with both endpoints restricted. -/
def tropicalBoundaryMass (J : Finset (Fin d)) (A B : Fin d → Prop)
    (w : List (Fin b)) : ℝ :=
  tropicalFilteredMass M w
    (fun q => A (q 0) ∧ B (q (Fin.last w.length)) ∧ ∀ t, q t ∈ J)

/-- Max-product mass of the runs starting in the specified cluster. -/
def tropicalChannelMass (J C : Finset (Fin d)) (w : List (Fin b)) : ℝ :=
  tropicalFilteredMass M w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J)

private theorem tropicalChannelMass_eq_boundary (J C : Finset (Fin d)) (w : List (Fin b)) :
    tropicalChannelMass M J C w = tropicalBoundaryMass M J (· ∈ C) (fun _ => True) w := by
  unfold tropicalChannelMass tropicalBoundaryMass
  congr 1
  funext q
  simp only [true_and]

/-- Max-product mass of the runs reaching one terminal column. -/
def tropicalChannelColumn (J C : Finset (Fin d)) (w : List (Fin b)) (j : Fin d) : ℝ :=
  tropicalBoundaryMass M J (· ∈ C) (· = j) w

private theorem tropicalBoundaryMass_nonneg (J : Finset (Fin d)) (A B : Fin d → Prop)
    (w : List (Fin b)) : 0 ≤ tropicalBoundaryMass M J A B w :=
  tropicalFilteredMass_nonneg M w _

private theorem tropicalBoundaryMass_mono (J : Finset (Fin d)) (w : List (Fin b))
    {A B A' B' : Fin d → Prop} (hA : ∀ i, A i → A' i) (hB : ∀ j, B j → B' j) :
    tropicalBoundaryMass M J A B w ≤ tropicalBoundaryMass M J A' B' w := by
  apply tropicalFilteredMass_le M w _ (tropicalBoundaryMass_nonneg M J A' B' w)
  intro q hq hp
  exact run_le_tropicalFilteredMass M w _ q hq ⟨hA _ hp.1, hB _ hp.2.1, hp.2.2⟩

/-- Positive endpoint-restricted masses have exactly the Boolean support. -/
theorem tropicalBoundaryMass_pos_iff (J : Finset (Fin d)) (A B : Fin d → Prop)
    (w : List (Fin b)) :
    0 < tropicalBoundaryMass M J A B w ↔ ∃ i j, A i ∧ B j ∧ M.supports J w i j := by
  constructor
  · intro h
    obtain ⟨q, hq, ⟨hA, hB, hJ⟩, _⟩ := tropicalFilteredMass_attained M w _ h
    exact ⟨q 0, q (Fin.last w.length), hA, hB, q, hq, hJ, rfl, rfl⟩
  · rintro ⟨i, j, hi, hj, q, hq, hJ, hqi, hqj⟩
    exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le
      (run_le_tropicalFilteredMass M w _ q hq ⟨hqi.symm ▸ hi, hqj.symm ▸ hj, hJ⟩)

/-- A terminal column is positive exactly when some starting state reaches it. -/
theorem tropicalChannelColumn_pos_iff (J C : Finset (Fin d)) (w : List (Fin b))
    (j : Fin d) :
    0 < tropicalChannelColumn M J C w j ↔ ∃ i ∈ C, M.supports J w i j := by
  rw [tropicalChannelColumn, tropicalBoundaryMass_pos_iff]
  constructor
  · rintro ⟨i, _, hi, rfl, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, j, hi, rfl, h⟩

/-- A nonempty permitted family realizes the exact frozen tropical run size. -/
theorem tropicalRunSize_eq_logChannelMass (J C : Finset (Fin d)) (w : List (Fin b))
    (h : ∃ q, M.Legal w q ∧ q 0 ∈ C ∧ ∀ t, q t ∈ J) :
    M.runSize .tropical w (fun q => q 0 ∈ C ∧ ∀ t, q t ∈ J) =
      logBits (tropicalChannelMass M J C w) := by
  unfold tropicalChannelMass
  rw [tropicalFilteredMass_eq_exp_runSize M w _ h]
  unfold logBits
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  exact (mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').symm

private theorem tropicalRunWeight_restrict (J : Finset (Fin d)) (w : List (Fin b))
    (q : Fin (w.length + 1) → Fin d) (hs : ∀ t, q t ∈ J) :
    (restrictEdges M J).tropicalRunWeight w q = M.tropicalRunWeight w q := by
  classical
  unfold WeightedEdges.tropicalRunWeight
  apply Finset.sum_congr rfl
  intro i _
  change (if q i.castSucc ∈ J ∧ q i.succ ∈ J then
    M.weight (q i.castSucc) (w.get i) (q i.succ) else none).getD 0 = _
  rw [ite_eq_left ⟨hs _, hs _⟩]

private theorem tropicalRestricted_cut (J : Finset (Fin d)) (u w : List (Fin b))
    (z : Fin ((u ++ w).length + 1) → Fin d) (hz : M.Legal (u ++ w) z)
    (hs : ∀ t, z t ∈ J) :
    ∃ (p : Fin (u.length + 1) → Fin d) (q : Fin (w.length + 1) → Fin d),
      M.Legal u p ∧ M.Legal w q ∧ (∀ t, p t ∈ J) ∧ (∀ t, q t ∈ J) ∧
      p 0 = z 0 ∧ p (Fin.last u.length) = q 0 ∧
      q (Fin.last w.length) = z (Fin.last (u ++ w).length) ∧
      M.tropicalRunWeight (u ++ w) z = M.tropicalRunWeight u p + M.tropicalRunWeight w q := by
  let N := restrictEdges M J
  have hN : N.Legal (u ++ w) z := ((restrictedRun_iff M J (u ++ w) z).2 ⟨hz, hs⟩).1
  obtain ⟨p, q, hp, hq, hp0, hmeet, hqend, hw⟩ := N.tropicalRun_cut u w z hN
  have hq' := (restrictedRun_iff M J w q).1 ⟨hq, hqend ▸ hs _⟩
  have hp' := (restrictedRun_iff M J u p).1 ⟨hp, hmeet ▸ hq'.2 0⟩
  refine ⟨p, q, hp'.1, hq'.1, hp'.2, hq'.2, hp0, hmeet, hqend, ?_⟩
  simpa only [N, tropicalRunWeight_restrict M J (u ++ w) z hs,
    tropicalRunWeight_restrict M J u p hp'.2, tropicalRunWeight_restrict M J w q hq'.2] using hw

private theorem tropicalRestricted_join (J : Finset (Fin d)) (u w : List (Fin b))
    (p : Fin (u.length + 1) → Fin d) (q : Fin (w.length + 1) → Fin d)
    (hp : M.Legal u p) (hq : M.Legal w q) (hps : ∀ t, p t ∈ J) (hqs : ∀ t, q t ∈ J)
    (hmeet : p (Fin.last u.length) = q 0) :
    ∃ z : Fin ((u ++ w).length + 1) → Fin d, M.Legal (u ++ w) z ∧
      (∀ t, z t ∈ J) ∧ z 0 = p 0 ∧ z (Fin.last (u ++ w).length) = q (Fin.last w.length) ∧
      M.tropicalRunWeight (u ++ w) z = M.tropicalRunWeight u p + M.tropicalRunWeight w q := by
  let N := restrictEdges M J
  have hpN : N.Legal u p := ((restrictedRun_iff M J u p).2 ⟨hp, hps⟩).1
  have hqN : N.Legal w q := ((restrictedRun_iff M J w q).2 ⟨hq, hqs⟩).1
  obtain ⟨z, hz, hz0, hzend, hw⟩ := N.tropicalRun_join u w p q hpN hqN hmeet
  have hz' := (restrictedRun_iff M J (u ++ w) z).1 ⟨hz, hzend ▸ hqs _⟩
  refine ⟨z, hz'.1, hz'.2, hz0, hzend, ?_⟩
  simpa only [N, tropicalRunWeight_restrict M J (u ++ w) z hz'.2,
    tropicalRunWeight_restrict M J u p hps, tropicalRunWeight_restrict M J w q hqs] using hw

/-- Bounding the product at every intermediate state bounds the mass of
the concatenation. -/
theorem tropicalBoundaryMass_append_le (J : Finset (Fin d)) (A B : Fin d → Prop)
    (u w : List (Fin b)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ j, tropicalBoundaryMass M J A (· = j) u *
      tropicalBoundaryMass M J (· = j) B w ≤ K) :
    tropicalBoundaryMass M J A B (u ++ w) ≤ K := by
  apply tropicalFilteredMass_le M (u ++ w) _ hK
  intro z hz hz'
  obtain ⟨p, q, hp, hq, hps, hqs, hp0, hmeet, hqend, hw⟩ :=
    tropicalRestricted_cut M J u w z hz hz'.2.2
  have hleft : (2 : ℝ) ^ M.tropicalRunWeight u p ≤ tropicalBoundaryMass M J A (· = q 0) u :=
    run_le_tropicalFilteredMass M u _ p hp ⟨hp0.symm ▸ hz'.1, hmeet, hps⟩
  have hright : (2 : ℝ) ^ M.tropicalRunWeight w q ≤ tropicalBoundaryMass M J (· = q 0) B w :=
    run_le_tropicalFilteredMass M w _ q hq ⟨rfl, hqend.symm ▸ hz'.2.1, hqs⟩
  rw [hw, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul hleft hright (Real.rpow_nonneg (by norm_num) _)
    (tropicalBoundaryMass_nonneg M J A (· = q 0) u)).trans (h (q 0))

/-- Each product of masses with a shared intermediate state gives a lower
bound on concatenation. -/
theorem tropicalBoundaryMass_mul_le_append (J : Finset (Fin d)) (A B : Fin d → Prop)
    (u w : List (Fin b)) (j : Fin d) :
    tropicalBoundaryMass M J A (· = j) u * tropicalBoundaryMass M J (· = j) B w ≤
      tropicalBoundaryMass M J A B (u ++ w) := by
  by_cases hleft : 0 < tropicalBoundaryMass M J A (· = j) u
  · by_cases hright : 0 < tropicalBoundaryMass M J (· = j) B w
    · obtain ⟨p, hp, ⟨hA, hpj, hps⟩, hup⟩ := tropicalFilteredMass_attained M u _ hleft
      obtain ⟨q, hq, ⟨hqj, hB, hqs⟩, hwq⟩ := tropicalFilteredMass_attained M w _ hright
      obtain ⟨z, hz, hzs, hz0, hzend, hw⟩ :=
        tropicalRestricted_join M J u w p q hp hq hps hqs (hpj.trans hqj.symm)
      change tropicalBoundaryMass M J A (· = j) u = (2 : ℝ) ^ M.tropicalRunWeight u p at hup
      change tropicalBoundaryMass M J (· = j) B w = (2 : ℝ) ^ M.tropicalRunWeight w q at hwq
      rw [hup, hwq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← hw]
      exact run_le_tropicalFilteredMass M (u ++ w) _ z hz
        ⟨hz0.symm ▸ hA, hzend.symm ▸ hB, hzs⟩
    · have hzero := le_antisymm (le_of_not_gt hright)
        (tropicalBoundaryMass_nonneg M J (· = j) B w)
      rw [hzero, mul_zero]
      exact tropicalBoundaryMass_nonneg M J A B (u ++ w)
  · have hzero := le_antisymm (le_of_not_gt hleft)
      (tropicalBoundaryMass_nonneg M J A (· = j) u)
    rw [hzero, zero_mul]
    exact tropicalBoundaryMass_nonneg M J A B (u ++ w)

/-- The exact max-product cut, with zero included for an empty state space. -/
theorem tropicalBoundaryMass_append (J : Finset (Fin d)) (A B : Fin d → Prop)
    (u w : List (Fin b)) :
    tropicalBoundaryMass M J A B (u ++ w) = sSup (insert 0 (Set.range fun j =>
      tropicalBoundaryMass M J A (· = j) u * tropicalBoundaryMass M J (· = j) B w)) := by
  let f (j : Fin d) := tropicalBoundaryMass M J A (· = j) u *
    tropicalBoundaryMass M J (· = j) B w
  change _ = sSup (insert 0 (Set.range f))
  have hfin := (Set.finite_range f).insert (0 : ℝ)
  apply le_antisymm
  · exact tropicalBoundaryMass_append_le M J A B u w
      (le_csSup hfin.bddAbove (Set.mem_insert _ _)) (fun j =>
        le_csSup hfin.bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  · apply csSup_le ⟨0, Set.mem_insert _ _⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨j, rfl⟩
    · exact tropicalBoundaryMass_nonneg M J A B (u ++ w)
    · exact tropicalBoundaryMass_mul_le_append M J A B u w j

/-- Columns whose marker support contains one another have comparable
masses after every word ending in the marker. -/
theorem tropicalChannelColumn_marker_comparable (J : Finset (Fin d)) (v : List (Fin b)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (C : Finset (Fin d)) (u : List (Fin b)) (j k : Fin d),
      (∀ i, M.supports J v i j → M.supports J v i k) →
        tropicalChannelColumn M J C (u ++ v) j ≤ R * tropicalChannelColumn M J C (u ++ v) k := by
  let B (i j : Fin d) := tropicalBoundaryMass M J (· = i) (· = j) v
  let f (z : Fin d × Fin d × Fin d) := B z.1 z.2.1 / B z.1 z.2.2
  let R : ℝ := 1 + ∑ z, f z
  have hB (i j : Fin d) : 0 ≤ B i j := tropicalBoundaryMass_nonneg M J _ _ v
  have hBpos (i j : Fin d) : 0 < B i j ↔ M.supports J v i j := by
    change 0 < tropicalBoundaryMass M J (· = i) (· = j) v ↔ _
    rw [tropicalBoundaryMass_pos_iff]
    constructor
    · rintro ⟨_, _, rfl, rfl, h⟩
      exact h
    · intro h
      exact ⟨i, j, rfl, rfl, h⟩
  have hf (z : Fin d × Fin d × Fin d) : 0 ≤ f z := div_nonneg (hB _ _) (hB _ _)
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => hf z)
  refine ⟨R, hR, ?_⟩
  intro C u j k hrow
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  change tropicalBoundaryMass M J (· ∈ C) (· = j) (u ++ v) ≤
    R * tropicalBoundaryMass M J (· ∈ C) (· = k) (u ++ v)
  apply tropicalBoundaryMass_append_le M J _ _ u v
    (mul_nonneg hR0 (tropicalBoundaryMass_nonneg M J _ _ _))
  intro i
  have hcomp : B i j ≤ R * B i k := by
    by_cases hpos : 0 < B i j
    · have hk : 0 < B i k := (hBpos i k).2 (hrow i ((hBpos i j).1 hpos))
      apply (div_le_iff₀ hk).1
      exact (Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ (i, j, k))).trans
        (le_add_of_nonneg_left zero_le_one)
    · rw [le_antisymm (le_of_not_gt hpos) (hB i j)]
      exact mul_nonneg hR0 (hB i k)
  let a := tropicalBoundaryMass M J (· ∈ C) (· = i) u
  change a * B i j ≤ R * tropicalBoundaryMass M J (· ∈ C) (· = k) (u ++ v)
  calc
    _ ≤ a * (R * B i k) := mul_le_mul_of_nonneg_left hcomp (tropicalBoundaryMass_nonneg M J _ _ _)
    _ = R * (a * B i k) := mul_left_comm a R _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (tropicalBoundaryMass_mul_le_append M J (· ∈ C) (· = k) u v i) hR0

/-- The max-product cut has no factor for the size of the terminal cluster.
Only the comparison constant for its positive columns is needed. -/
theorem tropicalChannel_cut_of_columnComparison (J C D : Finset (Fin d))
    (u w : List (Fin b)) {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ j, (∃ i ∈ C, M.supports J u i j) ↔ j ∈ D)
    (hcomp : ∀ j ∈ D, ∀ k ∈ D,
      tropicalChannelColumn M J C u j ≤ R * tropicalChannelColumn M J C u k) :
    tropicalChannelMass M J C (u ++ w) ≤ tropicalChannelMass M J C u * tropicalChannelMass M J D w ∧
    tropicalChannelMass M J C u * tropicalChannelMass M J D w ≤
      R * tropicalChannelMass M J C (u ++ w) := by
  simp only [tropicalChannelMass_eq_boundary]
  let f := tropicalChannelColumn M J C u
  let F := tropicalBoundaryMass M J (· ∈ C) (fun _ => True) u
  let G := tropicalBoundaryMass M J (· ∈ D) (fun _ => True) w
  let H := tropicalBoundaryMass M J (· ∈ C) (fun _ => True) (u ++ w)
  have hf (j : Fin d) : 0 ≤ f j := tropicalBoundaryMass_nonneg M J _ _ _
  have hF : 0 ≤ F := tropicalBoundaryMass_nonneg M J _ _ _
  have hG : 0 ≤ G := tropicalBoundaryMass_nonneg M J _ _ _
  have hzero (j : Fin d) (hj : j ∉ D) : f j = 0 :=
    le_antisymm (le_of_not_gt fun h => hj ((hD j).1 ((tropicalChannelColumn_pos_iff M J C u j).1 h)))
      (hf j)
  change H ≤ F * G ∧ F * G ≤ R * H
  constructor
  · apply tropicalBoundaryMass_append_le M J _ _ u w (mul_nonneg hF hG)
    intro j
    let g := tropicalBoundaryMass M J (· = j) (fun _ => True) w
    change f j * g ≤ F * G
    by_cases hj : j ∈ D
    · have hleft : f j ≤ F :=
        tropicalBoundaryMass_mono M J u (fun _ h => h) (fun _ _ => trivial)
      have hright : g ≤ G :=
        tropicalBoundaryMass_mono M J w (fun _ h => h.symm ▸ hj) (fun _ h => h)
      exact mul_le_mul hleft hright (tropicalBoundaryMass_nonneg M J _ _ _) hF
    · rw [hzero j hj, zero_mul]
      exact mul_nonneg hF hG
  · by_cases hg : 0 < G
    · obtain ⟨q, hq, ⟨hqD, _, hqs⟩, hGq⟩ := tropicalFilteredMass_attained M w _ hg
      let j := q 0
      let g := tropicalBoundaryMass M J (· = j) (fun _ => True) w
      change G = (2 : ℝ) ^ M.tropicalRunWeight w q at hGq
      have hGg : G ≤ g := by
        rw [hGq]
        exact run_le_tropicalFilteredMass M w _ q hq ⟨rfl, trivial, hqs⟩
      have hFf : F ≤ R * f j := by
        apply tropicalFilteredMass_le M u _ (mul_nonneg hR (hf j))
        intro p hp hp'
        let k := p (Fin.last u.length)
        have hpk : (2 : ℝ) ^ M.tropicalRunWeight u p ≤ f k :=
          run_le_tropicalFilteredMass M u _ p hp ⟨hp'.1, rfl, hp'.2.2⟩
        have hk : k ∈ D :=
          (hD k).1 ⟨p 0, hp'.1, p, hp, hp'.2.2, rfl, rfl⟩
        exact hpk.trans (hcomp k hk j hqD)
      calc
        F * G ≤ (R * f j) * g := mul_le_mul hFf hGg hG (mul_nonneg hR (hf j))
        _ = R * (f j * g) := mul_assoc _ _ _
        _ ≤ R * H := mul_le_mul_of_nonneg_left
          (tropicalBoundaryMass_mul_le_append M J (· ∈ C) (fun _ => True) u w j) hR
    · rw [le_antisymm (le_of_not_gt hg) hG, mul_zero]
      exact mul_nonneg hR (tropicalBoundaryMass_nonneg M J _ _ _)

/-- A common multiplicative cut constant works for all starting clusters,
all words ending in the marker and all continuations. -/
theorem exists_tropicalChannel_cut {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (u w : List (Fin b))
      (σ : Equiv.Perm ↥(M.columnClusters J v)),
      IsReturnPermutation M J v (u ++ v) σ →
      ∀ C : ↥(M.columnClusters J v),
        tropicalChannelMass M J C.val ((u ++ v) ++ w) ≤
          tropicalChannelMass M J C.val (u ++ v) * tropicalChannelMass M J (σ C).val w ∧
        tropicalChannelMass M J C.val (u ++ v) * tropicalChannelMass M J (σ C).val w ≤
          R * tropicalChannelMass M J C.val ((u ++ v) ++ w) := by
  obtain ⟨R, hR, hcomp⟩ := tropicalChannelColumn_marker_comparable M J v
  refine ⟨R, hR, fun u w σ hσ C => ?_⟩
  apply tropicalChannel_cut_of_columnComparison M J C.val (σ C).val (u ++ v) w
    (zero_le_one.trans hR) (hσ C)
  intro j hj k hk
  exact hcomp C.val u j k (fun i hij =>
    (marker_row_iff_mem_of_meets M hJ hv (σ C).property hj hij k).2 hk)

private theorem tropicalChannel_hasRun_of_permutation {J : Finset (Fin d)} {v w : List (Fin b)}
    {σ : Equiv.Perm ↥(M.columnClusters J v)} (hσ : IsReturnPermutation M J v w σ)
    (C : ↥(M.columnClusters J v)) :
    ∃ q, M.Legal w q ∧ q 0 ∈ C.val ∧ ∀ t, q t ∈ J := by
  obtain ⟨j, hj⟩ := columnCluster_nonempty M (σ C).property
  obtain ⟨i, hi, q, hq, hqs, hqi, _⟩ := (hσ C j).2 hj
  exact ⟨q, hq, hqi.symm ▸ hi, hqs⟩

/-- The logarithmic channel cut has a uniform additive defect for words
with the prescribed cluster actions. -/
theorem exists_tropicalRunSize_cut {J : Finset (Fin d)} {v : List (Fin b)}
    (hJ : M.CompleteComponent J) (hv : M.ReturnMarker v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u w : List (Fin b))
      (σ τ : Equiv.Perm ↥(M.columnClusters J v)),
      IsReturnPermutation M J v (u ++ v) σ → IsReturnPermutation M J v w τ →
      ∀ C : ↥(M.columnClusters J v),
        let a := M.runSize .tropical (u ++ v) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        let b := M.runSize .tropical w (fun q => q 0 ∈ (σ C).val ∧ ∀ t, q t ∈ J)
        let c := M.runSize .tropical ((u ++ v) ++ w) (fun q => q 0 ∈ C.val ∧ ∀ t, q t ∈ J)
        c ≤ a + b ∧ a + b ≤ c + K := by
  obtain ⟨R, hR, hcut⟩ := exists_tropicalChannel_cut M hJ hv
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos htwo
  refine ⟨logBits R, div_nonneg (Real.log_nonneg hR) hlog.le, ?_⟩
  intro u w σ τ hσ hτ C
  obtain ⟨hcut₁, hcut₂⟩ := hcut u w σ hσ C
  have ha := tropicalFilteredMass_eq_exp_runSize M (u ++ v) _
    (tropicalChannel_hasRun_of_permutation M hσ C)
  have hb := tropicalFilteredMass_eq_exp_runSize M w _
    (tropicalChannel_hasRun_of_permutation M hτ (σ C))
  have hc := tropicalFilteredMass_eq_exp_runSize M ((u ++ v) ++ w) _
    (tropicalChannel_hasRun_of_permutation M (returnPermutation_append M hσ hτ) C)
  have hRexp : (2 : ℝ) ^ logBits R = R := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans htwo), logBits, mul_comm (Real.log (2 : ℝ)),
      div_mul_cancel₀ _ hlog.ne', Real.exp_log hR0]
  unfold tropicalChannelMass at hcut₁ hcut₂
  rw [ha, hb, hc, ← Real.rpow_add (zero_lt_one.trans htwo)] at hcut₁ hcut₂
  refine ⟨(Real.rpow_le_rpow_left_iff htwo).1 hcut₁, ?_⟩
  rw [← hRexp, mul_comm ((2 : ℝ) ^ logBits R), ← Real.rpow_add (zero_lt_one.trans htwo)] at hcut₂
  exact (Real.rpow_le_rpow_left_iff htwo).1 hcut₂

end
end Agafonov.Algthermo.Energy
