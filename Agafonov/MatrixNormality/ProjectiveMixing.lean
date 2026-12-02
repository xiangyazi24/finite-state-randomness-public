import Agafonov.MatrixNormality.HilbertProjectiveMetric
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Agafonov

/-- The row-support characterization of pseudo-mixing, from Bienvenu–Cifuentes–Gimbert,
Definition of pseudo-mixing words (p. 19). -/
def PseudoMixes {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) : Prop :=
  (∀ j, (∃ i ∈ E, 0 < W i j) ↔ j ∈ E) ∧
    ∀ i ∈ E, (∀ j, 0 < W i j ↔ j ∈ E) ∨ (∀ j, W i j = 0)

/-- Exact support preservation under a pseudo-mixing word matrix,
the support assertion in Proposition 26. -/
theorem pseudoMixes_vecMul_support {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (E : Finset (Fin m))
    (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    HasPosSupport E (Matrix.vecMul u W) := by
  have huNonneg : ∀ i, 0 ≤ u i := by
    intro i
    by_cases hi : i ∈ E
    · exact le_of_lt (hu.1 i hi)
    · exact le_of_eq (hu.2 i hi).symm
  refine ⟨?_, ?_⟩
  · intro j hj
    obtain ⟨i, hiE, hij⟩ := (hmix.1 j).2 hj
    exact (row_support_vecMul W u hW huNonneg j).2
      ⟨i, hu.1 i hiE, hij⟩
  · intro j hj
    have hnot : ¬ 0 < Matrix.vecMul u W j := by
      intro hpos
      obtain ⟨i, hiPos, hij⟩ :=
        (row_support_vecMul W u hW huNonneg j).1 hpos
      have hiE : i ∈ E := by
        by_contra hni
        rw [hu.2 i hni] at hiPos
        exact (lt_irrefl (0 : ℝ)) hiPos
      exact hj ((hmix.1 j).1 ⟨i, hiE, hij⟩)
    have hn : 0 ≤ Matrix.vecMul u W j := by
      change 0 ≤ ∑ i : Fin m, u i * W i j
      exact Finset.sum_nonneg
        (fun i _ => mul_nonneg (huNonneg i) (hW i j))
    exact le_antisymm (le_of_not_gt hnot) hn

/-! The remaining lemmas isolate the effective positive rectangular block. -/

private noncomputable def pmLiveRows {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact E.filter (fun i => ∀ j, 0 < W i j ↔ j ∈ E)

private theorem pmLiveRows_mem {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (i : Fin m) :
    i ∈ pmLiveRows W E ↔
      i ∈ E ∧ ∀ j, 0 < W i j ↔ j ∈ E := by
  classical
  simp [pmLiveRows]

private theorem pmLiveRows_subset {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) :
    pmLiveRows W E ⊆ E := by
  intro i hi
  exact ((pmLiveRows_mem W E i).1 hi).1

private theorem pmLiveRows_nonempty {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    (pmLiveRows W E).Nonempty := by
  obtain ⟨j, hj⟩ := hE
  obtain ⟨i, hi, hij⟩ := (hmix.1 j).2 hj
  rcases hmix.2 i hi with hrow | hzero
  · exact ⟨i, (pmLiveRows_mem W E i).2 ⟨hi, hrow⟩⟩
  · exfalso
    rw [hzero j] at hij
    exact (lt_irrefl (0 : ℝ)) hij

private theorem pmLiveRows_positive {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m))
    (i : Fin m) (hi : i ∈ pmLiveRows W E)
    (j : Fin m) (hj : j ∈ E) :
    0 < W i j := by
  have hrow : ∀ j, 0 < W i j ↔ j ∈ E :=
    ((pmLiveRows_mem W E i).1 hi).2
  exact (hrow j).2 hj

private theorem pmDeadRow_zero {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (i : Fin m) (hi : i ∈ E)
    (hdead : i ∉ pmLiveRows W E) (j : Fin m) :
    W i j = 0 := by
  rcases hmix.2 i hi with hrow | hzero
  · exact False.elim
      (hdead ((pmLiveRows_mem W E i).2 ⟨hi, hrow⟩))
  · exact hzero j

private theorem pmVecMul_liveSum {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) (j : Fin m) :
    Matrix.vecMul u W j =
      ∑ i ∈ pmLiveRows W E, (u i * W i j) := by
  classical
  change (∑ i : Fin m, u i * W i j) = _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hnot
  by_cases hi : i ∈ E
  · rw [pmDeadRow_zero W E hmix i hi hnot j]
    simp
  · rw [hu.2 i hi]
    simp

private noncomputable def pmIndex {m : ℕ}
    (S : Finset (Fin m)) (k : Fin S.card) : Fin m :=
  ((Finset.equivFin S).symm k).1

private theorem pmIndex_mem {m : ℕ}
    (S : Finset (Fin m)) (k : Fin S.card) :
    pmIndex S k ∈ S :=
  ((Finset.equivFin S).symm k).2

private noncomputable def pmRestrict {m : ℕ}
    (S : Finset (Fin m)) (u : Fin m → ℝ) :
    Fin S.card → ℝ :=
  fun k => u (pmIndex S k)

private noncomputable def pmExtend {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    Fin m → ℝ :=
  fun j => if hj : j ∈ S then u (Finset.equivFin S ⟨j, hj⟩) else 0

private noncomputable def pmSelectMatrix {m : ℕ}
    (S : Finset (Fin m)) :
    Matrix (Fin m) (Fin S.card) ℝ :=
  Matrix.of (fun i k => if i = pmIndex S k then (1 : ℝ) else 0)

private noncomputable def pmInsertMatrix {m : ℕ}
    (S : Finset (Fin m)) :
    Matrix (Fin S.card) (Fin m) ℝ :=
  Matrix.of (fun k j =>
    if hj : j ∈ S then
      if k = Finset.equivFin S ⟨j, hj⟩ then (1 : ℝ) else 0
    else 0)

private noncomputable def pmBlock {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (R C : Finset (Fin m)) :
    Matrix (Fin R.card) (Fin C.card) ℝ :=
  Matrix.of (fun i j => W (pmIndex R i) (pmIndex C j))

private theorem pmSelect_nonneg {m : ℕ}
    (S : Finset (Fin m)) :
    ∀ i k, 0 ≤ pmSelectMatrix S i k := by
  intro i k
  dsimp [pmSelectMatrix]
  split_ifs <;> norm_num

private theorem pmInsert_nonneg {m : ℕ}
    (S : Finset (Fin m)) :
    ∀ k j, 0 ≤ pmInsertMatrix S k j := by
  intro k j
  dsimp [pmInsertMatrix]
  split_ifs <;> norm_num

private theorem pmSelect_action {m : ℕ}
    (S : Finset (Fin m)) (u : Fin m → ℝ) :
    Matrix.vecMul u (pmSelectMatrix S) = pmRestrict S u := by
  classical
  funext k
  change (∑ i : Fin m,
    u i * (if i = pmIndex S k then (1 : ℝ) else 0)) =
    u (pmIndex S k)
  simp

private theorem pmInsert_action {m : ℕ}
    (S : Finset (Fin m)) (u : Fin S.card → ℝ) :
    Matrix.vecMul u (pmInsertMatrix S) = pmExtend S u := by
  classical
  funext j
  by_cases hj : j ∈ S
  · simp [Matrix.vecMul, dotProduct, pmInsertMatrix, pmExtend, hj]
  · simp [Matrix.vecMul, dotProduct, pmInsertMatrix, pmExtend, hj]

private theorem pmExtend_restrict {m : ℕ}
    (S : Finset (Fin m)) (u : Fin m → ℝ)
    (hu : HasPosSupport S u) :
    pmExtend S (pmRestrict S u) = u := by
  classical
  funext j
  by_cases hj : j ∈ S
  · simp [pmExtend, pmRestrict, pmIndex, hj]
  · simp [pmExtend, hj, hu.2 j hj]

private theorem pmRestrict_pos {m : ℕ}
    (S E : Finset (Fin m)) (hSE : S ⊆ E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    HasPosSupport (Finset.univ : Finset (Fin S.card))
      (pmRestrict S u) := by
  refine ⟨?_, ?_⟩
  · intro k _
    exact hu.1 _ (hSE (pmIndex_mem S k))
  · intro k hk
    exact False.elim (hk (Finset.mem_univ k))

private theorem pmFin_univ_nonempty {n : ℕ} (hn : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := by
  exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private theorem pmAll_posSupport {n : ℕ} (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u i) :
    HasPosSupport (Finset.univ : Finset (Fin n)) u := by
  refine ⟨?_, ?_⟩
  · intro i _
    exact hu i
  · intro i hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem pmPositive_vecMul {r s : ℕ} (hr : 0 < r)
    (B : Matrix (Fin r) (Fin s) ℝ)
    (hB : ∀ i j, 0 < B i j)
    (u : Fin r → ℝ) (hu : ∀ i, 0 < u i)
    (j : Fin s) :
    0 < Matrix.vecMul u B j := by
  have hBnonneg : ∀ i j, 0 ≤ B i j := fun i j => le_of_lt (hB i j)
  have hunonneg : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  exact (row_support_vecMul B u hBnonneg hunonneg j).2
    ⟨⟨0, hr⟩, hu ⟨0, hr⟩, hB ⟨0, hr⟩ j⟩

private theorem pmBlock_action {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (E : Finset (Fin m)) (hmix : PseudoMixes W E)
    (u : Fin m → ℝ) (hu : HasPosSupport E u) :
    Matrix.vecMul (pmRestrict (pmLiveRows W E) u)
      (pmBlock W (pmLiveRows W E) E) =
    pmRestrict E (Matrix.vecMul u W) := by
  classical
  funext k
  change
    (∑ i : Fin (pmLiveRows W E).card,
      (u (pmIndex (pmLiveRows W E) i) *
        W (pmIndex (pmLiveRows W E) i) (pmIndex E k))) =
      Matrix.vecMul u W (pmIndex E k)
  rw [pmVecMul_liveSum W E hmix u hu (pmIndex E k)]
  rw [← Finset.sum_coe_sort (pmLiveRows W E)]
  exact Fintype.sum_equiv (Finset.equivFin (pmLiveRows W E)).symm
    (fun i : Fin (pmLiveRows W E).card =>
      u (pmIndex (pmLiveRows W E) i) *
        W (pmIndex (pmLiveRows W E) i) (pmIndex E k))
    (fun i : pmLiveRows W E => u i.1 * W i.1 (pmIndex E k))
    (by intro i; rfl)

private theorem pmPositive_bounds {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (B : Matrix (Fin r) (Fin s) ℝ) (hB : ∀ i j, 0 < B i j) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ i j, a ≤ B i j ∧ B i j ≤ b := by
  classical
  let values : Finset ℝ :=
    (Finset.univ : Finset (Fin r × Fin s)).image
      (fun p => B p.1 p.2)
  have hvalues : values.Nonempty := by
    refine ⟨B ⟨0, hr⟩ ⟨0, hs⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨(⟨0, hr⟩, ⟨0, hs⟩), Finset.mem_univ _, rfl⟩
  refine ⟨values.min' hvalues, values.max' hvalues,
    ?_, Finset.min'_le_max' values hvalues, ?_⟩
  · obtain ⟨⟨i, j⟩, _, hij⟩ :=
      Finset.mem_image.mp (Finset.min'_mem values hvalues)
    exact hij ▸ hB i j
  · intro i j
    have hmem : B i j ∈ values :=
      Finset.mem_image.mpr
        ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩
    exact ⟨Finset.min'_le values _ hmem,
      Finset.le_max' values _ hmem⟩

private theorem pmContraction_coefficient (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) :
    0 < 1 - a / (2 * b) ∧ 1 - a / (2 * b) < 1 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hden : 0 < 2 * b := by positivity
  have hpos : 0 < a / (2 * b) := div_pos ha hden
  have hlt : a / (2 * b) < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  exact ⟨sub_pos.mpr hlt, sub_lt_self 1 hpos⟩

/-- Strict contraction of the pseudo-mixing word action, in the repaired
nonempty-support form of Bienvenu–Cifuentes–Gimbert, Proposition 26.
The proof uses selector and insertion matrices to apply the rectangular
contraction theorem without unfolding the Hilbert-distance definition. -/
theorem pseudoMixes_contraction {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (E : Finset (Fin m)) (hE : E.Nonempty)
    (hmix : PseudoMixes W E) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ∀ u v : Fin m → ℝ, HasPosSupport E u → HasPosSupport E v →
        HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
          τ * HilbertDist E u v := by
  classical
  let R : Finset (Fin m) := pmLiveRows W E
  let B : Matrix (Fin R.card) (Fin E.card) ℝ := pmBlock W R E
  have hR : R.Nonempty := pmLiveRows_nonempty W E hE hmix
  have hRE : R ⊆ E := pmLiveRows_subset W E
  have hr : 0 < R.card := Finset.card_pos.mpr hR
  have hs : 0 < E.card := Finset.card_pos.mpr hE
  have hBpos : ∀ i j, 0 < B i j := by
    intro i j
    change 0 < W (pmIndex R i) (pmIndex E j)
    exact pmLiveRows_positive W E (pmIndex R i)
      (pmIndex_mem R i) (pmIndex E j) (pmIndex_mem E j)
  obtain ⟨a, b, ha, hab, hB⟩ := pmPositive_bounds hr hs B hBpos
  let τ : ℝ := 1 - a / (2 * b)
  obtain ⟨hτpos, hτlt⟩ := pmContraction_coefficient a b ha hab
  refine ⟨τ, hτpos, hτlt, ?_⟩
  intro u v hu hv
  have huR : HasPosSupport (Finset.univ : Finset (Fin R.card))
      (pmRestrict R u) := pmRestrict_pos R E hRE u hu
  have hvR : HasPosSupport (Finset.univ : Finset (Fin R.card))
      (pmRestrict R v) := pmRestrict_pos R E hRE v hv
  have huOut := pseudoMixes_vecMul_support W hW E hmix u hu
  have hvOut := pseudoMixes_vecMul_support W hW E hmix v hv
  have hForward :
      HilbertDist Finset.univ (pmRestrict R u) (pmRestrict R v) ≤
        HilbertDist E u v := by
    have huSel : HasPosSupport (Finset.univ : Finset (Fin R.card))
        (Matrix.vecMul u (pmSelectMatrix R)) := by
      rw [pmSelect_action]
      exact huR
    have hvSel : HasPosSupport (Finset.univ : Finset (Fin R.card))
        (Matrix.vecMul v (pmSelectMatrix R)) := by
      rw [pmSelect_action]
      exact hvR
    have h := hilbert_vecMul_nonexpansive (pmSelectMatrix R)
      (pmSelect_nonneg R) E hE
      (Finset.univ : Finset (Fin R.card)) (pmFin_univ_nonempty hr)
      u v hu hv huSel hvSel
    simpa only [pmSelect_action] using h
  have hRect :
      HilbertDist Finset.univ
        (Matrix.vecMul (pmRestrict R u) B)
        (Matrix.vecMul (pmRestrict R v) B) ≤
      τ * HilbertDist Finset.univ
        (pmRestrict R u) (pmRestrict R v) := by
    change
      HilbertDist Finset.univ
        (Matrix.vecMul (pmRestrict R u) B)
        (Matrix.vecMul (pmRestrict R v) B) ≤
      (1 - a / (2 * b)) * HilbertDist Finset.univ
        (pmRestrict R u) (pmRestrict R v)
    exact positive_rectangular_contraction hr hs B a b ha hab hB
      (pmRestrict R u) (pmRestrict R v)
      (fun i => huR.1 i (Finset.mem_univ i))
      (fun i => hvR.1 i (Finset.mem_univ i))
  have huB : HasPosSupport (Finset.univ : Finset (Fin E.card))
      (Matrix.vecMul (pmRestrict R u) B) := by
    apply pmAll_posSupport
    intro j
    exact pmPositive_vecMul hr B hBpos (pmRestrict R u)
      (fun i => huR.1 i (Finset.mem_univ i)) j
  have hvB : HasPosSupport (Finset.univ : Finset (Fin E.card))
      (Matrix.vecMul (pmRestrict R v) B) := by
    apply pmAll_posSupport
    intro j
    exact pmPositive_vecMul hr B hBpos (pmRestrict R v)
      (fun i => hvR.1 i (Finset.mem_univ i)) j
  have huFact :
      Matrix.vecMul (pmRestrict R u) B =
        pmRestrict E (Matrix.vecMul u W) := by
    exact pmBlock_action W E hmix u hu
  have hvFact :
      Matrix.vecMul (pmRestrict R v) B =
        pmRestrict E (Matrix.vecMul v W) := by
    exact pmBlock_action W E hmix v hv
  have huInsert :
      Matrix.vecMul (Matrix.vecMul (pmRestrict R u) B)
        (pmInsertMatrix E) = Matrix.vecMul u W := by
    rw [pmInsert_action, huFact]
    exact pmExtend_restrict E (Matrix.vecMul u W) huOut
  have hvInsert :
      Matrix.vecMul (Matrix.vecMul (pmRestrict R v) B)
        (pmInsertMatrix E) = Matrix.vecMul v W := by
    rw [pmInsert_action, hvFact]
    exact pmExtend_restrict E (Matrix.vecMul v W) hvOut
  have hBackward :
      HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
        HilbertDist Finset.univ
          (Matrix.vecMul (pmRestrict R u) B)
          (Matrix.vecMul (pmRestrict R v) B) := by
    have huIns : HasPosSupport E
        (Matrix.vecMul (Matrix.vecMul (pmRestrict R u) B)
          (pmInsertMatrix E)) := by
      rw [huInsert]
      exact huOut
    have hvIns : HasPosSupport E
        (Matrix.vecMul (Matrix.vecMul (pmRestrict R v) B)
          (pmInsertMatrix E)) := by
      rw [hvInsert]
      exact hvOut
    have h := hilbert_vecMul_nonexpansive (pmInsertMatrix E)
      (pmInsert_nonneg E)
      (Finset.univ : Finset (Fin E.card)) (pmFin_univ_nonempty hs)
      E hE
      (Matrix.vecMul (pmRestrict R u) B)
      (Matrix.vecMul (pmRestrict R v) B)
      huB hvB huIns hvIns
    simpa only [huInsert, hvInsert] using h
  calc
    HilbertDist E (Matrix.vecMul u W) (Matrix.vecMul v W) ≤
        HilbertDist Finset.univ
          (Matrix.vecMul (pmRestrict R u) B)
          (Matrix.vecMul (pmRestrict R v) B) := hBackward
    _ ≤ τ * HilbertDist Finset.univ
        (pmRestrict R u) (pmRestrict R v) := hRect
    _ ≤ τ * HilbertDist E u v :=
      mul_le_mul_of_nonneg_left hForward (le_of_lt hτpos)

#print axioms pseudoMixes_vecMul_support
#print axioms pseudoMixes_contraction

end Agafonov
