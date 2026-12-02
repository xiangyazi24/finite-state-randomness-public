import Agafonov.MatrixNormality.StableCapitalGrowth
import Agafonov.MatrixNormality.SupportBottomComponent
import Agafonov.MatrixNormality.SupportAutomaton
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate reachability and block restrictions

Bienvenu–Cifuentes–Gimbert (2026), Claim 10. Coordinate
reachability is the positivity relation for finite word matrices.
A minimum-size predecessor set defines a source component.
Coordinate restrictions use the canonical finite-order
enumeration, so no arbitrary indexing choice enters the blocks.
-/

namespace Agafonov

open scoped BigOperators Classical

/-- Positivity of a word-matrix entry, with the empty word allowed.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
def coordinateReaches {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : Prop :=
  ∃ w : List (Fin q), 0 < wordMatrixList M w i j

/-- All coordinates admitting a positive-word path to the target.
Bienvenu–Cifuentes–Gimbert, Claim 10, source decomposition. -/
noncomputable def coordinatePredecessors {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j => coordinateReaches M j i)

/-- A source strongly connected class has no incoming positive path
from its complement. Bienvenu–Cifuentes–Gimbert, Claim 10. -/
def coordSourceClass {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m)) : Prop :=
  C.Nonempty ∧
    (∀ i : Fin m, i ∈ C →
      ∀ j : Fin m, j ∈ C → coordinateReaches M i j) ∧
    (∀ i : Fin m, i ∈ C →
      ∀ j : Fin m, j ∉ C → ¬ coordinateReaches M j i)

/-- Coordinates outside a chosen source component.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
def coordComplement {m : ℕ}
    (C : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ \ C

/-- The order-preserving enumeration of a restricted coordinate set.
Bienvenu–Cifuentes–Gimbert, Claim 10, triangular decomposition. -/
noncomputable def coordIndex {m : ℕ}
    (C : Finset (Fin m)) (i : Fin C.card) : Fin m :=
  (C.orderIsoOfFin rfl i).1

/-- Restriction of a row to the enumerated coordinates.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
noncomputable def coordRestrictRow {m : ℕ}
    (C : Finset (Fin m)) (v : Fin m → ℝ) :
    Fin C.card → ℝ :=
  fun i => v (coordIndex C i)

/-- Extension by zero outside an enumerated coordinate set.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
noncomputable def coordExtendRow {m : ℕ}
    (C : Finset (Fin m)) (u : Fin C.card → ℝ) :
    Fin m → ℝ :=
  fun i => if h : i ∈ C then
    u ((C.orderIsoOfFin rfl).symm ⟨i, h⟩) else 0

/-- The diagonal letter block on an enumerated coordinate set.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
noncomputable def coordRestrictFamily {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m)) :
    Fin q → Matrix (Fin C.card) (Fin C.card) ℝ :=
  fun a i j => M a (coordIndex C i) (coordIndex C j)

/-- The entire word-dependent transfer block from C to its
complement, rather than a single-letter transfer.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
noncomputable def coordTransferWord {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m))
    (z : Fin N → Fin q) :
    Matrix (Fin C.card) (Fin (coordComplement C).card) ℝ :=
  fun i j =>
    wordMatrix M z (coordIndex C i)
      (coordIndex (coordComplement C) j)

/-- A source component leaks when a letter sends positive mass
to its complement. Bienvenu–Cifuentes–Gimbert, Claim 10. -/
def coordLeaks {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m)) : Prop :=
  ∃ a : Fin q, ∃ i j : Fin m,
    i ∈ C ∧ j ∉ C ∧ 0 < M a i j

private theorem coordPred_mem {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    i ∈ coordinatePredecessors M j ↔ coordinateReaches M i j := by
  simp only [coordinatePredecessors, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Empty-word identity entries make coordinate reachability reflexive.
Bienvenu–Cifuentes–Gimbert, Claim 10, reachability relation. -/
theorem coordinateReaches_refl {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) :
    coordinateReaches M i i := by
  refine ⟨[], ?_⟩
  simp [wordMatrixList]

private theorem coordList_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (w : List (Fin q)) (i j : Fin m) :
    0 ≤ wordMatrixList M w i j := by
  simpa only [wordMatrix_eq_wordMatrixList, List.ofFn_get] using
    (wordMatrix_nonneg M hM w.get i j)

private theorem coordList_append {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (u v : List (Fin q)) :
    wordMatrixList M (u ++ v) =
      wordMatrixList M u * wordMatrixList M v := by
  simp only [wordMatrixList, List.map_append, List.prod_append]

/-- Positive paths compose under matrix multiplication, without a
strict-positivity assumption on other entries.
Bienvenu–Cifuentes–Gimbert, Claim 10, reachability relation. -/
theorem coordinateReaches_trans {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (i j k : Fin m)
    (hij : coordinateReaches M i j)
    (hjk : coordinateReaches M j k) :
    coordinateReaches M i k := by
  obtain ⟨u, hu⟩ := hij
  obtain ⟨v, hv⟩ := hjk
  refine ⟨u ++ v, ?_⟩
  rw [coordList_append, Matrix.mul_apply]
  have hterm : 0 <
      wordMatrixList M u i j * wordMatrixList M v j k :=
    mul_pos hu hv
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (fun t _ =>
        mul_nonneg (coordList_nonneg M hM u i t)
          (coordList_nonneg M hM v t k))
      (Finset.mem_univ j))

private theorem coordPred_subset_of_path {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (i j : Fin m) (hij : coordinateReaches M i j) :
    coordinatePredecessors M i ⊆ coordinatePredecessors M j := by
  intro a ha
  exact (coordPred_mem M a j).2
    (coordinateReaches_trans M hM a i j
      ((coordPred_mem M a i).1 ha) hij)

/-- Minimizing predecessor cardinality produces a proper source SCC
whenever condition (star) fails. No SCC quotient algorithm is needed.
Bienvenu–Cifuentes–Gimbert, Claim 10, induction setup. -/
theorem coordSource_exists_of_not_star {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hstar : ¬ StarCondition M) :
    ∃ C : Finset (Fin m),
      coordSourceClass M C ∧ C ≠ Finset.univ := by
  classical
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst m
    apply hstar
    intro i
    exact Fin.elim0 i
  let e : Fin m := ⟨0, hm⟩
  obtain ⟨i, _hi, hmin⟩ :=
    Finset.exists_min_image
      (Finset.univ : Finset (Fin m))
      (fun j => (coordinatePredecessors M j).card)
      ⟨e, Finset.mem_univ e⟩
  let C : Finset (Fin m) := coordinatePredecessors M i
  have hiC : i ∈ C :=
    (coordPred_mem M i i).2 (coordinateReaches_refl M i)
  have hback (j : Fin m) (hj : j ∈ C) :
      coordinateReaches M i j := by
    have hji : coordinateReaches M j i :=
      (coordPred_mem M j i).1 hj
    have hsubset :
        coordinatePredecessors M j ⊆ C :=
      coordPred_subset_of_path M hM j i hji
    have hminj :
        C.card ≤ (coordinatePredecessors M j).card :=
      hmin j (Finset.mem_univ j)
    have heq : coordinatePredecessors M j = C :=
      Finset.eq_of_subset_of_card_le hsubset hminj
    have hiPred : i ∈ coordinatePredecessors M j := by
      rw [heq]
      exact hiC
    exact (coordPred_mem M i j).1 hiPred
  have hsource : coordSourceClass M C := by
    refine ⟨⟨i, hiC⟩, ?_, ?_⟩
    · intro a ha b hb
      exact coordinateReaches_trans M hM a i b
        ((coordPred_mem M a i).1 ha) (hback b hb)
    · intro a ha b hb hba
      exact hb ((coordPred_mem M b i).2
        (coordinateReaches_trans M hM b a i hba
          ((coordPred_mem M a i).1 ha)))
  refine ⟨C, hsource, ?_⟩
  intro hfull
  apply hstar
  intro a b
  have ha : a ∈ C := by rw [hfull]; exact Finset.mem_univ a
  have hb : b ∈ C := by rw [hfull]; exact Finset.mem_univ b
  exact hsource.2.1 a ha b hb

/-- Both the source class and its nonempty complement have
strictly smaller dimension. Bienvenu–Cifuentes–Gimbert,
Claim 10, strong induction on the dimension. -/
theorem coordSource_card_decrease {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (hproper : C ≠ Finset.univ) :
    C.card < m ∧ (coordComplement C).card < m := by
  classical
  have hfirst : C.card < m := by
    have hs : C ⊂ (Finset.univ : Finset (Fin m)) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, hproper⟩
    simpa using Finset.card_lt_card hs
  have hnotfull : coordComplement C ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := hC.1
    intro hf
    have hh : i ∈ coordComplement C := by
      rw [hf]
      exact Finset.mem_univ i
    have hn : i ∉ C := (Finset.mem_sdiff.mp hh).2
    exact hn hi
  have hsecond : (coordComplement C).card < m := by
    have hs : coordComplement C ⊂ (Finset.univ : Finset (Fin m)) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, hnotfull⟩
    simpa using Finset.card_lt_card hs
  exact ⟨hfirst, hsecond⟩

private theorem coordIndex_mem {m : ℕ}
    (C : Finset (Fin m)) (i : Fin C.card) :
    coordIndex C i ∈ C :=
  (C.orderIsoOfFin rfl i).2

private theorem coordIndex_symm {m : ℕ}
    (C : Finset (Fin m)) (a : C) :
    coordIndex C ((C.orderIsoOfFin rfl).symm a) = a.1 := by
  change
    ((C.orderIsoOfFin rfl)
      ((C.orderIsoOfFin rfl).symm a)).1 = a.1
  rw [OrderIso.apply_symm_apply]

private theorem coordIndex_injective {m : ℕ}
    (C : Finset (Fin m)) :
    Function.Injective (coordIndex C) := by
  intro i j h
  apply (C.orderIsoOfFin rfl).injective
  exact Subtype.ext h

private theorem coordIndex_surj {m : ℕ}
    (C : Finset (Fin m)) (a : Fin m) (ha : a ∈ C) :
    ∃ i : Fin C.card, coordIndex C i = a := by
  exact ⟨(C.orderIsoOfFin rfl).symm ⟨a, ha⟩,
    coordIndex_symm C ⟨a, ha⟩⟩

private theorem coord_sum {m : ℕ}
    (C : Finset (Fin m)) (f : Fin m → ℝ) :
    (∑ i : Fin C.card, f (coordIndex C i)) =
      ∑ i ∈ C, f i := by
  classical
  let e : Fin C.card ≃ C := (C.orderIsoOfFin rfl).toEquiv
  calc
    (∑ i : Fin C.card, f (coordIndex C i)) =
        ∑ a : C, f a.1 := by
          apply Fintype.sum_equiv e
          intro i
          rfl
    _ = ∑ i ∈ C, f i := Finset.sum_coe_sort C f

private theorem coord_sum_split {m : ℕ}
    (C : Finset (Fin m)) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) =
      (∑ i : Fin C.card, f (coordIndex C i)) +
        ∑ j : Fin (coordComplement C).card,
          f (coordIndex (coordComplement C) j) := by
  classical
  rw [coord_sum, coord_sum]
  rw [coordComplement, ← Finset.compl_eq_univ_sdiff]
  exact (Finset.sum_add_sum_compl C f).symm

private theorem coordExtend_restrict_apply {m : ℕ}
    (C : Finset (Fin m)) (v : Fin m → ℝ) (i : Fin m) :
    coordExtendRow C (coordRestrictRow C v) i =
      if i ∈ C then v i else 0 := by
  classical
  by_cases hi : i ∈ C
  · simp only [coordExtendRow, dif_pos hi, coordRestrictRow, if_pos hi]
    exact congrArg v (coordIndex_symm C ⟨i, hi⟩)
  · simp only [coordExtendRow, dif_neg hi, if_neg hi]

private theorem coordRestrict_extend {m : ℕ}
    (C : Finset (Fin m)) (v : Fin C.card → ℝ) :
    coordRestrictRow C (coordExtendRow C v) = v := by
  funext i
  change coordExtendRow C v (coordIndex C i) = v i
  simp only [coordExtendRow, dif_pos (coordIndex_mem C i)]
  change v
    ((C.orderIsoOfFin rfl).symm
      ((C.orderIsoOfFin rfl) i)) = v i
  rw [OrderIso.symm_apply_apply]

/-- Restriction preserves nonnegativity of a row.
Bienvenu–Cifuentes–Gimbert, Claim 10, coordinate blocks. -/
theorem coordRestrictRow_nonneg {m : ℕ}
    (C : Finset (Fin m)) (v : Fin m → ℝ)
    (hv : NonnegRow v) :
    NonnegRow (coordRestrictRow C v) := by
  intro i
  exact hv (coordIndex C i)

/-- Extension by zero preserves nonnegativity.
Bienvenu–Cifuentes–Gimbert, Claim 10, coordinate blocks. -/
theorem coordExtendRow_nonneg {m : ℕ}
    (C : Finset (Fin m))
    (v : Fin C.card → ℝ) (hv : NonnegRow v) :
    NonnegRow (coordExtendRow C v) := by
  intro i
  by_cases hi : i ∈ C
  · simp only [coordExtendRow, dif_pos hi]
    exact hv _
  · simp only [coordExtendRow, dif_neg hi]
    exact le_rfl

/-- Every row decomposes into the two zero-extended blocks.
Bienvenu–Cifuentes–Gimbert, Claim 10, row splitting. -/
theorem coordRow_split {m : ℕ}
    (C : Finset (Fin m)) (v : Fin m → ℝ) :
    v =
      coordExtendRow C (coordRestrictRow C v) +
      coordExtendRow (coordComplement C)
        (coordRestrictRow (coordComplement C) v) := by
  classical
  funext i
  rw [Pi.add_apply, coordExtend_restrict_apply,
    coordExtend_restrict_apply]
  by_cases hi : i ∈ C
  · have hd : i ∉ coordComplement C := by
      simp [coordComplement, hi]
    simp [hi, hd]
  · have hd : i ∈ coordComplement C := by
      simp [coordComplement, hi]
    simp [hi, hd]

/-- Row mass splits exactly over complementary coordinate sets.
Bienvenu–Cifuentes–Gimbert, Claim 10, row splitting. -/
theorem coordRowMass_split {m : ℕ}
    (C : Finset (Fin m)) (v : Fin m → ℝ) :
    RowMass v =
      RowMass (coordRestrictRow C v) +
      RowMass (coordRestrictRow (coordComplement C) v) := by
  change (∑ i : Fin m, v i) =
    (∑ i : Fin C.card, v (coordIndex C i)) +
      ∑ j : Fin (coordComplement C).card,
        v (coordIndex (coordComplement C) j)
  exact coord_sum_split C v



private theorem coordExtend_mass {m : ℕ}
    (C : Finset (Fin m)) (v : Fin C.card → ℝ) :
    RowMass (coordExtendRow C v) = RowMass v := by
  classical
  change (∑ i : Fin m, coordExtendRow C v i) =
    ∑ i : Fin C.card, v i
  rw [coord_sum_split C]
  have hfirst :
      (∑ i : Fin C.card, coordExtendRow C v (coordIndex C i)) =
        ∑ i : Fin C.card, v i := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (coordRestrict_extend C v) i
  have hsecond :
      (∑ i : Fin (coordComplement C).card,
        coordExtendRow C v (coordIndex (coordComplement C) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : coordIndex (coordComplement C) i ∉ C :=
      (Finset.mem_sdiff.mp
        (coordIndex_mem (coordComplement C) i)).2
    simp only [coordExtendRow, dif_neg hi]
  rw [hfirst, hsecond, add_zero]

private theorem coord_restrict_vecMul_extend {m : ℕ}
    (C : Finset (Fin m)) (v : Fin C.card → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) :
    coordRestrictRow C (Matrix.vecMul (coordExtendRow C v) W) =
      Matrix.vecMul v
        (fun i j => W (coordIndex C i) (coordIndex C j)) := by
  classical
  funext j
  change (∑ i : Fin m,
    coordExtendRow C v i * W i (coordIndex C j)) =
    ∑ i : Fin C.card, v i * W (coordIndex C i) (coordIndex C j)
  rw [coord_sum_split C]
  have hsecond :
      (∑ i : Fin (coordComplement C).card,
        coordExtendRow C v (coordIndex (coordComplement C) i) *
          W (coordIndex (coordComplement C) i) (coordIndex C j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : coordIndex (coordComplement C) i ∉ C :=
      (Finset.mem_sdiff.mp
        (coordIndex_mem (coordComplement C) i)).2
    simp only [coordExtendRow, dif_neg hi, zero_mul]
  rw [hsecond, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (coordRestrict_extend C v) i
  change coordExtendRow C v (coordIndex C i) = v i at h
  rw [h]

/-- Nonnegative entries remain nonnegative in either diagonal
coordinate restriction. Bienvenu–Cifuentes–Gimbert, Claim 10. -/
theorem coordRestrictFamily_nonneg {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m)) :
    ∀ a i j, 0 ≤ coordRestrictFamily M C a i j := by
  intro a i j
  exact hM a (coordIndex C i) (coordIndex C j)

/-- Deleting output coordinates cannot increase the expected
nonnegative row mass. Thus the diagonal restrictions of a
superfair matrix family remain superfair.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
theorem coordRestrictFamily_superfair {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (hsf : SuperfairRows M)
    (C : Finset (Fin m)) :
    SuperfairRows (coordRestrictFamily M C) := by
  intro v hv
  let e : Fin m → ℝ := coordExtendRow C v
  have he : NonnegRow e := coordExtendRow_nonneg C v hv
  have hrow (a : Fin q) :
      RowMass (Matrix.vecMul v (coordRestrictFamily M C a)) ≤
        RowMass (Matrix.vecMul e (M a)) := by
    have hact :
        coordRestrictRow C (Matrix.vecMul e (M a)) =
          Matrix.vecMul v (coordRestrictFamily M C a) := by
      exact coord_restrict_vecMul_extend C v (M a)
    have hnonneg : NonnegRow (Matrix.vecMul e (M a)) := by
      intro j
      change 0 ≤ ∑ i : Fin m, e i * M a i j
      exact Finset.sum_nonneg
        (fun i _ => mul_nonneg (he i) (hM a i j))
    have hD :
        0 ≤ RowMass
          (coordRestrictRow (coordComplement C)
            (Matrix.vecMul e (M a))) := by
      change 0 ≤ ∑ j : Fin (coordComplement C).card,
        coordRestrictRow (coordComplement C)
          (Matrix.vecMul e (M a)) j
      exact Finset.sum_nonneg
        (fun j _ => coordRestrictRow_nonneg
          (coordComplement C) (Matrix.vecMul e (M a)) hnonneg j)
    calc
      RowMass (Matrix.vecMul v (coordRestrictFamily M C a)) =
          RowMass (coordRestrictRow C (Matrix.vecMul e (M a))) := by
            rw [hact]
      _ ≤ RowMass (coordRestrictRow C (Matrix.vecMul e (M a))) +
            RowMass (coordRestrictRow (coordComplement C)
              (Matrix.vecMul e (M a))) := le_add_of_nonneg_right hD
      _ = RowMass (Matrix.vecMul e (M a)) :=
        (coordRowMass_split C (Matrix.vecMul e (M a))).symm
  calc
    (∑ a : Fin q,
      RowMass (Matrix.vecMul v (coordRestrictFamily M C a))) ≤
        ∑ a : Fin q, RowMass (Matrix.vecMul e (M a)) :=
      Finset.sum_le_sum (fun a _ => hrow a)
    _ ≤ (q : ℝ) * RowMass e := hsf e he
    _ = (q : ℝ) * RowMass v := by
      rw [coordExtend_mass C v]

/-- A source SCC has no incoming letter edge from its complement.
Bienvenu–Cifuentes–Gimbert, Claim 10, triangular form. -/
theorem coordSource_lower_zero_letter {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C) :
    ∀ (a : Fin q)
      (i : Fin (coordComplement C).card)
      (j : Fin C.card),
      M a (coordIndex (coordComplement C) i)
        (coordIndex C j) = 0 := by
  intro a i j
  let u := coordIndex (coordComplement C) i
  let v := coordIndex C j
  have hu : u ∉ C :=
    (Finset.mem_sdiff.mp (coordIndex_mem (coordComplement C) i)).2
  have hv : v ∈ C := coordIndex_mem C j
  have hn : ¬ 0 < M a u v := by
    intro hp
    apply hC.2.2 v hv u hu
    refine ⟨[a], ?_⟩
    simpa only [wordMatrixList, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] using hp
  exact le_antisymm (le_of_not_gt hn) (hM a u v)

/-- The lower-left-zero letter property is stable under arbitrary
word products. Both diagonal blocks are precisely the word products
of the restricted letter families.
Bienvenu–Cifuentes–Gimbert, Claim 10, block multiplication. -/
private theorem coordList_blocks {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m))
    (hzero : ∀ (a : Fin q) (i : Fin (coordComplement C).card)
      (j : Fin C.card),
      M a (coordIndex (coordComplement C) i)
        (coordIndex C j) = 0) :
    ∀ w : List (Fin q),
      (∀ i j : Fin C.card,
        wordMatrixList M w (coordIndex C i) (coordIndex C j) =
          wordMatrixList (coordRestrictFamily M C) w i j) ∧
      (∀ i j : Fin (coordComplement C).card,
        wordMatrixList M w
            (coordIndex (coordComplement C) i)
            (coordIndex (coordComplement C) j) =
          wordMatrixList (coordRestrictFamily M (coordComplement C)) w i j) ∧
      (∀ (i : Fin (coordComplement C).card)
        (j : Fin C.card),
        wordMatrixList M w
          (coordIndex (coordComplement C) i)
          (coordIndex C j) = 0) := by
  classical
  intro w
  induction w with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        change (1 : Matrix (Fin m) (Fin m) ℝ)
          (coordIndex C i) (coordIndex C j) =
          (1 : Matrix (Fin C.card) (Fin C.card) ℝ) i j
        by_cases hij : i = j
        · subst j
          simp
        · have hne : coordIndex C i ≠ coordIndex C j :=
            fun h => hij (coordIndex_injective C h)
          simp [hij, hne]
      · intro i j
        let D := coordComplement C
        change (1 : Matrix (Fin m) (Fin m) ℝ)
          (coordIndex D i) (coordIndex D j) =
          (1 : Matrix (Fin D.card) (Fin D.card) ℝ) i j
        by_cases hij : i = j
        · subst j
          simp
        · have hne : coordIndex D i ≠ coordIndex D j :=
            fun h => hij (coordIndex_injective D h)
          simp [hij, hne]
      · intro i j
        have hd : coordIndex (coordComplement C) i ∉ C :=
          (Finset.mem_sdiff.mp
            (coordIndex_mem (coordComplement C) i)).2
        have hc : coordIndex C j ∈ C := coordIndex_mem C j
        have hne : coordIndex (coordComplement C) i ≠ coordIndex C j :=
          fun h => hd (h.symm ▸ hc)
        change (1 : Matrix (Fin m) (Fin m) ℝ)
          (coordIndex (coordComplement C) i) (coordIndex C j) = 0
        simp [hne]
  | cons a w ih =>
      have hC :
          ∀ i j : Fin C.card,
            wordMatrixList M (a :: w) (coordIndex C i) (coordIndex C j) =
              wordMatrixList (coordRestrictFamily M C) (a :: w) i j := by
        intro i j
        change (M a * wordMatrixList M w)
          (coordIndex C i) (coordIndex C j) =
          (coordRestrictFamily M C a *
            wordMatrixList (coordRestrictFamily M C) w) i j
        rw [Matrix.mul_apply, Matrix.mul_apply, coord_sum_split C]
        have hsecond :
            (∑ t : Fin (coordComplement C).card,
              M a (coordIndex C i) (coordIndex (coordComplement C) t) *
                wordMatrixList M w
                  (coordIndex (coordComplement C) t) (coordIndex C j)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [ih.2.2 t j, mul_zero]
        rw [hsecond, add_zero]
        apply Finset.sum_congr rfl
        intro t _
        change M a (coordIndex C i) (coordIndex C t) *
            wordMatrixList M w (coordIndex C t) (coordIndex C j) =
          M a (coordIndex C i) (coordIndex C t) *
            wordMatrixList (coordRestrictFamily M C) w t j
        rw [ih.1 t j]
      have hD :
          ∀ i j : Fin (coordComplement C).card,
            wordMatrixList M (a :: w)
              (coordIndex (coordComplement C) i)
              (coordIndex (coordComplement C) j) =
            wordMatrixList (coordRestrictFamily M (coordComplement C))
              (a :: w) i j := by
        intro i j
        change (M a * wordMatrixList M w)
          (coordIndex (coordComplement C) i)
          (coordIndex (coordComplement C) j) =
          (coordRestrictFamily M (coordComplement C) a *
            wordMatrixList (coordRestrictFamily M (coordComplement C)) w) i j
        rw [Matrix.mul_apply, Matrix.mul_apply, coord_sum_split C]
        have hfirst :
            (∑ t : Fin C.card,
              M a (coordIndex (coordComplement C) i) (coordIndex C t) *
                wordMatrixList M w
                  (coordIndex C t) (coordIndex (coordComplement C) j)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [hzero a i t, zero_mul]
        rw [hfirst, zero_add]
        apply Finset.sum_congr rfl
        intro t _
        change M a
            (coordIndex (coordComplement C) i)
            (coordIndex (coordComplement C) t) *
            wordMatrixList M w
              (coordIndex (coordComplement C) t)
              (coordIndex (coordComplement C) j) =
          M a (coordIndex (coordComplement C) i)
            (coordIndex (coordComplement C) t) *
            wordMatrixList (coordRestrictFamily M (coordComplement C)) w t j
        rw [ih.2.1 t j]
      have hL :
          ∀ (i : Fin (coordComplement C).card)
            (j : Fin C.card),
            wordMatrixList M (a :: w)
              (coordIndex (coordComplement C) i)
              (coordIndex C j) = 0 := by
        intro i j
        change (M a * wordMatrixList M w)
          (coordIndex (coordComplement C) i) (coordIndex C j) = 0
        rw [Matrix.mul_apply, coord_sum_split C]
        have hfirst :
            (∑ t : Fin C.card,
              M a (coordIndex (coordComplement C) i) (coordIndex C t) *
                wordMatrixList M w (coordIndex C t) (coordIndex C j)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [hzero a i t, zero_mul]
        have hsecond :
            (∑ t : Fin (coordComplement C).card,
              M a
                (coordIndex (coordComplement C) i)
                (coordIndex (coordComplement C) t) *
                wordMatrixList M w
                  (coordIndex (coordComplement C) t) (coordIndex C j)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [ih.2.2 t j, mul_zero]
        rw [hfirst, hsecond, add_zero]
      exact ⟨hC, hD, hL⟩

/-- Every word product has the exact upper-block-triangular
form, including the empty word. The transfer block is the
complete word-dependent C-to-complement block.
Bienvenu–Cifuentes–Gimbert, Claim 10, triangular identity. -/
theorem coordSource_word_triangular {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (z : Fin N → Fin q) :
    (∀ i j : Fin C.card,
      wordMatrix M z (coordIndex C i) (coordIndex C j) =
        wordMatrix (coordRestrictFamily M C) z i j) ∧
    (∀ i j : Fin (coordComplement C).card,
      wordMatrix M z
        (coordIndex (coordComplement C) i)
        (coordIndex (coordComplement C) j) =
          wordMatrix (coordRestrictFamily M (coordComplement C)) z i j) ∧
    (∀ (i : Fin (coordComplement C).card)
      (j : Fin C.card),
      wordMatrix M z
        (coordIndex (coordComplement C) i)
        (coordIndex C j) = 0) := by
  obtain ⟨hA, hD, hL⟩ :=
    coordList_blocks M C
      (coordSource_lower_zero_letter M hM C hC) (List.ofFn z)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa only [wordMatrix_eq_wordMatrixList] using hA i j
  · intro i j
    simpa only [wordMatrix_eq_wordMatrixList] using hD i j
  · intro i j
    simpa only [wordMatrix_eq_wordMatrixList] using hL i j

/-- Conversion of a list word into a Fin-indexed matrix word.
Bienvenu–Cifuentes–Gimbert, Claim 10. -/
theorem coordWordMatrix_of_list {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (w : List (Fin q)) :
    wordMatrix M (fun i : Fin w.length => w.get i) =
      wordMatrixList M w := by
  simpa only [List.ofFn_get] using wordMatrix_eq_wordMatrixList M w.get

/-- A source class is strongly connected for the restricted
letter family, not only for the original full matrices.
Bienvenu–Cifuentes–Gimbert, Claim 10, source restriction. -/
theorem coordSource_restricted_star {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C) :
    StarCondition (coordRestrictFamily M C) := by
  intro i j
  obtain ⟨w, hw⟩ :=
    hC.2.1 (coordIndex C i) (coordIndex_mem C i)
      (coordIndex C j) (coordIndex_mem C j)
  refine ⟨w, ?_⟩
  have hword :
      0 < wordMatrix M w.get (coordIndex C i) (coordIndex C j) := by
    simpa only [coordWordMatrix_of_list] using hw
  have hdiag :=
    (coordSource_word_triangular M hM C hC w.get).1 i j
  have hsmall :
      0 < wordMatrix (coordRestrictFamily M C) w.get i j := by
    rw [← hdiag]
    exact hword
  simpa only [coordWordMatrix_of_list] using hsmall



/-- A source-block row product splits into its C diagonal action
and its C-to-D transfer plus the D diagonal action. The transfer
uses the full word matrix, not the product of one-letter blocks.
Bienvenu–Cifuentes–Gimbert, Claim 10, triangular row action. -/
theorem coordSource_word_row_action {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hC : coordSourceClass M C)
    (v : Fin m → ℝ) (z : Fin N → Fin q) :
    coordRestrictRow C
        (Matrix.vecMul v (wordMatrix M z)) =
      Matrix.vecMul (coordRestrictRow C v)
        (wordMatrix (coordRestrictFamily M C) z) ∧
    coordRestrictRow (coordComplement C)
        (Matrix.vecMul v (wordMatrix M z)) =
      Matrix.vecMul (coordRestrictRow C v)
        (coordTransferWord M C z) +
      Matrix.vecMul (coordRestrictRow (coordComplement C) v)
        (wordMatrix
          (coordRestrictFamily M (coordComplement C)) z) := by
  classical
  obtain ⟨hCC, hDD, hDC⟩ :=
    coordSource_word_triangular M hM C hC z
  constructor
  · funext j
    change (∑ t : Fin m,
      v t * wordMatrix M z t (coordIndex C j)) =
        ∑ i : Fin C.card,
          v (coordIndex C i) *
            wordMatrix (coordRestrictFamily M C) z i j
    rw [coord_sum_split C]
    have hzero :
        (∑ i : Fin (coordComplement C).card,
          v (coordIndex (coordComplement C) i) *
            wordMatrix M z
              (coordIndex (coordComplement C) i)
              (coordIndex C j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hDC i j, mul_zero]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [hCC i j]
  · funext j
    change (∑ t : Fin m,
      v t * wordMatrix M z
        t (coordIndex (coordComplement C) j)) =
      (∑ i : Fin C.card,
        v (coordIndex C i) *
          wordMatrix M z
            (coordIndex C i)
            (coordIndex (coordComplement C) j)) +
      (∑ i : Fin (coordComplement C).card,
        v (coordIndex (coordComplement C) i) *
          wordMatrix (coordRestrictFamily M (coordComplement C)) z i j)
    rw [coord_sum_split C]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hDD i j]

/-- If no letter moves from C to D, no finite word does so.
The statement needs only the one-letter zero block, not
strong connectivity. Bienvenu–Cifuentes–Gimbert, Claim 10. -/
private theorem coordList_no_transfer {q m : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (C : Finset (Fin m))
    (hzero : ∀ (a : Fin q) (i : Fin C.card)
      (j : Fin (coordComplement C).card),
      M a (coordIndex C i)
        (coordIndex (coordComplement C) j) = 0) :
    ∀ (w : List (Fin q))
      (i : Fin C.card) (j : Fin (coordComplement C).card),
      wordMatrixList M w
        (coordIndex C i)
        (coordIndex (coordComplement C) j) = 0 := by
  classical
  intro w
  induction w with
  | nil =>
      intro i j
      have hi : coordIndex C i ∈ C := coordIndex_mem C i
      have hj : coordIndex (coordComplement C) j ∉ C :=
        (Finset.mem_sdiff.mp
          (coordIndex_mem (coordComplement C) j)).2
      have hne :
          coordIndex C i ≠ coordIndex (coordComplement C) j :=
        fun h => hj (h ▸ hi)
      change (1 : Matrix (Fin m) (Fin m) ℝ)
        (coordIndex C i) (coordIndex (coordComplement C) j) = 0
      simp [hne]
  | cons a w ih =>
      intro i j
      change (M a * wordMatrixList M w)
        (coordIndex C i) (coordIndex (coordComplement C) j) = 0
      rw [Matrix.mul_apply, coord_sum_split C]
      have hleft :
          (∑ t : Fin C.card,
            M a (coordIndex C i) (coordIndex C t) *
              wordMatrixList M w
                (coordIndex C t)
                (coordIndex (coordComplement C) j)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        rw [ih t j, mul_zero]
      have hright :
          (∑ t : Fin (coordComplement C).card,
            M a
              (coordIndex C i)
              (coordIndex (coordComplement C) t) *
              wordMatrixList M w
                (coordIndex (coordComplement C) t)
                (coordIndex (coordComplement C) j)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        rw [hzero a i t, zero_mul]
      rw [hleft, hright, add_zero]

/-- In the nonleaking case, the entire C-to-complement word
transfer block vanishes, not merely the one-letter transfers.
Bienvenu–Cifuentes–Gimbert, Claim 10, nonleaking branch. -/
theorem coordNonLeak_word_transfer_zero {q m N : ℕ}
    (M : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ a i j, 0 ≤ M a i j)
    (C : Finset (Fin m))
    (hnoleak : ¬ coordLeaks M C)
    (z : Fin N → Fin q) :
    coordTransferWord M C z = 0 := by
  have hzero :
      ∀ (a : Fin q) (i : Fin C.card)
        (j : Fin (coordComplement C).card),
        M a (coordIndex C i)
          (coordIndex (coordComplement C) j) = 0 := by
    intro a i j
    have hnot : coordIndex (coordComplement C) j ∉ C :=
      (Finset.mem_sdiff.mp
        (coordIndex_mem (coordComplement C) j)).2
    have hn :
        ¬ 0 < M a (coordIndex C i)
          (coordIndex (coordComplement C) j) := by
      intro hp
      exact hnoleak
        ⟨a, coordIndex C i, coordIndex (coordComplement C) j,
          coordIndex_mem C i, hnot, hp⟩
    exact le_antisymm (le_of_not_gt hn)
      (hM a (coordIndex C i) (coordIndex (coordComplement C) j))
  ext i j
  change wordMatrix M z
    (coordIndex C i) (coordIndex (coordComplement C) j) = 0
  rw [wordMatrix_eq_wordMatrixList]
  exact coordList_no_transfer M C hzero (List.ofFn z) i j


end Agafonov

#print axioms Agafonov.coordinateReaches_refl
#print axioms Agafonov.coordinateReaches_trans
#print axioms Agafonov.coordSource_exists_of_not_star
#print axioms Agafonov.coordSource_card_decrease
#print axioms Agafonov.coordRestrictFamily_nonneg
#print axioms Agafonov.coordRestrictFamily_superfair
#print axioms Agafonov.coordRestrictRow_nonneg
#print axioms Agafonov.coordExtendRow_nonneg
#print axioms Agafonov.coordRow_split
#print axioms Agafonov.coordRowMass_split
#print axioms Agafonov.coordSource_lower_zero_letter
#print axioms Agafonov.coordSource_word_triangular
#print axioms Agafonov.coordSource_word_row_action
#print axioms Agafonov.coordWordMatrix_of_list
#print axioms Agafonov.coordSource_restricted_star
#print axioms Agafonov.coordNonLeak_word_transfer_zero
