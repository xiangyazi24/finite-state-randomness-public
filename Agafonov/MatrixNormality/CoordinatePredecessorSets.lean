module
public import Agafonov.MatrixNormality.StableCapitalGrowth
public import Agafonov.MatrixNormality.SupportBottomComponent
public import Agafonov.MatrixNormality.SupportAutomaton
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Coordinate reachability and predecessor sets

Bienvenu–Cifuentes–Gimbert, Proposition 30, Claim 10.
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

end Agafonov
