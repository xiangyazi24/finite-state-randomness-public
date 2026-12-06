module
public import Agafonov.MatrixNormality.ClassifierMachine.SupportEdge
public import Agafonov.MatrixNormality.ClassifierMachine.InputShape
public import Agafonov.MatrixNormality.Classifier.BoundedReduction
@[expose] public section

/-! # Agreement of the implicit bit graph with the support selector

The physical adjacency routine recognizes exactly the selector's
one-letter transitions. Its reachability machine therefore computes the
first classifier flag, including for the empty support and the empty word.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.Computation.ImplicitGraph
open Agafonov.MatrixNormality.ClassifierQueries
open LeanCanny.Encoding.Brackets Turing.MultiTapeTM

/-- The physical query agrees with the algebraic sign on certified inputs. -/
theorem positiveSign_inputBits {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    PositiveSign (pair (pair (pair (inputBits I) (List.replicate a.val true))
      (List.replicate i.val true)) (List.replicate j.val true)) ↔
      (I.entries.entries a i j).sign = AlgebraicRealSign.positive := by
  obtain ⟨p, l, u, heq⟩ := inputBits_entryTree I
  unfold PositiveSign signWord entryWord signInput signLetterIndex signSourceIndex
  simp only [pairFst_pair, pairSnd_pair, heq, entriesField_header,
    indexedChild_local, List.length_ofFn, List.getElem_ofFn, a.isLt, i.isLt, j.isLt]
  let tag := Canny.ETR.Codec.unary (match (I.entries.entries a i j).sign with
    | .negative => 0 | .zero => 1 | .positive => 2)
  change indexedChild (pair (Canny.Data.l [p a i j, l a i j, u a i j, tag]).toBits
    (List.replicate 3 true)) = _ ↔ _
  have htag : indexedChild (pair (Canny.Data.l [p a i j, l a i j, u a i j, tag]).toBits
      (List.replicate 3 true)) = tag.toBits :=
    indexedChild_local [p a i j, l a i j, u a i j, tag] 3 (by simp)
  rw [htag]
  dsimp only [tag]
  -- Local and upstream encodings of a unary tag are identical.
  rw [← nativeData_bits (Canny.ETR.Codec.unary _), nativeData_unary]
  cases (I.entries.entries a i j).sign <;>
    simp [LeanCanny.ETR.Codec.unary_toBits_injective.eq_iff]


/-- Interpret a vertex word as its indicated support. -/
def wordSupport (m : ℕ) (u : List Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => u[i.val]?.getD false = true

/-- Canonical vertex word for a given support. -/
def supportWord {m : ℕ} (E : Finset (Fin m)) : List Bool :=
  List.ofFn fun i : Fin m => decide (i ∈ E)

@[simp] theorem supportWord_length {m : ℕ} (E : Finset (Fin m)) :
    (supportWord E).length = m := by simp [supportWord]

@[simp] theorem wordSupport_supportWord {m : ℕ} (E : Finset (Fin m)) :
    wordSupport m (supportWord E) = E := by
  ext i
  simp [wordSupport, supportWord]

private theorem positiveSign_table {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    PositiveSign (signQuery (inputBits I) a.val i.val j.val) ↔
      t36PositiveTable I.entries.entries a i j = true := by
  rw [signQuery, positiveSign_inputBits]
  cases hs : (I.entries.entries a i j).sign <;>
    simp [t36PositiveTable, hs]

private theorem column_iff {q m : ℕ} (I : T36InputCode q m)
    (u : List Bool) (a : Fin q) (j : Fin m) :
    j ∈ (supportSelectorOfTable (t36PositiveTable I.entries.entries)).step
      (wordSupport m u) a ↔
      ∃ i < m, u[i]?.getD false = true ∧
        PositiveSign (signQuery (inputBits I) a.val i j.val) := by
  simp only [supportSelectorOfTable, wordSupport, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, hs⟩
    exact ⟨i.val, i.isLt, hi, (positiveSign_table I a i j).mpr hs⟩
  · rintro ⟨i, hi, hu, hs⟩
    exact ⟨⟨i, hi⟩, hu, (positiveSign_table I a ⟨i, hi⟩ j).mp hs⟩

/-- A bit-word adjacency is precisely one support-selector step. -/
theorem supportAdjacency_inputBits {q m : ℕ} (I : T36InputCode q m)
    (u v : List Bool) :
    SupportAdjacency (inputBits I) u v ↔
      ∃ a : Fin q, (supportSelectorOfTable (t36PositiveTable I.entries.entries)).step
        (wordSupport m u) a = wordSupport m v := by
  unfold SupportAdjacency
  rw [letterCount_inputBits, matrixDimension_inputBits]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    ext j
    rw [column_iff I u ⟨a, ha⟩ j]
    simpa only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] using
      (h j.val j.isLt).symm
  · rintro ⟨a, h⟩
    refine ⟨a.val, a.isLt, ?_⟩
    intro j hj
    have hj' := column_iff I u a ⟨j, hj⟩
    rw [h] at hj'
    simpa only [wordSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hj'

private abbrev supportStep {q m : ℕ} (I : T36InputCode q m) :=
  Step (guard (supportAdjacencyBool (inputBits I)) (fun _ => true)) m

private theorem supportStep_selector {q m : ℕ} (I : T36InputCode q m)
    {u v : List Bool} (h : supportStep I u v) :
    (supportSelectorOfTable (t36PositiveTable I.entries.entries)).Reaches
      (wordSupport m u) (wordSupport m v) := by
  have he : SupportAdjacency (inputBits I) u v := by
    have ht := h.2.2
    change supportAdjacencyBool (inputBits I) u v = true at ht
    exact (supportAdjacencyBool_true_iff _ _ _).mp ht
  obtain ⟨a, ha⟩ := (supportAdjacency_inputBits I u v).mp he
  exact ⟨[a], ha⟩

private theorem supportPath_selector {q m : ℕ} (I : T36InputCode q m)
    {u v : List Bool} (h : Relation.ReflTransGen (supportStep I) u v) :
    (supportSelectorOfTable (t36PositiveTable I.entries.entries)).Reaches
      (wordSupport m u) (wordSupport m v) := by
  induction h with
  | refl => exact Selector.Reaches.refl _ _
  | tail _ hs ih => exact ih.trans (supportStep_selector I hs)

private theorem supportWord_step {q m : ℕ} (I : T36InputCode q m)
    (E : Finset (Fin m)) (a : Fin q) :
    supportStep I (supportWord E)
      (supportWord ((supportSelectorOfTable (t36PositiveTable I.entries.entries)).step E a)) := by
  refine ⟨supportWord_length E, supportWord_length _, ?_⟩
  change supportAdjacencyBool (inputBits I) (supportWord E)
    (supportWord ((supportSelectorOfTable (t36PositiveTable I.entries.entries)).step E a)) = true
  apply (supportAdjacencyBool_true_iff _ _ _).mpr
  apply (supportAdjacency_inputBits I _ _).mpr
  exact ⟨a, by simp⟩

private theorem selector_run_supportPath {q m : ℕ} (I : T36InputCode q m)
    (E : Finset (Fin m)) (w : List (Fin q)) :
    Relation.ReflTransGen (supportStep I) (supportWord E)
      (supportWord ((supportSelectorOfTable (t36PositiveTable I.entries.entries)).run E w)) := by
  induction w generalizing E with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih =>
    exact (Relation.ReflTransGen.single (supportWord_step I E a)).trans
      (ih ((supportSelectorOfTable (t36PositiveTable I.entries.entries)).step E a))

private theorem supportSource_inputBits {q m : ℕ} (I : T36InputCode q m) :
    supportSource (inputBits I) = supportWord (Finset.univ : Finset (Fin m)) := by
  apply List.ext_getElem
  · simp [supportSource]
  · intro i hi hi'
    simp [supportSource, supportWord]

private theorem supportTarget_inputBits {q m : ℕ} (I : T36InputCode q m) :
    supportTarget (inputBits I) = supportWord (∅ : Finset (Fin m)) := by
  apply List.ext_getElem
  · simp [supportTarget]
  · intro i hi hi'
    simp [supportTarget, supportWord]

/-- The fixed upstream polynomial-space support machine computes the certified
Case 0 flag on every certified input encoding. -/
theorem supportReachable_inputBits {q m : ℕ} (I : T36InputCode q m) :
    supportReachable (inputBits I) = (t36ExactFlags I).caseZero := by
  classical
  rw [← (Classifier.t36BoundedReduction I).2.2.2.1]
  apply Bool.eq_iff_iff.mpr
  unfold supportReachable
  simp only [decide_eq_true_eq, LeanCanny.Computation.ImplicitGraph.Reachable,
    eq_self, true_and, matrixDimension_inputBits, supportSource_inputBits, supportTarget_inputBits]
  rw [Classifier.caseZeroViaSupports, Classifier.packedSupportLayer_eq, Classifier.readSupportBit_correct,
    decide_eq_true_eq, Classifier.mem_saturatedSupportLayer_iff]
  constructor
  · intro h
    simpa only [wordSupport_supportWord] using supportPath_selector I h
  · rintro ⟨w, hw⟩
    simpa only [hw] using
      selector_run_supportPath I (Finset.univ : Finset (Fin m)) w

end Agafonov.MatrixNormality.ClassifierMachine
