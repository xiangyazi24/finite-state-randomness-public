module
public import Agafonov.MatrixNormality.ClassifierMachine.InputHeader
public import LeanCanny.Computation.PolyTimeIteration
@[expose] public section

/-! # Polynomial-time random access to the row-major support table

An index is supplied in unary. The reader repeatedly drops the first
serialized child, then takes the next child. The loop is polynomially
bounded on malformed as well as well-formed bit strings.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.Encoding.Brackets Turing.MultiTapeTM
open Agafonov.MatrixNormality.ClassifierQueries

private theorem remainingChildren_length_le (bits : List Bool) :
    (remainingChildren bits).length ≤ bits.length + 2 := by
  simp [remainingChildren, wrap, afterNode, contents]
  omega

/-- The indexed reader's packet is a serialized tree and a unary index word. -/
def indexedChild (z : List Bool) : List Bool :=
  firstChild (remainingChildren^[(pairSnd z).length] (pairFst z))

/-- A fixed physical iteration certifies random access without parsing into an
unbounded dependent type. Its intermediate length grows by at most two bits. -/
theorem indexedChild_mem_FP : indexedChild ∈ FP := by
  have h := iterate_mem_FP_of_step_le remainingChildren_mem_FP
    pairFst_mem_FP pairSnd_mem_FP 2 (by
      intro z n _
      rw [Function.iterate_succ_apply']
      exact remainingChildren_length_le _)
  exact mem_FP_comp h firstChild_mem_FP

theorem indexedChild_pair_mem_FP {tree index : List Bool → List Bool}
    (htree : tree ∈ FP) (hindex : index ∈ FP) :
    (fun z => indexedChild (pair (tree z) (index z))) ∈ FP :=
  mem_FP_comp (f := fun z => pair (tree z) (index z)) (g := indexedChild)
    (mem_FP_pair htree hindex) indexedChild_mem_FP

/-- Access agrees with list indexing on the canonical encoding. -/
theorem indexedChild_local (xs : List Canny.Data) (i : ℕ) (hi : i < xs.length) :
    indexedChild (pair (Canny.Data.l xs).toBits (List.replicate i true)) =
      xs[i].toBits := by
  simp only [indexedChild, pairFst_pair, pairSnd_pair, List.length_replicate]
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons d ds => simp [firstChild_local]
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons d ds =>
      rw [Function.iterate_succ_apply, remainingChildren_local]
      exact ih ds (by simpa using hi)

/-- The packed sign-query coordinates use unary indices. -/
def signQuery (bits : List Bool) (a i j : ℕ) : List Bool :=
  pair (pair (pair bits (List.replicate a true)) (List.replicate i true))
    (List.replicate j true)

/-- The first component of `pair (pair (pair bits a) i) j` is the input. -/
def signInput (z : List Bool) : List Bool := pairFst (pairFst (pairFst z))

/-- The letter component of a sign query, in unary. -/
def signLetterIndex (z : List Bool) : List Bool := pairSnd (pairFst (pairFst z))

/-- The source-row component of a sign query, in unary. -/
def signSourceIndex (z : List Bool) : List Bool := pairSnd (pairFst z)

private theorem signInput_mem_FP : signInput ∈ FP :=
  mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairFst_mem_FP

private theorem signLetterIndex_mem_FP : signLetterIndex ∈ FP :=
  mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP

private theorem signSourceIndex_mem_FP : signSourceIndex ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairSnd_mem_FP

/-- Physical nested entry reader before choosing one of the four fields. -/
def entryWord (z : List Bool) : List Bool :=
  let matrices := entriesField (signInput z)
  let matrix := indexedChild (pair matrices (signLetterIndex z))
  let row := indexedChild (pair matrix (signSourceIndex z))
  indexedChild (pair row (pairSnd z))

/-- Read the fourth child of the requested entry record. -/
def signWord (z : List Bool) : List Bool :=
  indexedChild (pair (entryWord z) (List.replicate 3 true))

-- These named stages keep the function arguments syntactically identical in
-- each FP certificate. The mathematical definition of signWord stays unchanged.
private def signMatrices : List Bool → List Bool := entriesField ∘ signInput

private theorem signMatrices_mem_FP : signMatrices ∈ FP := by
  unfold signMatrices
  exact mem_FP_comp (f := signInput) (g := entriesField)
    signInput_mem_FP entriesField_mem_FP

private def signMatrix : List Bool → List Bool := fun z =>
  indexedChild (pair (signMatrices z) (signLetterIndex z))

private theorem signMatrix_mem_FP : signMatrix ∈ FP := by
  unfold signMatrix
  exact indexedChild_pair_mem_FP (tree := signMatrices) (index := signLetterIndex)
    signMatrices_mem_FP signLetterIndex_mem_FP

private def signRow : List Bool → List Bool := fun z =>
  indexedChild (pair (signMatrix z) (signSourceIndex z))

private theorem signRow_mem_FP : signRow ∈ FP := by
  unfold signRow
  exact indexedChild_pair_mem_FP (tree := signMatrix) (index := signSourceIndex)
    signMatrix_mem_FP signSourceIndex_mem_FP

private def signEntry : List Bool → List Bool := fun z =>
  indexedChild (pair (signRow z) (pairSnd z))

private theorem signEntry_mem_FP : signEntry ∈ FP := by
  unfold signEntry
  exact indexedChild_pair_mem_FP (tree := signRow) (index := pairSnd)
    signRow_mem_FP pairSnd_mem_FP

theorem entryWord_mem_FP : entryWord ∈ FP := by
  refine mem_FP_of_eq (f := signEntry) (g := entryWord) signEntry_mem_FP (fun z => ?_)
  simp only [entryWord, signEntry, signRow, signMatrix, signMatrices, Function.comp_apply]

theorem signWord_mem_FP : signWord ∈ FP := by
  unfold signWord
  exact indexedChild_pair_mem_FP (tree := entryWord) (index := fun _ => List.replicate 3 true)
    entryWord_mem_FP (constFn_mem_FP _)

/-- Exact recognition of the positive-sign tag on the physically read field. -/
def PositiveSign (z : List Bool) : Prop :=
  signWord z = (LeanCanny.ETR.Codec.unary 2).toBits

instance (z : List Bool) : Decidable (PositiveSign z) := by
  unfold PositiveSign
  infer_instance

theorem positiveSign_fppred : FPPred PositiveSign :=
  stringEq_fppred (a := signWord) (b := fun _ => (LeanCanny.ETR.Codec.unary 2).toBits)
    signWord_mem_FP (constFn_mem_FP _)

end Agafonov.MatrixNormality.ClassifierMachine
