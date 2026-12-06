module
public import Agafonov.MatrixNormality.ClassifierQueries.Canny.Encoding
public import LeanCanny.ETR.EncodingFP
@[expose] public section

/-!
# Polynomial-time readers for the binary algebraic-input header

The finite input encoding stores two unary dimension fields and one tree
of entry payloads. The readers use the upstream polynomial-time balanced
bracket transducers on the actual bit strings, with no input promises.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.Encoding.Brackets Turing.MultiTapeTM
open Agafonov.MatrixNormality.ClassifierQueries

/-- The structurally identical upstream rose tree. -/
def nativeData : Canny.Data → LeanCanny.Data
  | .l xs => .l (xs.map nativeData)

/-- Both tree types have the same serialized representation. -/
theorem nativeData_bits (d : Canny.Data) : (nativeData d).toBits = d.toBits := by
  induction d using Canny.Data.inductionChildren with
  | node xs ih =>
    have h : (xs.map nativeData).map LeanCanny.Data.toBits = xs.map Canny.Data.toBits := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact ih x hx
    simp only [nativeData, LeanCanny.Data.toBits_l, Canny.Data.toBits_l, h]

@[simp] theorem nativeData_unary (n : ℕ) :
    nativeData (Canny.ETR.Codec.unary n) = LeanCanny.ETR.Codec.unary n := by
  simp [nativeData, Canny.ETR.Codec.unary, LeanCanny.ETR.Codec.unary, List.map_replicate]

@[simp] theorem firstChild_local (d : Canny.Data) (xs : List Canny.Data) :
    firstChild (Canny.Data.l (d :: xs)).toBits = d.toBits := by
  rw [← nativeData_bits (Canny.Data.l (d :: xs)), ← nativeData_bits d]
  simp only [nativeData, List.map_cons, firstChild_toBits]

@[simp] theorem remainingChildren_local (d : Canny.Data) (xs : List Canny.Data) :
    remainingChildren (Canny.Data.l (d :: xs)).toBits = (Canny.Data.l xs).toBits := by
  rw [← nativeData_bits (Canny.Data.l (d :: xs)), ← nativeData_bits (Canny.Data.l xs)]
  simp only [nativeData, List.map_cons, remainingChildren_toBits]

@[simp] theorem unaryValue_local (n : ℕ) :
    LeanCanny.ETR.Codec.unaryValue (Canny.ETR.Codec.unary n).toBits = n := by
  rw [← nativeData_bits (Canny.ETR.Codec.unary n), nativeData_unary,
    LeanCanny.ETR.Codec.unaryValue_toBits]

/-- Word containing the first unary dimension field. -/
def letterField : List Bool → List Bool := firstChild

/-- Word containing the second unary dimension field. -/
def dimensionField (bits : List Bool) : List Bool := firstChild (remainingChildren bits)

/-- Word containing the entry-payload tree. -/
def entriesField : List Bool → List Bool :=
  firstChild ∘ (remainingChildren ∘ remainingChildren)

theorem letterField_mem_FP : letterField ∈ FP := firstChild_mem_FP

theorem dimensionField_mem_FP : dimensionField ∈ FP :=
  mem_FP_comp remainingChildren_mem_FP firstChild_mem_FP

theorem entriesField_mem_FP : entriesField ∈ FP := by
  unfold entriesField
  have htail : (remainingChildren ∘ remainingChildren) ∈ FP :=
    mem_FP_comp (f := remainingChildren) (g := remainingChildren)
      remainingChildren_mem_FP remainingChildren_mem_FP
  exact mem_FP_comp (f := remainingChildren ∘ remainingChildren) (g := firstChild)
    htail firstChild_mem_FP

/-- Read the number of letters from a canonical header. Total on arbitrary strings. -/
def letterCount (bits : List Bool) : ℕ :=
  LeanCanny.ETR.Codec.unaryValue (letterField bits)

/-- Read the matrix dimension from a canonical header. Total on arbitrary strings. -/
def matrixDimension (bits : List Bool) : ℕ :=
  LeanCanny.ETR.Codec.unaryValue (dimensionField bits)

theorem letterCount_unary : UnaryFn letterCount :=
  LeanCanny.ETR.Codec.unaryValue_unary.comp letterField_mem_FP

theorem matrixDimension_unary : UnaryFn matrixDimension :=
  LeanCanny.ETR.Codec.unaryValue_unary.comp dimensionField_mem_FP

@[simp] theorem letterCount_header (q m : ℕ) (entries : Canny.Data) :
    letterCount (Canny.Data.l [Canny.ETR.Codec.unary q,
      Canny.ETR.Codec.unary m, entries]).toBits = q := by
  simp [letterCount, letterField]

@[simp] theorem matrixDimension_header (q m : ℕ) (entries : Canny.Data) :
    matrixDimension (Canny.Data.l [Canny.ETR.Codec.unary q,
      Canny.ETR.Codec.unary m, entries]).toBits = m := by
  simp [matrixDimension, dimensionField]

@[simp] theorem entriesField_header (q m : ℕ) (entries : Canny.Data) :
    entriesField (Canny.Data.l [Canny.ETR.Codec.unary q,
      Canny.ETR.Codec.unary m, entries]).toBits = entries.toBits := by
  simp [entriesField, Function.comp_apply]

/-- Reconstruct a three-child frame from the three physical readers. -/
def headerFrame (bits : List Bool) : List Bool :=
  wrap (letterField bits ++ dimensionField bits ++ entriesField bits)

theorem headerFrame_mem_FP : headerFrame ∈ FP :=
  mem_FP_comp (appendFn_mem_FP (appendFn_mem_FP letterField_mem_FP dimensionField_mem_FP)
    entriesField_mem_FP) wrap_mem_FP

/-- Syntactic header guard, not a validation of algebraic-entry contents or promises. -/
def CanonicalHeader (bits : List Bool) : Prop :=
  bits = headerFrame bits ∧
    LeanCanny.ETR.Codec.IsUnary (letterField bits) ∧
    LeanCanny.ETR.Codec.IsUnary (dimensionField bits) ∧ TreeCode (entriesField bits)

instance (bits : List Bool) : Decidable (CanonicalHeader bits) := by
  unfold CanonicalHeader
  infer_instance

/-- Checking the canonical outer frame and unary dimensions is a polynomial-time predicate. -/
theorem canonicalHeader_fppred : FPPred CanonicalHeader :=
  (stringEq_fppred id_mem_FP headerFrame_mem_FP).and
    ((LeanCanny.ETR.Codec.isUnary_fppred.comp letterField_mem_FP).and
      ((LeanCanny.ETR.Codec.isUnary_fppred.comp dimensionField_mem_FP).and
        (treeCode_fppred.comp entriesField_mem_FP)))

/-- Every certified input satisfies the polynomial-time outer-frame guard. -/
theorem canonicalHeader_header (q m : ℕ) (entries : Canny.Data) :
    CanonicalHeader (Canny.Data.l [Canny.ETR.Codec.unary q,
      Canny.ETR.Codec.unary m, entries]).toBits := by
  unfold CanonicalHeader headerFrame letterField dimensionField entriesField
  simp only [Function.comp_apply, firstChild_local, remainingChildren_local]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Canny.Data.toBits_l, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, wrap, List.append_assoc]
  · rw [← nativeData_bits (Canny.ETR.Codec.unary q), nativeData_unary]
    simp [LeanCanny.ETR.Codec.IsUnary]
  · rw [← nativeData_bits (Canny.ETR.Codec.unary m), nativeData_unary]
    simp [LeanCanny.ETR.Codec.IsUnary]
  · rw [← nativeData_bits entries]
    exact treeCode_toBits _

end Agafonov.MatrixNormality.ClassifierMachine
