module
public import Agafonov.MatrixNormality.ClassifierMachine.InputHeader
public import LeanCanny.ETR.NumericLiteralFP
public import LeanCanny.ETR.TermSumFP
public import LeanCanny.Encoding.FormulaConjunctionWriter
@[expose] public section

/-! # Certified writers for finite arithmetic-expression and formula families

Each writer denotes a family on literal input words and carries the
upstream finite-machine polynomial-time certificate for its serialization.
Nested finite loops append one unary counter to the input packet.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.ETR LeanCanny.Encoding.Brackets
open Turing.MultiTapeTM
open scoped BigOperators

abbrev Word := List Bool

structure NatWriter where
  value : Word → ℕ
  unary : UnaryFn value

namespace NatWriter

def constant (n : ℕ) : NatWriter := ⟨fun _ => n, UnaryFn.const n⟩

def add (a b : NatWriter) : NatWriter :=
  ⟨fun z => a.value z + b.value z, a.unary.add b.unary⟩

def mul (a b : NatWriter) : NatWriter :=
  ⟨fun z => a.value z * b.value z, a.unary.mul b.unary⟩

instance : Add NatWriter := ⟨add⟩
instance : Mul NatWriter := ⟨mul⟩

end NatWriter

/-- Recover the ancestor packet after forgetting n trailing unary coordinates. -/
def ancestor : ℕ → Word → Word
  | 0 => id
  | n+1 => fun z => ancestor n (pairFst z)

theorem ancestor_FP (n : ℕ) : ancestor n ∈ FP := by
  induction n with
  | zero => exact id_mem_FP
  | succ n ih => exact mem_FP_comp pairFst_mem_FP ih

def letters (depth : ℕ) : NatWriter :=
  ⟨fun z => letterCount (ancestor depth z), letterCount_unary.comp (ancestor_FP depth)⟩

def dimensions (depth : ℕ) : NatWriter :=
  ⟨fun z => matrixDimension (ancestor depth z), matrixDimension_unary.comp (ancestor_FP depth)⟩

def coordinate (depth : ℕ) : NatWriter :=
  ⟨fun z => (pairSnd (ancestor depth z)).length,
    UnaryFn.length (mem_FP_comp (ancestor_FP depth) pairSnd_mem_FP)⟩

structure TermWriter where
  value : Word → Term
  certified : (fun z => (value z).toData.toBits) ∈ FP

namespace TermWriter

def constant (n : ℤ) : TermWriter := ⟨fun _ => .const n, constFn_mem_FP _⟩

def natural (a : NatWriter) : TermWriter :=
  ⟨fun z => .const (a.value z : ℤ), Term.nat_toBits_mem_FP (BinaryFn.ofUnary a.unary)⟩

def var (a : NatWriter) : TermWriter :=
  ⟨fun z => .var (a.value z),
    mem_FP_of_eq (Term.variableBits_mem_FP a.unary) (fun _ => Term.variableBits_eq _)⟩

def add (a b : TermWriter) : TermWriter :=
  ⟨fun z => .add (a.value z) (b.value z),
    mem_FP_of_eq (Codec.taggedTwo_mem_FP 2 a.certified b.certified)
      (fun _ => (Term.add_toBits _ _).symm)⟩

def mul (a b : TermWriter) : TermWriter :=
  ⟨fun z => .mul (a.value z) (b.value z),
    mem_FP_of_eq (Codec.taggedTwo_mem_FP 3 a.certified b.certified)
      (fun _ => (Term.mul_toBits _ _).symm)⟩

def neg (a : TermWriter) : TermWriter := mul (constant (-1)) a
def sub (a b : TermWriter) : TermWriter := add a (neg b)

instance : Add TermWriter := ⟨add⟩
instance : Mul TermWriter := ⟨mul⟩
instance : Sub TermWriter := ⟨sub⟩

/-- A range sum assembled by the native term-list writer and physical sum compiler. -/
def rangeSum (n : NatWriter) (f : TermWriter) : TermWriter where
  value z := TermSum.accumulate ((List.range (n.value z)).map
    (fun i => f.value (pair z (List.replicate i true)))) (.const 0)
  certified := by
    have hforest := flatMap_range_mem_FP f.certified n.unary.mem_FP
    have hwrap := mem_FP_comp hforest wrap_mem_FP
    have h := mem_FP_comp hwrap TermSum.collapse_mem_FP
    refine mem_FP_of_eq h fun z => ?_
    let ts := (List.range (n.value z)).map (fun i => f.value (pair z (List.replicate i true)))
    have ht : wrap ((List.range (n.value z)).flatMap
        (fun i => (f.value (pair z (List.replicate i true))).toData.toBits)) =
        SumSquares.listBits ts := by
      simp [ts, SumSquares.listBits, Data.toBits_l, wrap, List.map_map,
        List.flatMap_map, List.flatten_eq_flatMap, Function.comp_def]
    simp only [Function.comp_apply, List.length_replicate, ht, TermSum.collapse_listBits, ts]

@[simp] theorem eval_constant (n : ℤ) (z : Word) (v : ℕ → ℝ) :
    ((constant n).value z).eval v = n := rfl

@[simp] theorem eval_natural (n : NatWriter) (z : Word) (v : ℕ → ℝ) :
    ((natural n).value z).eval v = (n.value z : ℝ) := by
  simp [natural, Term.eval]

@[simp] theorem eval_variable (n : NatWriter) (z : Word) (v : ℕ → ℝ) :
    ((var n).value z).eval v = v (n.value z) := rfl

@[simp] theorem eval_add (a b : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((a+b).value z).eval v = (a.value z).eval v + (b.value z).eval v := rfl

@[simp] theorem eval_mul (a b : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((a*b).value z).eval v = (a.value z).eval v * (b.value z).eval v := rfl

@[simp] theorem eval_sub (a b : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((a-b).value z).eval v = (a.value z).eval v - (b.value z).eval v := by
  change _ + ((-1 : ℤ) : ℝ) * _ = _ - _
  push_cast
  ring

@[simp] theorem eval_rangeSum (n : NatWriter) (f : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((rangeSum n f).value z).eval v =
      ∑ i : Fin (n.value z), (f.value (pair z (List.replicate i.val true))).eval v := by
  simp only [rangeSum, TermSum.eval_accumulate, Term.eval, Int.cast_zero,
    zero_add, List.map_map, Function.comp_def]
  have h : (List.range (n.value z)).map
      (fun i => (f.value (pair z (List.replicate i true))).eval v) =
      List.ofFn (fun i : Fin (n.value z) =>
        (f.value (pair z (List.replicate i.val true))).eval v) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [h, List.sum_ofFn]

end TermWriter

structure FormulaWriter where
  value : Word → Formula
  certified : (fun z => (value z).encode) ∈ FP

namespace FormulaWriter

def constant (p : Formula) : FormulaWriter := ⟨fun _ => p, constFn_mem_FP _⟩

def eqZero (a : TermWriter) : FormulaWriter :=
  ⟨fun z => .eqZero (a.value z),
    mem_FP_of_eq (Codec.taggedOne_mem_FP 1 a.certified)
      (fun _ => (Formula.eqZero_encode _).symm)⟩

def ltZero (a : TermWriter) : FormulaWriter :=
  ⟨fun z => .ltZero (a.value z),
    mem_FP_of_eq (Codec.taggedOne_mem_FP 2 a.certified)
      (fun _ => (Formula.ltZero_encode _).symm)⟩

def conj (a b : FormulaWriter) : FormulaWriter :=
  ⟨fun z => .and (a.value z) (b.value z),
    mem_FP_of_eq (Codec.taggedTwo_mem_FP 4 a.certified b.certified)
      (fun z => by simp [Formula.encode, Formula.toData, Codec.taggedTwo_toBits])⟩

/-- Unary range conjunction with certified machine output, including malformed inputs. -/
def rangeConj (n : NatWriter) (f : FormulaWriter) : FormulaWriter :=
  ⟨LeanCanny.Encoding.FormulaConjunctionWriter.rangeConjunction f.value n.value,
    LeanCanny.Encoding.FormulaConjunctionWriter.range_FP f.certified n.unary⟩

@[simp] theorem holds_eqZero (a : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((eqZero a).value z).Holds v ↔ (a.value z).eval v = 0 := Iff.rfl

@[simp] theorem holds_ltZero (a : TermWriter) (z : Word) (v : ℕ → ℝ) :
    ((ltZero a).value z).Holds v ↔ (a.value z).eval v < 0 := Iff.rfl

@[simp] theorem holds_conj (a b : FormulaWriter) (z : Word) (v : ℕ → ℝ) :
    ((conj a b).value z).Holds v ↔ (a.value z).Holds v ∧ (b.value z).Holds v := Iff.rfl

@[simp] theorem holds_rangeConj (n : NatWriter) (f : FormulaWriter) (z : Word) (v : ℕ → ℝ) :
    ((rangeConj n f).value z).Holds v ↔
      ∀ i : Fin (n.value z), (f.value (pair z (List.replicate i.val true))).Holds v := by
  simp only [rangeConj, LeanCanny.Encoding.FormulaConjunctionWriter.rangeConjunction,
    LeanCanny.Encoding.FormulaConjunctionWriter.holds]
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact h ⟨i, List.mem_range.mp hi⟩

end FormulaWriter

end Agafonov.MatrixNormality.ClassifierMachine
