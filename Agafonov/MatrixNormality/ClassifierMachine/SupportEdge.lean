module
public import Agafonov.MatrixNormality.ClassifierMachine.SupportRead
public import LeanCanny.Computation.PolyTimeQuantifiers
public import LeanCanny.Computation.ImplicitGraphPSPACE
@[expose] public section

/-! # Polynomial-time adjacency of the implicit support graph

A transition exists if some letter sends the current support to the
specified next support. Only the two width-m vertex words are present;
the graph's exponentially many vertices are never materialized.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.Encoding.Brackets Turing.MultiTapeTM
open Agafonov.MatrixNormality.ClassifierQueries

/-- The support adjacency condition in terms of literal bit words. -/
def SupportAdjacency (bits u v : List Bool) : Prop :=
  ∃ a < letterCount bits, ∀ j < matrixDimension bits,
    v[j]?.getD false = true ↔
      ∃ i < matrixDimension bits, u[i]?.getD false = true ∧
        PositiveSign (signQuery bits a i j)

def edgeSourceWord (z : List Bool) : List Bool := pairFst (pairSnd z)
def edgeTargetWord (z : List Bool) : List Bool := pairSnd (pairSnd z)

private theorem edgeSourceWord_mem_FP : edgeSourceWord ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

private theorem edgeTargetWord_mem_FP : edgeTargetWord ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

/-- From a query `pair (pair (pair edge a) j) i`, recover the edge packet. -/
private def edgeOfLeaf (z : List Bool) : List Bool :=
  pairFst (pairFst (pairFst z))

private def edgeOfColumn (z : List Bool) : List Bool :=
  pairFst (pairFst z)

private theorem edgeOfColumn_mem_FP : edgeOfColumn ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairFst_mem_FP

private theorem edgeOfLeaf_mem_FP : edgeOfLeaf ∈ FP :=
  mem_FP_comp (f := edgeOfColumn) (g := pairFst)
      edgeOfColumn_mem_FP pairFst_mem_FP

/-- Rearrange the nested loop indices into a sign-reader packet. -/
private def leafSignPacket (z : List Bool) : List Bool :=
  pair (pair (pair (pairFst (edgeOfLeaf z)) (pairSnd (edgeOfColumn z)))
    (pairSnd z)) (pairSnd (pairFst z))

private theorem leafSignPacket_mem_FP : leafSignPacket ∈ FP :=
  mem_FP_pair
    (mem_FP_pair (mem_FP_pair (mem_FP_comp edgeOfLeaf_mem_FP pairFst_mem_FP)
      (mem_FP_comp edgeOfColumn_mem_FP pairSnd_mem_FP)) pairSnd_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)

private theorem fppred_iff {p q : List Bool → Prop}
    (hp : FPPred p) (hq : FPPred q) : FPPred (fun z => p z ↔ q z) := by
  refine ((hp.not.or hq).and (hq.not.or hp)).of_iff ?_
  intro z
  tauto

/-- A physically computable adjacency test using three unary-bounded loops. -/
theorem supportAdjacency_fppred :
    FPPred (fun z => SupportAdjacency (pairFst z) (edgeSourceWord z) (edgeTargetWord z)) := by
  have hi : FPPred (fun z =>
      (edgeSourceWord (edgeOfLeaf z))[(pairSnd z).length]?.getD false = true ∧
      PositiveSign (leafSignPacket z)) :=
    (FPPred.getBit (mem_FP_comp edgeOfLeaf_mem_FP edgeSourceWord_mem_FP)
      (UnaryFn.length pairSnd_mem_FP)).and
      (positiveSign_fppred.comp leafSignPacket_mem_FP)
  have hmJ : UnaryFn (fun z => matrixDimension (pairFst (edgeOfColumn z))) :=
    matrixDimension_unary.comp (mem_FP_comp (f := edgeOfColumn) (g := pairFst)
      edgeOfColumn_mem_FP pairFst_mem_FP)
  have hExists := FPPred.exists_lt hmJ hi
  have hTarget : FPPred (fun z =>
      (edgeTargetWord (edgeOfColumn z))[(pairSnd z).length]?.getD false = true) :=
    FPPred.getBit (mem_FP_comp (f := edgeOfColumn) (g := edgeTargetWord)
      edgeOfColumn_mem_FP edgeTargetWord_mem_FP)
      (UnaryFn.length pairSnd_mem_FP)
  have hEq := fppred_iff hTarget hExists
  have hmA : UnaryFn (fun z => matrixDimension (pairFst (pairFst z))) :=
    matrixDimension_unary.comp edgeOfColumn_mem_FP
  have hColumns := FPPred.forall_lt hmA hEq
  have hLetters := FPPred.exists_lt
    (letterCount_unary.comp pairFst_mem_FP) hColumns
  refine hLetters.of_iff fun z => ?_
  simp only [SupportAdjacency, edgeOfLeaf, edgeOfColumn, leafSignPacket, signQuery,
    pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The literal bit adjacency predicate is decidable by finite scans. -/
def supportAdjacencyBool (bits u v : List Bool) : Bool :=
  (List.range (letterCount bits)).any fun a =>
    (List.range (matrixDimension bits)).all fun j =>
      v[j]?.getD false ==
        ((List.range (matrixDimension bits)).any fun i =>
          u[i]?.getD false && decide (PositiveSign (signQuery bits a i j)))

@[simp] theorem supportAdjacencyBool_true_iff (bits u v : List Bool) :
    supportAdjacencyBool bits u v = true ↔ SupportAdjacency bits u v := by
  simp only [supportAdjacencyBool, SupportAdjacency, List.any_eq_true,
    List.all_eq_true, List.mem_range, beq_iff_eq]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact Bool.eq_iff_iff.trans (iff_congr Iff.rfl (by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true_iff, decide_eq_true_eq]))

/-- The support edge is computed by a fixed polynomial-time machine
using the standard typed encoding of input and endpoint words. -/
theorem supportEdge_computable :
    ComputableTidilyInPolyTime
      (fun p : List Bool × List Bool × List Bool =>
        supportAdjacencyBool p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits)) encBool := by
  let e := encPair encBits (encPair encBits encBits)
  have hp := ComputableTidilyInPolyTime.fst encBits (encPair encBits encBits)
  have hr := ComputableTidilyInPolyTime.snd encBits (encPair encBits encBits)
  have hpack : ComputableTidilyInPolyTime
      (fun p : List Bool × List Bool × List Bool => pair p.1 (pair p.2.1 p.2.2)) e encBits :=
    pair_computable hp (pair_computable hr.fst' hr.snd')
  classical
  have h := supportAdjacency_fppred.computable.comp hpack
  refine h.of_enc_eq fun p => ?_
  have he : decide (SupportAdjacency p.1 p.2.1 p.2.2) =
      supportAdjacencyBool p.1 p.2.1 p.2.2 :=
    Bool.eq_iff_iff.mpr (by simp)
  simp only [Function.comp_apply, edgeSourceWord, edgeTargetWord, pairFst_pair, pairSnd_pair, he]

/-- Bit-vector support graph source, listing every index in the parsed dimension. -/
def supportSource (bits : List Bool) : List Bool :=
  List.replicate (matrixDimension bits) true

/-- Bit-vector support graph target, listing no index. -/
def supportTarget (bits : List Bool) : List Bool :=
  List.replicate (matrixDimension bits) false

/-- Uniform polyspace reachability of the parsed support graph, total on arbitrary strings. -/
noncomputable def supportReachable (bits : List Bool) : Bool := by
  classical
  exact decide (LeanCanny.Computation.ImplicitGraph.Reachable (supportAdjacencyBool bits)
    (fun _ => true) (matrixDimension bits) (supportSource bits) (supportTarget bits))

/-- Physical polynomial-space computation of the implicit support reachability bit.
In particular, no time bound for the support scan is needed. -/
theorem supportReachable_computable :
    ComputableInPolySpace supportReachable encBits encBool := by
  classical
  exact LeanCanny.Computation.ImplicitGraph.reachable_computable
    (.of_tidyPolyTime supportEdge_computable)
    (.of_tidyPolyTime (ComputableTidilyInPolyTime.const true))
    matrixDimension_unary
    (.of_tidyPolyTime (matrixDimension_unary.replicate_mem_FP true))
    (.of_tidyPolyTime (matrixDimension_unary.replicate_mem_FP false))
    (fun _ => by simp [supportSource]) (fun _ => by simp [supportTarget])

end Agafonov.MatrixNormality.ClassifierMachine
