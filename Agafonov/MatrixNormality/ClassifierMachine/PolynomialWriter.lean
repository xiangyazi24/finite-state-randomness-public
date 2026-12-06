module
public import LeanCanny.ETR.EncodingFP
public import LeanCanny.Encoding.DynamicTreeFold
public import LeanCanny.ETR.NNFFP
public import LeanCanny.ETR.TermView
@[expose] public section

/-! # Polynomial-time substitution of an entry-variable index in an integer tree

The original polynomial uses a variable leaf with no index and a unary
negation constructor. A bottom-up rose-tree machine replaces these by
the proper indexed ETR variable and a product by minus one. Integer
payloads are copied verbatim, not reinterpreted as expressions.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine.PolynomialWriter

open LeanCanny LeanCanny.ETR LeanCanny.Encoding
open LeanCanny.Encoding.Brackets Turing.MultiTapeTM

/-- Translation of a polynomial-data tree, with arbitrary malformed nodes
given a harmless default. This is a reference for the encoded machine. -/
def translate (k : ℕ) : Data → Data
  | .l [tag] =>
    if tag = Codec.unary 1 then (Term.var k).toData else (Term.const 0).toData
  | .l [tag, a] =>
    if tag = Codec.unary 0 then .l [tag, a]
    else if tag = Codec.unary 4 then NNF.two 3 (Term.const (-1)).toData (translate k a)
    else (Term.const 0).toData
  | .l [tag, a, b] =>
    if tag = Codec.unary 2 then NNF.two 2 (translate k a) (translate k b)
    else if tag = Codec.unary 3 then NNF.two 3 (translate k a) (translate k b)
    else (Term.const 0).toData
  | _ => (Term.const 0).toData

@[local simp] theorem unary_eq_iff (i j : ℕ) : Codec.unary i = Codec.unary j ↔ i = j := by
  constructor
  · intro h
    simpa using congrArg Codec.readUnary h
  · rintro rfl
    rfl

/-- The translation grows at most linearly in tree size and in the unary index. -/
theorem translate_size (k : ℕ) (d : Data) :
    (translate k d).size ≤ 30 * (k+1) * d.size := by
  induction d using Data.inductionChildren with
  | node xs ih =>
    rcases xs with _ | ⟨tag, _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩⟩
    · simp [translate, Term.dataSize_const_zero]; omega
    · simp only [translate]
      split <;> simp only [Term.dataSize_var, Term.dataSize_const_zero, Data.cons_size, Data.size_empty]
      all_goals nlinarith [Nat.zero_le k, Nat.zero_le tag.size]
    · have ha := ih a (by simp)
      simp only [translate]
      split
      · simp only [Data.cons_size, Data.size_empty]
        nlinarith
      · split
        · simp only [NNF.two_size, Term.dataSize_const_neg_one, Data.cons_size, Data.size_empty]
          nlinarith [Nat.zero_le k, Nat.zero_le tag.size]
        · simp only [Term.dataSize_const_zero, Data.cons_size, Data.size_empty]
          nlinarith
    · have ha := ih a (by simp)
      have hb := ih b (by simp)
      simp only [translate]
      split
      · simp only [NNF.two_size, Data.cons_size, Data.size_empty]
        nlinarith
      · split
        · simp only [NNF.two_size, Data.cons_size, Data.size_empty]
          nlinarith
        · simp only [Term.dataSize_const_zero, Data.cons_size, Data.size_empty]
          nlinarith
    · -- Even a malformed node has its two enclosing delimiter bits.
      have hs : 2 ≤ (Data.l (tag :: a :: b :: e :: rest)).size := by
        simp only [Data.cons_size]
        have htag := @Data.size_pos tag
        have hrest := @Data.size_pos (.l rest)
        omega
      simp only [translate, Term.dataSize_const_zero]
      exact (show 10 ≤ 30 * 1 * 2 by omega).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 30 (Nat.succ_le_succ (Nat.zero_le k))) hs)

/-- Each active frame contains its original children and translated children. -/
def frameCode (k : ℕ) (xs : List Data) : List Bool :=
  pair (Data.l xs).toBits (Data.l (xs.map (translate k))).toBits

def raw (frame : List Bool) := pairFst frame
def translated (frame : List Bool) := pairSnd frame

def IsVar (bits : List Bool) : Prop := bits = (Data.l [Codec.unary 1]).toBits
instance (bits : List Bool) : Decidable (IsVar bits) := by unfold IsVar; infer_instance

theorem isVar_fppred : FPPred IsVar :=
  stringEq_fppred id_mem_FP (constFn_mem_FP _)

/-- Complete one tree node using its two child lists. -/
def finish (k : ℕ) (frame : List Bool) : List Bool :=
  if IsVar (raw frame) then Term.variableBits k
  else if NNF.HasOne 0 (raw frame) then raw frame
  else if NNF.HasOne 4 (raw frame) then
    Codec.taggedTwo 3 (Term.const (-1)).toData.toBits (NNF.second (translated frame))
  else if NNF.HasTwo 2 (raw frame) then
    Codec.taggedTwo 2 (NNF.second (translated frame)) (NNF.third (translated frame))
  else if NNF.HasTwo 3 (raw frame) then
    Codec.taggedTwo 3 (NNF.second (translated frame)) (NNF.third (translated frame))
  else (Term.const 0).toData.toBits

/-- The index is stored in the undoubled second member of the original packet. -/
def index (packet : List Bool) : ℕ := (pairSnd packet).length

private theorem packetRaw_mem_FP : (fun p => raw (pairSnd p)) ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

private theorem packetOut_mem_FP : (fun p => translated (pairSnd p)) ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

private theorem packetSecond_mem_FP : (fun p => NNF.second (translated (pairSnd p))) ∈ FP := by
  have h : NNF.second ∈ FP := NNF.second_mem_FP
  exact mem_FP_comp (f := fun p => translated (pairSnd p)) (g := NNF.second)
    packetOut_mem_FP h

def packetTail (p : List Bool) : List Bool :=
  remainingChildren (translated (pairSnd p))

private theorem packetTail_mem_FP : packetTail ∈ FP :=
  mem_FP_of_eq (f := remainingChildren ∘ (fun p => translated (pairSnd p))) (g := packetTail)
    (mem_FP_comp (f := fun p => translated (pairSnd p)) (g := remainingChildren)
      packetOut_mem_FP remainingChildren_mem_FP) (fun _ => rfl)

def packetTailTail (p : List Bool) : List Bool :=
  remainingChildren (packetTail p)

private theorem packetTailTail_mem_FP : packetTailTail ∈ FP :=
  mem_FP_of_eq (f := remainingChildren ∘ packetTail) (g := packetTailTail)
    (mem_FP_comp (f := packetTail) (g := remainingChildren)
      packetTail_mem_FP remainingChildren_mem_FP) (fun _ => rfl)

/-- The third child is extracted physically by dropping two child records. -/
def packetThird : List Bool → List Bool := firstChild ∘ packetTailTail

private theorem packetThird_mem_FP : packetThird ∈ FP := by
  change (firstChild ∘ packetTailTail) ∈ FP
  exact mem_FP_comp (f := packetTailTail) (g := firstChild) packetTailTail_mem_FP firstChild_mem_FP

def finishPacket3 (p : List Bool) : List Bool :=
  if NNF.HasTwo 3 (raw (pairSnd p)) then
    Codec.taggedTwo 3 (NNF.second (translated (pairSnd p))) (packetThird p)
  else (Term.const 0).toData.toBits

private theorem finishPacket3_mem_FP : finishPacket3 ∈ FP :=
  ((NNF.hasTwo_fppred 3).comp packetRaw_mem_FP).ite_mem_FP
    (Codec.taggedTwo_mem_FP 3 packetSecond_mem_FP packetThird_mem_FP)
    (constFn_mem_FP (Term.const 0).toData.toBits)

def finishPacket2 (p : List Bool) : List Bool :=
  if NNF.HasTwo 2 (raw (pairSnd p)) then
    Codec.taggedTwo 2 (NNF.second (translated (pairSnd p))) (packetThird p)
  else finishPacket3 p

private theorem finishPacket2_mem_FP : finishPacket2 ∈ FP :=
  ((NNF.hasTwo_fppred 2).comp packetRaw_mem_FP).ite_mem_FP
    (Codec.taggedTwo_mem_FP 2 packetSecond_mem_FP packetThird_mem_FP) finishPacket3_mem_FP

def finishPacket4 (p : List Bool) : List Bool :=
  if NNF.HasOne 4 (raw (pairSnd p)) then
    Codec.taggedTwo 3 (Term.const (-1)).toData.toBits (NNF.second (translated (pairSnd p)))
  else finishPacket2 p

private theorem finishPacket4_mem_FP : finishPacket4 ∈ FP :=
  ((NNF.hasOne_fppred 4).comp packetRaw_mem_FP).ite_mem_FP
    (Codec.taggedTwo_mem_FP 3 (constFn_mem_FP (Term.const (-1)).toData.toBits) packetSecond_mem_FP)
    finishPacket2_mem_FP

def finishPacket0 (p : List Bool) : List Bool :=
  if NNF.HasOne 0 (raw (pairSnd p)) then raw (pairSnd p) else finishPacket4 p

private theorem finishPacket0_mem_FP : finishPacket0 ∈ FP :=
  ((NNF.hasOne_fppred 0).comp packetRaw_mem_FP).ite_mem_FP packetRaw_mem_FP finishPacket4_mem_FP

/-- Complete the node using the original packet's index and the certified
physical child extraction functions. -/
def finishPacket (p : List Bool) : List Bool :=
  if IsVar (raw (pairSnd p)) then Term.variableBits (index (pairFst p))
  else finishPacket0 p

theorem finishPacket_mem_FP : finishPacket ∈ FP := by
  have hk : UnaryFn (fun p => index (pairFst p)) :=
    (UnaryFn.length pairSnd_mem_FP).comp pairFst_mem_FP
  exact (isVar_fppred.comp packetRaw_mem_FP).ite_mem_FP
    (Term.variableBits_mem_FP hk) finishPacket0_mem_FP

/-- The physical packet computation implements the static node operation. -/
theorem finishPacket_eq_finish (p : List Bool) :
    finishPacket p = finish (index (pairFst p)) (pairSnd p) := by
  simp only [finishPacket, finishPacket0, finishPacket4, finishPacket2,
    finishPacket3, packetThird, Function.comp_apply, packetTailTail, packetTail, NNF.third, finish]

theorem finish_frame (k : ℕ) (xs : List Data) :
    finish k (frameCode k xs) = (translate k (.l xs)).toBits := by
  rcases xs with _ | ⟨tag, _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩⟩ <;>
    simp [finish, frameCode, raw, translated, IsVar, Data.toBits_injective.eq_iff,
      NNF.hasOne_toBits, NNF.hasTwo_toBits, NNF.one, NNF.two, NNF.second, NNF.third,
      translate, Term.variableBits, Codec.taggedOne_toBits, Codec.taggedTwo_toBits]
  all_goals split_ifs <;> rfl

/-- Static frame operation for reasoning about a fixed original index. -/
def merge (k : ℕ) (packet : List Bool) : List Bool :=
  let child := pairFst (pairSnd packet)
  let parent := pairSnd (pairSnd packet)
  pair (consNode (raw child) (raw parent))
    (consNode (finish k child) (translated parent))

/-- Actual frame operation, recovering the original index from the packet. -/
def mergePacket (packet : List Bool) : List Bool :=
  merge (index (pairFst packet)) packet

theorem mergePacket_mem_FP : mergePacket ∈ FP := by
  have hc := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hp := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hrc := mem_FP_comp hc pairFst_mem_FP
  have hrp := mem_FP_comp hp pairFst_mem_FP
  have htp := mem_FP_comp hp pairSnd_mem_FP
  have hfin := mem_FP_comp (mem_FP_pair pairFst_mem_FP hc) finishPacket_mem_FP
  refine mem_FP_of_eq (mem_FP_pair (consNode_mem_FP hrc hrp) (consNode_mem_FP hfin htp)) ?_
  intro p
  simp [mergePacket, merge, raw, translated, finishPacket_eq_finish]

theorem merge_frame (k : ℕ) (z : List Bool) (child parent : List Data) :
    merge k (pair z (pair (frameCode k child) (frameCode k parent))) =
      frameCode k (NNF.combine child parent) := by
  simp only [merge, pairFst_pair, pairSnd_pair, finish_frame]
  simp [frameCode, raw, translated, NNF.combine]

def emptyBits (_ : List Bool) : List Bool := frameCode 0 []

/-- On one fixed original input, the dynamic update is exactly the static update. -/
theorem update_index (z acc : List Bool) (b : Bool) :
    DynamicTreeFold.update emptyBits mergePacket b (pair z acc) =
      DynamicTreeFold.update emptyBits (merge (index z)) b (pair z acc) := by
  simp [DynamicTreeFold.update, mergePacket]

theorem frameCode_length_le (k : ℕ) (xs : List Data) :
    (frameCode k xs).length ≤ 40 * (k+1) * (Data.l xs).size := by
  have h : (Data.l (xs.map (translate k))).size ≤ 30*(k+1)*(Data.l xs).size := by
    induction xs with
    | nil => simp [Data.size_empty]; omega
    | cons d ds ih =>
      have hd := translate_size k d
      simp only [List.map_cons, Data.cons_size]
      nlinarith
  have hs : 2 ≤ (Data.l xs).size := by
    cases xs with
    | nil => exact le_of_eq Data.size_empty.symm
    | cons d ds =>
      rw [Data.cons_size]
      have hd := @Data.size_pos d
      have ht := @Data.size_pos (.l ds)
      omega
  simp only [frameCode, pair_length, Data.length_toBits]
  nlinarith

/-- A reference bound on every suffix stack, including malformed source words. -/
theorem run_length_le (k : ℕ) (t : List Bool) :
    (DynamicTreeFold.encode (frameCode k) (TreeFold.run [] NNF.combine t)).length ≤
      40*(k+1)*(7+6*t.length) := by
  have hg : ∀ child parent : List Data, (NNF.reference (NNF.combine child parent)).length ≤
      (NNF.reference child).length + (NNF.reference parent).length + 0 := by
    intro child parent
    simp [NNF.reference, NNF.combine, Data.cons_size]
  have hc := DynamicTreeFold.encode_length_le_mul (frameCode k) NNF.reference
    (40*(k+1)) (by omega)
    (fun xs => by simpa [NNF.reference] using frameCode_length_le k xs)
    (TreeFold.run [] NNF.combine t)
  have hr := DynamicTreeFold.run_encode_length_le ([] : List Data) NNF.combine
    NNF.reference 0 hg t
  simp only [NNF.reference, List.length_replicate, Data.size_empty] at hr
  exact hc.trans (Nat.mul_le_mul_left _ (by omega))

/-- Run the bracket-stack transducer with separate original and source packets.
The source is the first component; the original packet also carries the unary index. -/
def runEncoded (z : List Bool) : List Bool :=
  DynamicTreeFold.encode (frameCode (index z))
    (TreeFold.run [] NNF.combine (pairFst z))

theorem runEncoded_mem_FP : runEncoded ∈ FP := by
  let code : ℕ × Option (List (List Data)) → List Bool :=
    fun p => DynamicTreeFold.encode (frameCode p.1) p.2
  let g := fun z t => (index z, TreeFold.run ([] : List Data) NNF.combine t)
  let step := fun z acc b => DynamicTreeFold.update emptyBits mergePacket b (pair z acc)
  have hinit : (fun z => code (g z [])) ∈ FP := by
    refine mem_FP_of_eq (constFn_mem_FP (code (g [] []))) ?_
    intro z
    simp only [code, g, TreeFold.run_nil, DynamicTreeFold.encode,
      DynamicTreeFold.stackBits, frameCode, List.map_nil]
  have hp : ComputableTidilyInPolyTime
      (fun p : (List Bool × List Bool) × Bool => pair p.1.1 p.1.2)
      (encPair (encPair encBits encBits) encBool) encBits := by
    have h := ComputableTidilyInPolyTime.fst (encPair encBits encBits) encBool
    exact pair_computable h.fst' h.snd'
  have hb := ComputableTidilyInPolyTime.snd (encPair encBits encBits) encBool
  have hstep : ComputableTidilyInPolyTime
      (fun p : (List Bool × List Bool) × Bool => step p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encBool) encBits := by
    exact (hb.cond
      ((DynamicTreeFold.update_mem_FP (constFn_mem_FP _) mergePacket_mem_FP true).comp hp)
      ((DynamicTreeFold.update_mem_FP (constFn_mem_FP _) mergePacket_mem_FP false).comp hp)).of_enc_eq
      (fun p => by cases p.2 <;> rfl)
  have hcons : ∀ z t bit, step z (code (g z t)) bit = code (g z (bit::t)) := by
    intro z t bit
    change DynamicTreeFold.update emptyBits mergePacket bit
      (pair z (DynamicTreeFold.encode (frameCode (index z)) (TreeFold.run [] NNF.combine t))) = _
    rw [update_index]
    exact DynamicTreeFold.update_encode (fun _ => []) (fun _ => NNF.combine)
      (frameCode (index z)) emptyBits (merge (index z)) (fun _ => rfl)
      (merge_frame (index z)) z bit (TreeFold.run [] NNF.combine t)
  let bound := fun n : ℕ => 40*(n+1)*(7+6*n)
  have hbound : PolyBound bound :=
    ((PolyBound.const 40).mul (PolyBound.id.add (PolyBound.const 1))).mul
      ((PolyBound.const 7).add ((PolyBound.const 6).mul PolyBound.id))
  have hsize : ∀ z t, t <:+ pairFst z → (code (g z t)).length ≤ bound z.length := by
    intro z t ht
    have h := run_length_le (index z) t
    have hk := pairSnd_length_le z
    have hl := ht.length_le.trans (pairFst_length_le z)
    exact h.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 40 (Nat.succ_le_succ hk))
      (Nat.add_le_add_left (Nat.mul_le_mul_left 6 hl) 7))
  exact foldrEncodedWith_spec code (g := g) (step := step)
    id_mem_FP pairFst_mem_FP hinit hstep hcons
    (hbound.polyBounded (fun z : List Bool => z.length)) hsize

/-- Extract the first translated root from the finished stack. -/
def transform (z : List Bool) : List Bool :=
  firstChild (translated (pairFst ((runEncoded z).drop 1)))

theorem transform_mem_FP : transform ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp (drop_mem_FP runEncoded_mem_FP
    (UnaryFn.const 1)) pairFst_mem_FP) pairSnd_mem_FP) firstChild_mem_FP

theorem transform_toBits (d : Data) (k : ℕ) :
    transform (pair d.toBits (List.replicate k true)) = (translate k d).toBits := by
  simp [transform, runEncoded, index, TreeFold.run_toBits, NNF.foldData_identity,
    NNF.combine, DynamicTreeFold.encode, DynamicTreeFold.stackBits, frameCode, translated]

/-- Interpret the encoded transformation as a term, with grammar normalization
for arbitrary inputs. -/
noncomputable def term (z : List Bool) : Term := TermView.term (transform z)

theorem term_mem_FP : (fun z => (term z).toData.toBits) ∈ FP :=
  mem_FP_of_eq (mem_FP_comp transform_mem_FP TermView.normalize_mem_FP)
    (fun _ => TermView.normalize_eq_term _)

end Agafonov.MatrixNormality.ClassifierMachine.PolynomialWriter
