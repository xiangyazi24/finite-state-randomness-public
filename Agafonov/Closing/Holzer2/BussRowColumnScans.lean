module
public import Agafonov.Closing.Holzer2.BussBitScan
public import Agafonov.Closing.Holzer2.BussControlResume
public import Agafonov.Closing.Holzer2.BussFiniteTests
@[expose] public section

/-!
# Finite scans of the row and column fields

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. A bit is
counted in the low portion only once the next bit has been read.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Tests maintained while scanning a little-endian field. The checked
cutoff represents the prefix before the most recently read bit. -/
structure BussFieldMetadata where
  isZero : Bool
  allOnes : Bool
  last : Option Bool
  cutoff : Fin 3 × Fin 3
  deriving Fintype

-- The scans use the equivalence laws without evaluating the finite enumeration.
attribute [irreducible] instFintypeBussFieldMetadata

/-- The high flag is the last bit, with false for an empty field. -/
def BussFieldMetadata.high (s : BussFieldMetadata) : Bool := s.last.getD false

/-- The low value saturated at two. -/
def BussFieldMetadata.lowValue (s : BussFieldMetadata) : Fin 3 := s.cutoff.1

/-- Test whether the low portion represents zero. -/
def BussFieldMetadata.lowZero (s : BussFieldMetadata) : Bool := decide (s.lowValue.val = 0)

def fieldMetadataInitial : BussFieldMetadata := ⟨true, true, none, (0, 1)⟩

def fieldMetadataCommit (s : BussFieldMetadata) : Fin 3 × Fin 3 :=
  match s.last with
  | none => s.cutoff
  | some b => bussFiniteCutoffStep 2 s.cutoff b

def fieldMetadataStep (s : BussFieldMetadata) (b : Bool) : BussFieldMetadata :=
  ⟨s.isZero && !b, s.allOnes && b, some b, fieldMetadataCommit s⟩

/-- The metadata recorded by the finite scan of one field. -/
def bussFieldMetadata (bits : List Bool) : BussFieldMetadata :=
  bits.foldl fieldMetadataStep fieldMetadataInitial

private theorem fieldMetadata_snoc (bits : List Bool) (b : Bool) :
    bussFieldMetadata (bits ++ [b]) = fieldMetadataStep (bussFieldMetadata bits) b := by
  rewrite [bussFieldMetadata, List.foldl_append]
  rfl

private theorem fieldMetadataCommit_eq (bits : List Bool) :
    fieldMetadataCommit (bussFieldMetadata bits) = bits.foldl (bussFiniteCutoffStep 2) (0, 1) := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bits b ih =>
      rw [fieldMetadata_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change bussFiniteCutoffStep 2 (fieldMetadataCommit (bussFieldMetadata bits)) b = _
      rw [ih]

private theorem fieldMetadata_cutoff (bits : List Bool) :
    (bussFieldMetadata bits).cutoff = bits.dropLast.foldl (bussFiniteCutoffStep 2) (0, 1) := by
  induction bits using List.reverseRecOn with
  | nil => rfl
  | append_singleton bits b _ =>
      rw [fieldMetadata_snoc, List.dropLast_concat]
      exact fieldMetadataCommit_eq bits

private theorem fieldMetadata_flags (bits : List Bool) :
    (bussFieldMetadata bits).isZero = bits.all (fun b => !b) ∧
    (bussFieldMetadata bits).allOnes = bits.all id ∧
    (bussFieldMetadata bits).last = bits.getLast? := by
  induction bits using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton bits b ih =>
      rw [fieldMetadata_snoc, List.getLast?_concat]
      refine ⟨?_, ?_, rfl⟩
      · change ((bussFieldMetadata bits).isZero && !b) = _
        rewrite [ih.1, List.all_append]
        change (bits.all (fun x => !x) && !b) = (bits.all (fun x => !x) && (!b && true))
        rw [Bool.and_true]
      · change ((bussFieldMetadata bits).allOnes && b) = _
        rewrite [ih.2.1, List.all_append]
        change (bits.all id && b) = (bits.all id && (b && true))
        rw [Bool.and_true]

private theorem fieldAllZero_eq (bits : List Bool) :
    bits.all (fun b => !b) = decide (bussLowValue bits = 0) := by
  induction bits with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [bussLowValue, ih]

/-- The finite fold tests the entire field for zero and all ones, and
tests only the prefix preceding the high bit for its truncated value. -/
theorem bussFieldMetadata_spec (bits : List Bool) :
    let s := bussFieldMetadata bits
    s.isZero = decide (bussLowValue bits = 0) ∧
    s.allOnes = bits.all id ∧ s.last = bits.getLast? ∧
    s.high = bits.getLast?.getD false ∧
    s.lowZero = decide (bussLowValue bits.dropLast = 0) ∧
    s.lowValue.val = min 2 (bussLowValue bits.dropLast) := by
  obtain ⟨hz, ho, hl⟩ := fieldMetadata_flags bits
  have hv : (bussFieldMetadata bits).lowValue.val = min 2 (bussLowValue bits.dropLast) := by
    change (bussFieldMetadata bits).cutoff.1.val = _
    rw [fieldMetadata_cutoff]
    exact (bussFiniteCutoff_spec 2 bits.dropLast).1
  refine ⟨hz.trans (fieldAllZero_eq bits), ho, hl, congrArg (fun x => x.getD false) hl, ?_, hv⟩
  change decide ((bussFieldMetadata bits).lowValue.val = 0) = _
  rw [hv]
  have hmin : min 2 (bussLowValue bits.dropLast) = 0 ↔ bussLowValue bits.dropLast = 0 := by
    by_cases h : 2 ≤ bussLowValue bits.dropLast
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right (by omega)]
  simp only [hmin]

noncomputable section

abbrev PositionHeads := Fin 9 → ℕ
abbrev PositionCells := Fin 9 → ℕ → Option (Bool ⊕ Fin 1)
abbrev PositionPair := BussFieldMetadata × BussFieldMetadata

def rowMetadataStep (s : PositionPair) (b : Bool) : PositionPair :=
  (s.1, fieldMetadataStep s.2 b)

abbrev columnRoutine : BussRoutine 1 7 (Fintype.card (Bool × BussFieldMetadata)) :=
  bussBitScan 5 (fun _ => fieldMetadataInitial) fieldMetadataStep (fun _ => false)

abbrev rowRoutine : BussRoutine 1 7 (Fintype.card (Bool × PositionPair)) :=
  bussBitScan 6 (fun _ => (fieldMetadataInitial, fieldMetadataInitial)) rowMetadataStep
    (fun _ => false)

def positionHandoff (_ : Option Bool) (s : Fin (Fintype.card (Bool × BussFieldMetadata))) :
    Fin (Fintype.card (Bool × PositionPair)) :=
  bussBitScanCode PositionPair
    (false, ((bussBitScanCode BussFieldMetadata).symm s).2, fieldMetadataInitial)

/-- Scan the column and row fields on tapes five and six. -/
abbrev bussRowColumnScan : HolzerLogtimeMachine :=
  bussControlCompose columnRoutine rowRoutine positionHandoff

def columnAt (heads : PositionHeads) (cells : PositionCells) (pos : ℕ)
    (halted : Bool) (s : BussFieldMetadata) : HolzerLogtimeConfig columnRoutine.toMachine :=
  bussBitScanConfig 5 (fun _ => fieldMetadataInitial) fieldMetadataStep (fun _ => false)
    (Function.update heads 6 0) cells pos halted s

def bussRowScanAt (heads : PositionHeads) (cells : PositionCells) (pos : ℕ)
    (halted : Bool) (s : PositionPair) : HolzerLogtimeConfig rowRoutine.toMachine :=
  bussBitScanConfig 6 (fun _ => (fieldMetadataInitial, fieldMetadataInitial)) rowMetadataStep
    (fun _ => false) heads cells pos halted s

/-- Both position heads start at the origins of their fields. -/
def bussRowColumnScanEntry (candidate : Option Bool) (heads : Fin 9 → ℕ)
    (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) : HolzerLogtimeConfig bussRowColumnScan :=
  bussControlComposeLeft columnRoutine rowRoutine positionHandoff candidate
    (columnAt heads cells 0 false fieldMetadataInitial)

/-- Both position heads are at their terminating blanks and the two
metadata values are held in the stopped control. -/
def bussRowColumnScanExit (candidate : Option Bool) (heads : Fin 9 → ℕ)
    (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row : List Bool) :
    HolzerLogtimeConfig bussRowColumnScan :=
  let z := columnAt heads cells column.length true (bussFieldMetadata column)
  bussControlComposeRight columnRoutine rowRoutine positionHandoff candidate
    (bussRowScanAt z.head cells row.length true (bussFieldMetadata column, bussFieldMetadata row))

/-- Decode the finished column and row metadata in that order. -/
def bussRowColumnScanResult (s : Fin bussRowColumnScan.control) :
    Option (BussFieldMetadata × BussFieldMetadata) :=
  (bussControlComposeRightState columnRoutine rowRoutine positionHandoff s).bind fun q =>
    let r := (bussBitScanCode PositionPair).symm q
    if r.1 then some r.2 else none

private theorem rowMetadataFold (bits : List Bool) (column row : BussFieldMetadata) :
    bits.foldl rowMetadataStep (column, row) = (column, bits.foldl fieldMetadataStep row) := by
  induction bits generalizing row with
  | nil => rfl
  | cons b bits ih => exact ih (fieldMetadataStep row b)

private theorem positionRestart (candidate : Option Bool) (heads : PositionHeads)
    (cells : PositionCells) (column : List Bool) :
    let s := bussFieldMetadata column
    let z := columnAt heads cells column.length true s
    bussControlRestart rowRoutine positionHandoff candidate z =
      bussRowScanAt z.head cells 0 false (s, fieldMetadataInitial) := by
  let s := bussFieldMetadata column
  let z := columnAt heads cells column.length true s
  have hz : z.head 6 = 0 := by
    change Function.update (Function.update heads 6 0) 5 column.length (6 : Fin 9) = 0
    rw [Function.update_of_ne (by decide : (6 : Fin 9) ≠ 5), Function.update_self]
  have hh : Function.update z.head 6 0 = z.head := by
    rw [← hz]
    exact Function.update_eq_self _ _
  have hc : positionHandoff candidate z.state =
      bussBitScanCode PositionPair (false, s, fieldMetadataInitial) := by
    exact congrArg (fun p : Bool × BussFieldMetadata =>
      bussBitScanCode PositionPair (false, p.2, fieldMetadataInitial))
      ((bussBitScanCode BussFieldMetadata).symm_apply_apply (true, s))
  refine bussConfig_eq ?_ ?_ ?_
  · exact hc
  · exact hh.symm
  · rfl

/-- The exact time is the sum of both widths plus their blank reads
and the stationary dispatch between the scans. -/
theorem bussRowColumnScan_continue (w : List Bool) (time : ℕ) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row : List Bool)
    (hcolumn : ∀ k ≤ column.length, cells 5 k = column[k]?.map Sum.inl)
    (hrow : ∀ k ≤ row.length, cells 6 k = row[k]?.map Sum.inl) :
    bussContinue bussRowColumnScan w time (some (bussRowColumnScanEntry candidate heads cells))
        (column.length + row.length + 3) =
      some (bussRowColumnScanExit candidate heads cells column row) := by
  let z₀ := columnAt heads cells 0 false fieldMetadataInitial
  let z := columnAt heads cells column.length true (bussFieldMetadata column)
  let v := bussRowScanAt z.head cells row.length true (bussFieldMetadata column, bussFieldMetadata row)
  have hc : bussContinue columnRoutine.toMachine w time (some z₀) (column.length + 1) = some z := by
    have h := bussBitScan_continue (T := 7) 5 (fun _ => fieldMetadataInitial) fieldMetadataStep
      (fun _ => false)
      w time column (Function.update heads 6 0) cells 0 fieldMetadataInitial
      (by simpa only [Nat.zero_add] using hcolumn)
    exact h.trans (congrArg (fun p => some (columnAt heads cells p true
      (bussFieldMetadata column))) (Nat.zero_add _))
  have hb : holzerLogtimeAction columnRoutine.toMachine w (time + (column.length + 1)) z = none :=
    bussBitScan_blocked (T := 7) 5 (fun _ => fieldMetadataInitial) fieldMetadataStep (fun _ => false)
      w (time + (column.length + 1)) (Function.update heads 6 0) cells column.length
      (bussFieldMetadata column)
  have hr : bussContinue rowRoutine.toMachine w (time + (column.length + 1) + 1)
      (some (bussControlRestart rowRoutine positionHandoff candidate z)) (row.length + 1) =
      some v := by
    have h := bussBitScan_continue (T := 7) 6 (fun _ => (fieldMetadataInitial, fieldMetadataInitial))
      rowMetadataStep (fun _ => false) w (time + (column.length + 1) + 1) row z.head cells 0
      (bussFieldMetadata column, fieldMetadataInitial) (by simpa only [Nat.zero_add] using hrow)
    calc
      _ = bussContinue rowRoutine.toMachine w (time + (column.length + 1) + 1)
          (some (bussRowScanAt z.head cells 0 false (bussFieldMetadata column, fieldMetadataInitial)))
          (row.length + 1) :=
        congrArg (fun a => bussContinue rowRoutine.toMachine w (time + (column.length + 1) + 1)
          (some a) (row.length + 1)) (positionRestart candidate heads cells column)
      _ = _ := h.trans (congrArg₂ (fun p s => some (bussRowScanAt z.head cells p true s))
        (Nat.zero_add _) (rowMetadataFold row (bussFieldMetadata column) fieldMetadataInitial))
  rw [show column.length + row.length + 3 = (column.length + 1) + 1 + (row.length + 1) by omega]
  exact bussControlCompose_continue columnRoutine rowRoutine positionHandoff w candidate time
    (column.length + 1) (row.length + 1) z₀ z v hc hb hr

/-- The final configuration is blocked at any absolute time. -/
theorem bussRowColumnScanExit_blocked (w : List Bool) (time : ℕ) (candidate : Option Bool)
    (heads : Fin 9 → ℕ) (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row : List Bool) :
    holzerLogtimeAction bussRowColumnScan w time
      (bussRowColumnScanExit candidate heads cells column row) = none := by
  let z := columnAt heads cells column.length true (bussFieldMetadata column)
  exact bussControlComposeRight_blocked columnRoutine rowRoutine positionHandoff w candidate time _
    (bussBitScan_blocked (T := 7) 6 (fun _ => (fieldMetadataInitial, fieldMetadataInitial))
      rowMetadataStep (fun _ => false) w time z.head cells row.length
      (bussFieldMetadata column, bussFieldMetadata row))

/-- The two decoded controls satisfy the one-field metadata specification. -/
theorem bussRowColumnScanExit_result (candidate : Option Bool) (heads : Fin 9 → ℕ)
    (cells : Fin 9 → ℕ → Option (Bool ⊕ Fin 1)) (column row : List Bool) :
    bussRowColumnScanResult (bussRowColumnScanExit candidate heads cells column row).state =
      some (bussFieldMetadata column, bussFieldMetadata row) := by
  let s : PositionPair := (bussFieldMetadata column, bussFieldMetadata row)
  let z := columnAt heads cells column.length true s.1
  let v := bussRowScanAt z.head cells row.length true s
  let observe (p : Bool × PositionPair) : Option PositionPair :=
    if p.1 then some p.2 else none
  let decode (q : Fin (Fintype.card (Bool × PositionPair))) : Option PositionPair :=
    observe ((bussBitScanCode PositionPair).symm q)
  have hstate := bussControlComposeRightState_config columnRoutine rowRoutine positionHandoff candidate v
  have hdecode : (bussBitScanCode PositionPair).symm v.state = (true, s) :=
    (bussBitScanCode PositionPair).symm_apply_apply (true, s)
  calc
    _ = decode v.state := congrArg (fun q => q.bind decode) hstate
    _ = _ := congrArg observe hdecode


end

end Agafonov.Closing.Holzer2
