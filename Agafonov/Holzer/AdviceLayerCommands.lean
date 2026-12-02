import Agafonov.Holzer.BranchingProgram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

namespace Agafonov.Holzer

noncomputable section

/-- Finite commands for replaying one layer of a fixed-width branching
program (Holzer, 2002, Theorem 26). -/
inductive AdviceLayerCommand (C : ℕ) where
  | init (slot : Fin (C + 1))
  | update (table : Fin (C + 1) → Bool → Option (Fin (C + 1)))
  | finish (accepts : Fin (C + 1) → Bool)
  | nop

/-- Enumeration of all commands by a finite sum, used to obtain the
finite type structure. -/
def AdviceLayerCommand.ofSum {C : ℕ} :
    (Fin (C + 1) ⊕ ((Fin (C + 1) → Bool → Option (Fin (C + 1))) ⊕
      ((Fin (C + 1) → Bool) ⊕ Unit))) → AdviceLayerCommand C
  | .inl s => .init s
  | .inr (.inl t) => .update t
  | .inr (.inr (.inl a)) => .finish a
  | .inr (.inr (.inr _)) => .nop

instance (C : ℕ) : Fintype (AdviceLayerCommand C) := by
  classical
  exact Fintype.ofSurjective AdviceLayerCommand.ofSum (by
    intro c
    cases c with
    | init s => exact ⟨.inl s, rfl⟩
    | update t => exact ⟨.inr (.inl t), rfl⟩
    | finish a => exact ⟨.inr (.inr (.inl a)), rfl⟩
    | nop => exact ⟨.inr (.inr (.inr ())), rfl⟩)

/-- One extra block position is reserved beyond the one-hot command
positions, so every block not assigned to a command decodes to Nop. -/
def adviceLayerBlockLength (C : ℕ) : ℕ :=
  Fintype.card (AdviceLayerCommand C) + 1

/-- The one-hot position assigned to a command. -/
def adviceLayerCodePosition {C : ℕ} (command : AdviceLayerCommand C) :
    Fin (adviceLayerBlockLength C) :=
  ⟨(Fintype.equivFin (AdviceLayerCommand C) command).val, by
    have hi := (Fintype.equivFin (AdviceLayerCommand C) command).isLt
    simp [adviceLayerBlockLength]
    omega⟩

/-- A constant-length binary code: exactly one bit is set. -/
def adviceLayerCode {C : ℕ} (command : AdviceLayerCommand C) : List Bool :=
  List.ofFn (fun i : Fin (adviceLayerBlockLength C) =>
    decide (i = adviceLayerCodePosition command))

/-- The code is injective because its unique set bit records the
finite enumeration index of the command. -/
theorem adviceLayerCode_injective {C : ℕ} :
    Function.Injective (@adviceLayerCode C) := by
  classical
  intro a b hab
  have hpos : adviceLayerCodePosition a = adviceLayerCodePosition b := by
    apply Fin.ext
    change (Fintype.equivFin (AdviceLayerCommand C) a).val =
      (Fintype.equivFin (AdviceLayerCommand C) b).val
    by_contra hne
    let i := adviceLayerCodePosition a
    have hleft : (adviceLayerCode a).getD i.val false = true := by
      simp [adviceLayerCode, i]
    have hneq : i ≠ adviceLayerCodePosition b := by
      intro he
      apply hne
      have h2 := congrArg Fin.val he
      exact h2
    have hright : (adviceLayerCode b).getD i.val false = false := by
      simp [adviceLayerCode, i, hneq]
    have hget :=
      congrArg (fun xs : List Bool => xs.getD i.val false) hab
    rw [hleft, hright] at hget
    contradiction
  have hindex :
      Fintype.equivFin (AdviceLayerCommand C) a =
        Fintype.equivFin (AdviceLayerCommand C) b := by
    apply Fin.ext
    have h2 := congrArg Fin.val hpos
    exact h2
  exact (Fintype.equivFin (AdviceLayerCommand C)).injective hindex

/-- Total decoding. A block outside the code image is interpreted as
Nop (Holzer, 2002, Theorem 26). -/
noncomputable def decodeAdviceLayerCommand {C : ℕ} (bits : List Bool) :
    AdviceLayerCommand C :=
  if h : ∃ command : AdviceLayerCommand C, adviceLayerCode command = bits then
    Classical.choose h
  else
    .nop

/-- Every encoded command decodes to itself. -/
theorem decodeAdviceLayerCommand_code {C : ℕ}
    (command : AdviceLayerCommand C) :
    decodeAdviceLayerCommand (adviceLayerCode command) = command := by
  classical
  have hex : ∃ c : AdviceLayerCommand C, adviceLayerCode c = adviceLayerCode command :=
    ⟨command, rfl⟩
  unfold decodeAdviceLayerCommand
  rw [dif_pos hex]
  exact adviceLayerCode_injective (Classical.choose_spec hex)

/-- Every block not in the code image decodes to Nop. -/
theorem decodeAdviceLayerCommand_nop_of_unused {C : ℕ}
    (bits : List Bool)
    (h : ¬ ∃ command : AdviceLayerCommand C, adviceLayerCode command = bits) :
    (decodeAdviceLayerCommand bits : AdviceLayerCommand C) = .nop := by
  classical
  unfold decodeAdviceLayerCommand
  rw [dif_neg h]

/-- The block size is positive. -/
theorem adviceLayerBlockLength_pos (C : ℕ) :
    0 < adviceLayerBlockLength C := by
  simp [adviceLayerBlockLength]

/-- Every command code has exactly the fixed block length. -/
theorem adviceLayerCode_length {C : ℕ} (command : AdviceLayerCommand C) :
    (adviceLayerCode command).length = adviceLayerBlockLength C := by
  simp [adviceLayerCode]

/-- The rejecting sink is the extra state beyond the C actual slots. -/
def adviceLayerSink (C : ℕ) : Fin (C + 1) :=
  ⟨C, Nat.lt_succ_self C⟩

/-- Embed a source-program slot into the common state space. -/
def adviceLayerEmbedSlot {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (slot : Fin B.width) : Fin (C + 1) :=
  ⟨slot.val, by omega⟩

/-- Acceptance is tested only on an actual source slot; unused slots
and the sink reject. -/
def adviceLayerAcceptsSlot {n C : ℕ} (B : HolzerLayeredProgram n)
    (slot : Fin (C + 1)) : Bool :=
  if hslot : slot.val < B.width then
    decide ((⟨slot.val, hslot⟩ : Fin B.width) ∈ B.final)
  else
    false

/-- The finite update table for one source layer and one data column.
A query changes the pending slot only in its designated input column;
a relay changes it in column zero. Unused slots and the sink flow to
the rejecting sink. Split nodes also have a total rejecting fallback;
they are absent under the deterministic hypothesis. -/
def adviceLayerUpdateTable {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (m : ℕ) (layer : Fin B.depth)
    (column : Fin m) :
    Fin (C + 1) → Bool → Option (Fin (C + 1)) :=
  fun state bit =>
    if hslot : state.val < B.width then
      match B.nodes layer ⟨state.val, hslot⟩ with
      | .query index zero one =>
          if column.val = m - n + index.val then
            some (adviceLayerEmbedSlot B hwidth (if bit then one else zero))
          else
            none
      | .split _ _ =>
          if column.val = 0 then some (adviceLayerSink C) else none
      | .relay target =>
          if column.val = 0 then
            some (adviceLayerEmbedSlot B hwidth target)
          else
            none
    else if column.val = 0 then
      some (adviceLayerSink C)
    else
      none

/-- The command in a row and column. Row zero initializes, rows
one through depth simulate the corresponding layer, and the last row
tests the final set. -/
def adviceLayerCommandAt {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (m : ℕ)
    (row : Fin (B.depth + 2)) (column : Fin m) :
    AdviceLayerCommand C :=
  if hrow : row.val = 0 then
    if hcolumn : column.val = 0 then
      .init (adviceLayerEmbedSlot B hwidth B.start)
    else
      .nop
  else if hlayer : row.val ≤ B.depth then
    .update
      (adviceLayerUpdateTable B hwidth m
        ⟨row.val - 1, by
          have hrowlt := row.isLt
          omega⟩ column)
  else if hcolumn : column.val = 0 then
    .finish (adviceLayerAcceptsSlot B)
  else
    .nop

/-- The explicit list of m commands in each row. -/
def adviceLayerCommandRows {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (m : ℕ) :
    Fin (B.depth + 2) → List (AdviceLayerCommand C) :=
  fun row =>
    List.ofFn (fun column : Fin m =>
      adviceLayerCommandAt B hwidth m row column)

/-- Every generated row contains exactly m commands. -/
theorem adviceLayerCommandRows_length {n C : ℕ}
    (B : HolzerLayeredProgram n) (hwidth : B.width ≤ C) (m : ℕ)
    (row : Fin (B.depth + 2)) :
    (adviceLayerCommandRows B hwidth m row).length = m := by
  simp [adviceLayerCommandRows]

/-- The rows in their scan order, concatenated into one command stream. -/
def adviceLayerCommandList {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (m : ℕ) : List (AdviceLayerCommand C) :=
  (List.ofFn (adviceLayerCommandRows B hwidth m)).flatten

/-- The binary encoding of all generated rows. -/
def adviceLayerCodeRows {n C : ℕ} (B : HolzerLayeredProgram n)
    (hwidth : B.width ≤ C) (m : ℕ) : List Bool :=
  (adviceLayerCommandList B hwidth m).flatMap adviceLayerCode

/-- The finite replay registers: current slot, pending slot, and a
sticky optional verdict. -/
structure AdviceLayerReplayState (C : ℕ) where
  current : Fin (C + 1)
  pending : Fin (C + 1)
  done : Option Bool

/-- The replay starts in the rejecting sink until an Init command. -/
def adviceLayerReplayInitial (C : ℕ) : AdviceLayerReplayState C :=
  ⟨adviceLayerSink C, adviceLayerSink C, none⟩

/-- Execute one command using the committed slot for every update.
Once a verdict is set, all later commands are ignored. -/
def adviceLayerReplayApply {C : ℕ} (state : AdviceLayerReplayState C)
    (command : AdviceLayerCommand C) (bit : Bool) :
    AdviceLayerReplayState C :=
  match state.done with
  | some _ => state
  | none =>
      match command with
      | .init slot => ⟨slot, slot, none⟩
      | .update table =>
          { state with pending := (table state.current bit).getD state.pending }
      | .finish accepts =>
          { state with done := some (accepts state.current) }
      | .nop => state

/-- Commit the pending slot at the end of each row. -/
def adviceLayerReplayCommit {C : ℕ} (state : AdviceLayerReplayState C) :
    AdviceLayerReplayState C :=
  match state.done with
  | some _ => state
  | none => { state with current := state.pending }

/-- The h-bit block beginning at command number c. The caller uses
only c below the number of complete blocks, so every returned bit is
an ordinary input bit. -/
def adviceLayerBlockAt (h : ℕ) (z : List Bool) (c : ℕ) : List Bool :=
  List.ofFn (fun j : Fin h => z.getD (c * h + j.val) false)

/-- Decode all complete h-bit blocks. The final incomplete block, if
any, is discarded. -/
def decodeAdviceLayerStream {C : ℕ} (h : ℕ) (z : List Bool) :
    List (AdviceLayerCommand C) :=
  if h = 0 then
    []
  else
    (List.range (z.length / h)).map
      (fun c => decodeAdviceLayerCommand (adviceLayerBlockAt h z c))

/-- Read the data bit at the current cyclic column of the last m
symbols of z. -/
def adviceLayerDataBit (m : ℕ) (z : List Bool) (column : Fin m) : Bool :=
  z.getD (z.length - m + column.val) false

/-- Scan a decoded command stream. The cursor is a finite value in
Fin m; wrapping it commits the pending slot. -/
def adviceLayerReplayScan {C : ℕ} (m : ℕ) (hm : 0 < m) (z : List Bool) :
    List (AdviceLayerCommand C) → Fin m → AdviceLayerReplayState C →
      AdviceLayerReplayState C
  | [], _, state => state
  | command :: commands, column, state =>
      let next :=
        adviceLayerReplayApply state command (adviceLayerDataBit m z column)
      if hcolumn : column.val + 1 = m then
        adviceLayerReplayScan m hm z commands ⟨0, hm⟩
          (adviceLayerReplayCommit next)
      else
        adviceLayerReplayScan m hm z commands
          ⟨column.val + 1, by
            have hlt := column.isLt
            omega⟩ next

/-- Replay at a fixed width bound. The finite cursor cycles through the
last m input symbols, and a row commit occurs after every m commands. -/
def adviceReplayAtWidth (C h m : ℕ) (z : List Bool) : Bool :=
  if hm : 0 < m then
    let finalState :=
      adviceLayerReplayScan m hm z (decodeAdviceLayerStream h z)
        ⟨0, hm⟩ (adviceLayerReplayInitial C)
    finalState.done.getD false
  else
    false

/-- The five-slot replay used by the square-scan contract. -/
def adviceReplay (h m : ℕ) (z : List Bool) : Bool :=
  adviceReplayAtWidth 5 h m z

end

#print axioms adviceLayerCode_injective
#print axioms decodeAdviceLayerCommand_code
#print axioms decodeAdviceLayerCommand_nop_of_unused
#print axioms adviceLayerBlockLength_pos
#print axioms adviceLayerCode_length
#print axioms adviceLayerCommandRows_length
