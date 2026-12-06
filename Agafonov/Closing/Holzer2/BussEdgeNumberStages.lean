module
public import Agafonov.Closing.Holzer2.BussAddressPreparation
public import Agafonov.Closing.Holzer2.BussBitScan
public import Agafonov.Closing.Holzer2.BussEdgeControl
public import Agafonov.Closing.Holzer2.BussFieldPredecessor
public import Agafonov.Closing.Holzer2.BussMountedComparison
public import Agafonov.Closing.Holzer2.BussMountedMarked
public import Agafonov.Closing.Holzer2.BussMountedRulerMove
public import Agafonov.Closing.Holzer2.BussRulerSave
public import Agafonov.Closing.Holzer2.BussSingleAction
@[expose] public section

/-!
# Extract the two numbered dyadic slots

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
Normalize each row number, read its payload, and test each pair
of positions. The controller retains only finite observations
while ruler copies and marked probes operate on the tape words.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

/-- Placement of the two slot codes, the coordinate words and the
input-query work tapes. -/
structure BussEdgePlacement (k t : ℕ) where
  /-- Address fields carrying the two original slot codes. -/
  slot : Fin 2 → Fin (t + 2)
  /-- One tape per coordinate on each side. -/
  position : Fin 2 → Fin k → Fin (t + 2)
  /-- A non-index copy of the ruler. -/
  savedRuler : Fin (t + 2)
  /-- The old mirror used while copying a coordinate. -/
  copyMirror : Fin (t + 2)
  /-- The new mirror used by the index predecessor. -/
  queryMirror : Fin (t + 2)
  /-- Injection for each local marked probe. -/
  probeMap : Fin 2 → Fin k → (Fin 6 ↪ Fin (t + 2))
  /-- Injection for each paired field comparison. -/
  compareMap : Fin k → (Fin 6 ↪ Fin (t + 2))

variable {k q t : ℕ}

def edgePositionTape (k : ℕ) (side : Fin 2) (i : Fin k) : Fin ((11 + 2 * k) + 2) :=
  ⟨9 + side.val * k + i.val, by
    have hi := i.isLt
    fin_cases side <;> simp <;> omega⟩

def edgeSavedTape (k : ℕ) : Fin ((11 + 2 * k) + 2) := ⟨9 + 2 * k, by omega⟩
def edgeCopyMirrorTape (k : ℕ) : Fin ((11 + 2 * k) + 2) := ⟨10 + 2 * k, by omega⟩
def edgeQueryMirrorTape (k : ℕ) : Fin ((11 + 2 * k) + 2) := ⟨11 + 2 * k, by omega⟩

def edgeProbeMap (k : ℕ) (side : Fin 2) (i : Fin k) : Fin 6 ↪ Fin ((11 + 2 * k) + 2) where
  toFun := ![0, 1, 2, edgeCopyMirrorTape k, edgePositionTape k side i, edgeQueryMirrorTape k]
  inj' := by
    intro a b he
    let value : Fin 6 → ℕ := fun j => match j.val with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 10 + 2 * k
      | 4 => 9 + side.val * k + i.val
      | _ => 11 + 2 * k
    have hvalue (j : Fin 6) :
        ((![0, 1, 2, edgeCopyMirrorTape k, edgePositionTape k side i, edgeQueryMirrorTape k] :
          Fin 6 → Fin ((11 + 2 * k) + 2)) j).val = value j := by
      fin_cases j
      · change 0 % (11 + 2 * k + 2) = 0
        exact Nat.zero_mod _
      · change 1 % (11 + 2 * k + 2) = 1
        exact Nat.mod_eq_of_lt (by omega)
      · change 2 % (11 + 2 * k + 2) = 2
        exact Nat.mod_eq_of_lt (by omega)
      · rfl
      · rfl
      · rfl
    have hv := congrArg (fun j : Fin ((11 + 2 * k) + 2) => j.val) he
    rw [hvalue a, hvalue b] at hv
    have hi := i.isLt
    have hside : side.val * k ≤ k := by
      have h := Nat.mul_le_mul_right k (show side.val ≤ 1 by omega)
      simpa only [Nat.one_mul] using h
    apply Fin.ext
    fin_cases a <;> fin_cases b <;> simp [value] at hv ⊢ <;> omega

def edgeComparisonMap (k : ℕ) (i : Fin k) : Fin 6 ↪ Fin ((11 + 2 * k) + 2) where
  toFun := ![0, 1, 2, 3, edgePositionTape k 0 i, edgePositionTape k 1 i]
  inj' := by
    intro a b he
    let value : Fin 6 → ℕ := fun j => match j.val with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 9 + i.val
      | _ => 9 + k + i.val
    have hvalue (j : Fin 6) :
        ((![0, 1, 2, 3, edgePositionTape k 0 i, edgePositionTape k 1 i] :
          Fin 6 → Fin ((11 + 2 * k) + 2)) j).val = value j := by
      fin_cases j
      · change 0 % (11 + 2 * k + 2) = 0
        exact Nat.zero_mod _
      · change 1 % (11 + 2 * k + 2) = 1
        exact Nat.mod_eq_of_lt (by omega)
      · change 2 % (11 + 2 * k + 2) = 2
        exact Nat.mod_eq_of_lt (by omega)
      · change 3 % (11 + 2 * k + 2) = 3
        exact Nat.mod_eq_of_lt (by omega)
      · change 9 + 0 * k + i.val = 9 + i.val
        omega
      · change 9 + 1 * k + i.val = 9 + k + i.val
        omega
    have hv := congrArg (fun j : Fin ((11 + 2 * k) + 2) => j.val) he
    rw [hvalue a, hvalue b] at hv
    have hi := i.isLt
    apply Fin.ext
    fin_cases a <;> fin_cases b <;> simp [value] at hv ⊢ <;> omega

/-- The edge machine leaves the first nine tapes available for the
address decoder and places the coordinate words and ruler above them. -/
def bussCanonicalEdgePlacement (k : ℕ) : BussEdgePlacement k (11 + 2 * k) where
  slot := ![6, 5]
  position := edgePositionTape k
  savedRuler := edgeSavedTape k
  copyMirror := edgeCopyMirrorTape k
  queryMirror := edgeQueryMirrorTape k
  probeMap := edgeProbeMap k
  compareMap := edgeComparisonMap k

/-- The header-shift flag together with the accumulated edge observations. -/
abbrev BussEdgeMemory (k q : ℕ) := Bool × BussEdgeData k q

/-- Lift a tape operation that preserves the finite edge observations. -/
def edgeOrdinaryStage {c : ℕ} (F : BussRoutine 1 t c) : BussStage (BussEdgeMemory k q) 1 t :=
  ⟨c, F, fun b _ => F.start b, fun data _ => data⟩

def edgeRewindSlot (T : BussEdgePlacement k t) (q : ℕ) (i : Fin 2) :
    BussStage (BussEdgeMemory k q) 1 t :=
  let width := bussDyadicWidthConstant k q + (if i = 1 then 1 else 0)
  let moves := (bussFieldWidthPasses k width).map (fun C => (T.slot i, C, Move.left))
  edgeOrdinaryStage (BussRoutine.ofMachine (bussRulerMoves moves))

private theorem edgeRewindSlot_run (T : BussEdgePlacement k t) (q e : ℕ) (i : Fin 2)
    (w : List Bool) (candidate : Option Bool) (time : ℕ) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hk : 0 < k) (hton : T.slot i ≠ 0) (hhead : before.heads 0 = e + 1)
    (hcell : before.cells 0 = bussRulerIndexTape e) :
    let C := bussDyadicWidthConstant k q + (if i = 1 then 1 else 0)
    let passes := bussFieldWidthPasses k C
    let ms := passes.map (fun C => (T.slot i, C, Move.left))
    let a := bussRulerMovesSteps e ms
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, Function.update before.heads (T.slot i) (before.heads (T.slot i) - (k * e + C)), before.cells⟩
    BussStagesRun w candidate [edgeRewindSlot T q i] time before (a + 1) after := by
  let C := bussDyadicWidthConstant k q + (if i = 1 then 1 else 0)
  let passes := bussFieldWidthPasses k C
  let ms : List (BussRulerMoveSpec t) := passes.map (fun C => (T.slot i, C, Move.left))
  let S := edgeRewindSlot T q i
  have hm : ∀ m ∈ ms, m.1 ≠ 0 := by
    intro m hm
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hm
    exact hton
  obtain ⟨z, hz, hblock, hheads, hcells⟩ :=
    bussRulerMoves_run ms w time candidate e before.heads before.cells hm hhead hcell
  have hframe : z.head = Function.update before.heads (T.slot i) (before.heads (T.slot i) - (k * e + C)) := by
    rw [hheads]
    have hmap : ms = (passes.map (fun C => (T.slot i, C))).map (fun m => (m.1, m.2, Move.left)) := by
      simp only [ms, List.map_map, Function.comp_def]
    funext j
    rw [hmap, bussRulerMovesHeads_left]
    simp only [List.map_map, Function.comp_def]
    by_cases hj : j = T.slot i
    · subst j
      simp only [ite_true, Function.update_self]
      exact congrArg (fun a => before.heads (T.slot i) - a) (bussFieldWidthPasses_eq e k C hk)
    · simp [hj, Ne.symm hj]
  have hlast : bussStageExit S before.data z =
      ⟨before.data, Function.update before.heads (T.slot i) (before.heads (T.slot i) - (k * e + C)),
        before.cells⟩ := by
    change (⟨before.data, z.head, z.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    rw [hframe, hcells]
  let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data, Function.update before.heads (T.slot i) (before.heads (T.slot i) - (k * e + C)), before.cells⟩
  have htail : BussStagesRun w candidate [] (time + bussRulerMovesSteps e ms + 1)
      (bussStageExit S before.data z) 0 after := by
    rw [hlast]
    exact BussStagesRun.nil _ _
  change BussStagesRun w candidate [S] time before (bussRulerMovesSteps e ms + 1) after
  exact BussStagesRun.cons (S := S) hz hblock htail

def edgeBorrowStage (target : Fin (t + 2)) (borrow : BussEdgeMemory k q → Bool) :
    BussStage (BussEdgeMemory k q) 1 t :=
  let G := BussRoutine.ofMachine (bussFieldPredecessor target)
  ⟨G.toMachine.control, G, fun _ data => bussFieldPredecessorStart (borrow data), fun data _ => data⟩

private theorem edgeBorrowStage_run (target : Fin (t + 2)) (borrow : BussEdgeMemory k q → Bool)
    (w bits : List Bool) (time : ℕ) (candidate : Option Bool) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hh : before.heads target = 0) (hc : before.cells target = fun i => bits[i]?.map Sum.inl) :
    let out := (bussFieldBorrow bits (borrow before.data)).1
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, Function.update before.heads target bits.length,
        Function.update before.cells target (fun i => out[i]?.map Sum.inl)⟩
    BussStagesRun w candidate [edgeBorrowStage target borrow] time before (bits.length + 2) after := by
  let S := edgeBorrowStage target borrow
  let initial := bussStageEntry S candidate before
  let out := bussFieldBorrow bits (borrow before.data)
  let z := bussFieldPredecessorConfig target initial out.1 bits.length true out.2
  have hentry : initial = bussFieldPredecessorConfig target initial bits 0 false (borrow before.data) := by
    apply bussConfig_eq
    · rfl
    · funext i
      change before.heads i = if i = target then 0 else before.heads i
      by_cases hi : i = target
      · simp only [hi, ite_true, hh]
      · rw [ite_eq_right hi]
    · funext i
      change before.cells i = if i = target then (fun p => bits[p]?.map Sum.inl) else before.cells i
      by_cases hi : i = target
      · simp only [hi, ite_true, hc]
      · rw [ite_eq_right hi]
  have hr : bussContinue S.routine.toMachine w time (some initial) (bits.length + 1) = some z := by
    conv_lhs => rw [hentry]
    exact bussFieldPredecessor_run_borrow target w initial bits time (borrow before.data)
  have hb := bussFieldPredecessor_blocked_borrow target w initial bits (time + (bits.length + 1))
    (borrow before.data)
  have hx : bussStageExit S before.data z =
      ⟨before.data, Function.update before.heads target bits.length,
        Function.update before.cells target (fun i => out.1[i]?.map Sum.inl)⟩ := by
    have hh' (i : Fin (t + 2)) : z.head i = Function.update before.heads target bits.length i := by
      by_cases hi : i = target <;> simp [z, bussFieldPredecessorConfig, initial, bussStageEntry, Function.update, hi]
    have hc' (i : Fin (t + 2)) : z.cells i = Function.update before.cells target (fun p => out.1[p]?.map Sum.inl) i := by
      by_cases hi : i = target <;> simp [z, bussFieldPredecessorConfig, initial, bussStageEntry, Function.update, hi]
    change (⟨before.data, z.head, z.cells⟩ : BussStagePlacement (BussEdgeMemory k q) 1 t) = _
    rw [funext hh', funext hc']
  let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data, Function.update before.heads target bits.length,
      Function.update before.cells target (fun i => out.1[i]?.map Sum.inl)⟩
  have htail : BussStagesRun w candidate [] (time + (bits.length + 1) + 1)
      (bussStageExit S before.data z) 0 after := by
    rw [hx]
    exact BussStagesRun.nil _ _
  change BussStagesRun w candidate [S] time before (bits.length + 2) after
  exact BussStagesRun.cons (S := S) hr hb htail

def edgeBorrowRewind (T : BussEdgePlacement k t) (q : ℕ) (side : Fin 2)
    (borrow : BussEdgeMemory k q → Bool) : List (BussStage (BussEdgeMemory k q) 1 t) :=
  [edgeBorrowStage (T.slot side) borrow, edgeRewindSlot T q side]

private theorem edgeBorrowRewind_run (T : BussEdgePlacement k t) (q e : ℕ) (side : Fin 2)
    (borrow : BussEdgeMemory k q → Bool) (w bits : List Bool) (candidate : Option Bool) (time : ℕ)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 t) (hk : 0 < k) (ht : T.slot side ≠ 0)
    (hh : before.heads 0 = e + 1) (hc : before.cells 0 = bussRulerIndexTape e)
    (hlen : bits.length = k * e + (bussDyadicWidthConstant k q + (if side = 1 then 1 else 0)))
    (hs : before.heads (T.slot side) = 0) (hb : before.cells (T.slot side) = fun i => bits[i]?.map Sum.inl) :
    let out := (bussFieldBorrow bits (borrow before.data)).1
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, before.heads, Function.update before.cells (T.slot side) (fun i => out[i]?.map Sum.inl)⟩
    let C := bussDyadicWidthConstant k q + (if side = 1 then 1 else 0)
    let moves := (bussFieldWidthPasses k C).map (fun C => (T.slot side, C, Move.left))
    BussStagesRun w candidate (edgeBorrowRewind T q side borrow) time before
      (bits.length + 2 + (bussRulerMovesSteps e moves + 1)) after := by
  let out := (bussFieldBorrow bits (borrow before.data)).1
  let dst := T.slot side
  let frame : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data, Function.update before.heads dst bits.length,
      Function.update before.cells dst (fun i => out[i]?.map Sum.inl)⟩
  have hp : frame.heads 0 = e + 1 := (Function.update_of_ne ht.symm _ _).trans hh
  have hq : frame.cells 0 = bussRulerIndexTape e := (Function.update_of_ne ht.symm _ _).trans hc
  have hhead : frame.heads dst = bits.length := Function.update_self _ _ _
  have hf : Function.update frame.heads dst 0 = before.heads := by
    funext i
    by_cases hi : i = dst
    · subst i
      rw [Function.update_self, hs]
    · exact (Function.update_of_ne hi _ _).trans (Function.update_of_ne hi _ _)
  have hfirst := edgeBorrowStage_run dst borrow w bits time candidate before hs hb
  have hlast := edgeRewindSlot_run T q e side w candidate (time + (bits.length + 2)) frame hk ht hp hq
  dsimp only at hlast
  rw [hhead, ← hlen, Nat.sub_self, hf] at hlast
  exact hfirst.append hlast

/-- Rewind and subtract the header shift and one-based payload offsets. -/
def bussEdgeNumberStages (T : BussEdgePlacement k t) (q : ℕ) : List (BussStage (BussEdgeMemory k q) 1 t) :=
  [edgeRewindSlot T q 0, edgeRewindSlot T q 1] ++
  edgeBorrowRewind T q 0 (fun data => !data.2.relay 0) ++
  edgeBorrowRewind T q 1 Prod.fst ++ edgeBorrowRewind T q 1 (fun data => !data.2.relay 1)

/-- Normalize both slot codes on their original tapes and rewind their heads. -/
theorem bussEdgeNumberStages_run (T : BussEdgePlacement k t) (q e : ℕ) (w row col : List Bool)
    (candidate : Option Bool) (time : ℕ) (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (hk : 0 < k) (h₀ : T.slot 0 ≠ 0) (h₁ : T.slot 1 ≠ 0) (h₀₁ : T.slot 0 ≠ T.slot 1)
    (hhead : before.heads 0 = e + 1) (hcells : before.cells 0 = bussRulerIndexTape e)
    (hrowLen : row.length = k * e + bussDyadicWidthConstant k q)
    (hcolLen : col.length = k * e + (bussDyadicWidthConstant k q + 1))
    (hrowHead : before.heads (T.slot 0) = row.length) (hcolHead : before.heads (T.slot 1) = col.length)
    (hrowCells : before.cells (T.slot 0) = fun p => row[p]?.map Sum.inl)
    (hcolCells : before.cells (T.slot 1) = fun p => col[p]?.map Sum.inl) :
    let rowOut := (bussFieldBorrow row (!before.data.2.relay 0)).1
    let colShift := (bussFieldBorrow col before.data.1).1
    let colOut := (bussFieldBorrow colShift (!before.data.2.relay 1)).1
    let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
      ⟨before.data, Function.update (Function.update before.heads (T.slot 0) 0) (T.slot 1) 0,
        Function.update (Function.update before.cells (T.slot 0) (fun p => rowOut[p]?.map Sum.inl))
          (T.slot 1) (fun p => colOut[p]?.map Sum.inl)⟩
    let rewind := fun i : Fin 2 => bussRulerMovesSteps e
      ((bussFieldWidthPasses k (bussDyadicWidthConstant k q + if i = 1 then 1 else 0)).map
        (fun C => (T.slot i, C, Move.left))) + 1
    BussStagesRun w candidate (bussEdgeNumberStages T q) time before
      (rewind 0 + rewind 1 + (row.length + 2 + rewind 0) + (col.length + 2 + rewind 1) +
        (col.length + 2 + rewind 1)) after := by
  let src := T.slot 0
  let dst := T.slot 1
  let C := bussDyadicWidthConstant k q
  let mr : List (BussRulerMoveSpec t) := (bussFieldWidthPasses k C).map (fun C => (src, C, Move.left))
  let mc : List (BussRulerMoveSpec t) := (bussFieldWidthPasses k (C + 1)).map (fun C => (dst, C, Move.left))
  let a := bussRulerMovesSteps e mr + 1
  let b := bussRulerMovesSteps e mc + 1
  let s : BussStagePlacement (BussEdgeMemory k q) 1 t := ⟨before.data, Function.update before.heads src 0, before.cells⟩
  let u : BussStagePlacement (BussEdgeMemory k q) 1 t := ⟨before.data, Function.update s.heads dst 0, before.cells⟩
  have ha : BussStagesRun w candidate [edgeRewindSlot T q 0] time before a s := by
    have hr := edgeRewindSlot_run T q e 0 w candidate time before hk h₀ hhead hcells
    simpa [src, a, mr, C, s, hrowHead, hrowLen] using hr
  have huhead : u.heads 0 = e + 1 := by
    change Function.update (Function.update before.heads src 0) dst 0 0 = e + 1
    rwa [Function.update_of_ne h₁.symm, Function.update_of_ne h₀.symm]
  have hb : BussStagesRun w candidate [edgeRewindSlot T q 1] (time + a) s b u := by
    have hh : s.heads 0 = e + 1 := (Function.update_of_ne h₀.symm _ _).trans hhead
    have hd : s.heads dst = col.length := (Function.update_of_ne h₀₁.symm _ _).trans hcolHead
    have hc := edgeRewindSlot_run T q e 1 w candidate (time + a) s hk h₁ hh hcells
    simpa [dst, b, mc, C, u, hd, hcolLen] using hc
  have hs : u.heads src = 0 := (Function.update_of_ne h₀₁ _ _).trans (Function.update_self _ _ _)
  have ht : u.heads dst = 0 := Function.update_self _ _ _
  let c := row.length + 2 + a
  have hr := edgeBorrowRewind_run T q e 0 (fun data => !data.2.relay 0) w row candidate (time + a + b) u
    hk h₀ huhead hcells (by simpa using hrowLen) hs hrowCells
  let rowOut := (bussFieldBorrow row (!before.data.2.relay 0)).1
  let v : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨u.data, u.heads, Function.update before.cells src (fun p => rowOut[p]?.map Sum.inl)⟩
  have hc : BussStagesRun w candidate (edgeBorrowRewind T q 0 (fun data => !data.2.relay 0))
      (time + a + b) u c v := hr
  have hv : v.cells 0 = bussRulerIndexTape e := (Function.update_of_ne h₀.symm _ _).trans hcells
  have hcv : v.cells dst = fun p => col[p]?.map Sum.inl := (Function.update_of_ne h₀₁.symm _ _).trans hcolCells
  let d := col.length + 2 + b
  have he := edgeBorrowRewind_run T q e 1 Prod.fst w col candidate (time + a + b + c) v
    hk h₁ huhead hv (by simpa using hcolLen) ht hcv
  let shifted := (bussFieldBorrow col before.data.1).1
  let vv : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨v.data, v.heads, Function.update v.cells dst (fun p => shifted[p]?.map Sum.inl)⟩
  have hd : BussStagesRun w candidate (edgeBorrowRewind T q 1 Prod.fst) (time + a + b + c) v d vv := he
  have hvv : vv.cells 0 = bussRulerIndexTape e := (Function.update_of_ne h₁.symm _ _).trans hv
  have hshiftLen : shifted.length = col.length := bussFieldBorrow_length col before.data.1
  have hh := edgeBorrowRewind_run T q e 1 (fun data => !data.2.relay 1) w shifted candidate
    (time + a + b + c + d) vv hk h₁ huhead hvv (by rw [hshiftLen]; simpa using hcolLen) ht
    (Function.update_self _ _ _)
  let colOut := (bussFieldBorrow shifted (!before.data.2.relay 1)).1
  have hfinal : Function.update vv.cells dst (fun p => colOut[p]?.map Sum.inl) =
      Function.update v.cells dst (fun p => colOut[p]?.map Sum.inl) := by
    funext i
    by_cases hi : i = dst <;> simp [vv, hi]
  let after : BussStagePlacement (BussEdgeMemory k q) 1 t :=
    ⟨before.data, u.heads, Function.update v.cells dst (fun p => colOut[p]?.map Sum.inl)⟩
  have hlast : BussStagesRun w candidate (edgeBorrowRewind T q 1 (fun data => !data.2.relay 1))
      (time + a + b + c + d) vv (shifted.length + 2 + b)
      ⟨vv.data, vv.heads, Function.update vv.cells dst (fun p => colOut[p]?.map Sum.inl)⟩ := hh
  rw [hfinal, hshiftLen] at hlast
  have hf : BussStagesRun w candidate (edgeBorrowRewind T q 1 (fun data => !data.2.relay 1))
      (time + a + b + c + d) vv d after := hlast
  change BussStagesRun w candidate (bussEdgeNumberStages T q) time before (a + b + c + d + d) after
  have hdf := hd.append hf
  have hcdf := hc.append hdf
  have hab := ha.append hb
  simpa only [bussEdgeNumberStages, List.singleton_append, List.append_assoc, Nat.add_assoc] using
    (hab.append (by simpa only [Nat.add_assoc] using hcdf))

/-- Store the payload observations of the selected side. -/
def bussEdgeSetPayload (side : Fin 2) (data : BussEdgeMemory k q) (part : BussPayloadData k q) :
    BussEdgeMemory k q := (data.1, { data.2 with payload := Function.update data.2.payload side part })

/-- Read one side’s payload and store it in the finite edge data. -/
def bussEdgePayloadStages (T : BussEdgePlacement k t) (q : ℕ) (side : Fin 2) :
    List (BussStage (BussEdgeMemory k q) 1 t) :=
  let stages := bussPayloadStages k q (T.slot side) ((List.finRange k).map (T.position side))
  stages.map fun stage => stage.withData (fun data => data.2.payload side) (bussEdgeSetPayload side)

/-- Read one payload while retaining the original observations of both sides. -/
theorem bussEdgePayloadStages_lift (T : BussEdgePlacement k t) (q : ℕ) (side : Fin 2)
    (w : List Bool) (candidate : Option Bool) (time steps : ℕ)
    (before : BussStagePlacement (BussEdgeMemory k q) 1 t)
    (endSlot : BussStagePlacement (BussPayloadData k q) 1 t)
    (h : BussStagesRun w candidate (bussPayloadStages k q (T.slot side) ((List.finRange k).map (T.position side)))
      time ⟨before.data.2.payload side, before.heads, before.cells⟩ steps endSlot) :
    BussStagesRun w candidate (bussEdgePayloadStages T q side) time before steps
      ⟨bussEdgeSetPayload side before.data endSlot.data, endSlot.heads, endSlot.cells⟩ := by
  let get := fun data : BussEdgeMemory k q => data.2.payload side
  have hget (data : BussEdgeMemory k q) (part : BussPayloadData k q) : get (bussEdgeSetPayload side data part) = part :=
    Function.update_self _ _ _
  have hwrite (data : BussEdgeMemory k q) : bussEdgeSetPayload side data (get data) = data := by
    unfold bussEdgeSetPayload get
    rw [Function.update_eq_self]
  have hover (data : BussEdgeMemory k q) (a b : BussPayloadData k q) :
      bussEdgeSetPayload side (bussEdgeSetPayload side data a) b = bussEdgeSetPayload side data b := by
    have hu : Function.update (Function.update data.2.payload side a) side b = Function.update data.2.payload side b := by
      funext j
      by_cases hj : j = side <;> simp [hj]
    unfold bussEdgeSetPayload
    rw [hu]
  exact h.withData get (bussEdgeSetPayload side) hget hwrite hover before.data rfl



end

end Agafonov.Closing.Holzer2
