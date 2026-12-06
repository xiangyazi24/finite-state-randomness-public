module
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-! # Read-only scans of a binary tape -/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

variable {g T : ℕ} {σ : Type} [Fintype σ]

/-- Encode the halting flag and the accumulated value in finite control. -/
def bussBitScanCode (σ : Type) [Fintype σ] : Bool × σ ≃ Fin (Fintype.card (Bool × σ)) :=
  Fintype.equivFin _

def scanMoves (tape : Fin (T + 2)) (seen : Fin (T + 2) → Option (Bool ⊕ Fin g))
    (move : Move) : Fin (T + 2) → Option (Bool ⊕ Fin g) × Move :=
  fun i => (seen i, if i = tape then move else .stay)

def scanTable (tape : Fin (T + 2)) (update : σ → Bool → σ) (control : Bool × σ)
    (seen : Fin (T + 2) → Option (Bool ⊕ Fin g)) :
    Option (Fin (Fintype.card (Bool × σ)) × (Fin (T + 2) → Option (Bool ⊕ Fin g) × Move)) :=
  if control.1 then none
  else match seen tape with
    | some (.inl b) =>
        some (bussBitScanCode σ (false, update control.2 b), scanMoves tape seen .right)
    | _ => some (bussBitScanCode σ (true, control.2), scanMoves tape seen .stay)

/-- Scan a selected tape to its first nonbit cell, folding the bits
into finite control without querying the input or changing tape cells. -/
abbrev bussBitScan (tape : Fin (T + 2)) (initial : Option Bool → σ) (update : σ → Bool → σ)
    (accept : σ → Bool) : BussRoutine g T (Fintype.card (Bool × σ)) where
  start := fun candidate => bussBitScanCode σ (false, initial candidate)
  accept := fun s =>
    let control := (bussBitScanCode σ).symm s
    control.1 && accept control.2
  query := fun _ => false
  next := fun s seen _ => scanTable tape update ((bussBitScanCode σ).symm s) seen

/-- Set the selected head position and finite control, keeping all other
heads and all cells from the supplied tape file. -/
def bussBitScanConfig (tape : Fin (T + 2)) (initial : Option Bool → σ) (update : σ → Bool → σ)
    (accept : σ → Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (halted : Bool) (state : σ) :
    HolzerLogtimeConfig (bussBitScan (g := g) tape initial update accept).toMachine :=
  ⟨bussBitScanCode σ (halted, state), Function.update heads tape pos, cells⟩

private theorem scanAction (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (w : List Bool) (time : ℕ)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g))
    (pos : ℕ) (halted : Bool) (state : σ) :
    holzerLogtimeAction (bussBitScan (g := g) tape initial update accept).toMachine w time
        (bussBitScanConfig tape initial update accept heads cells pos halted state) =
      scanTable tape update (halted, state) (fun i => cells i (Function.update heads tape pos i)) := by
  simp only [holzerLogtimeAction, BussRoutine.toMachine, bussBitScan, bussBitScanConfig,
    Equiv.symm_apply_apply]

private theorem scanConfig_eq {M : HolzerLogtimeMachine} {z v : HolzerLogtimeConfig M}
    (hs : z.state = v.state) (hh : z.head = v.head) (hc : z.cells = v.cells) : z = v := by
  cases z
  cases v
  cases hs
  cases hh
  cases hc
  rfl

private theorem scanWrite (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (state : σ)
    (halted : Bool) (newState : σ) (move : Move) :
    bussWrite (bussBitScan (g := g) tape initial update accept).toMachine
        (bussBitScanCode σ (halted, newState))
        (scanMoves tape (fun i => cells i (Function.update heads tape pos i)) move)
        (bussBitScanConfig tape initial update accept heads cells pos false state) =
      bussBitScanConfig tape initial update accept heads cells (move.apply pos) halted newState := by
  refine scanConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    change (if i = tape then move else .stay).apply (Function.update heads tape pos i) =
      Function.update heads tape (move.apply pos) i
    by_cases hi : i = tape
    · subst i
      simp only [ite_true, Function.update_self]
    · simp only [ite_eq_right hi, Function.update_of_ne hi, Move.apply]
  · funext i
    exact Function.update_eq_self _ _

/-- A bit causes one right move on the selected tape and one fold update. -/
theorem bussBitScan_step_digit (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (w : List Bool) (time : ℕ)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g))
    (pos : ℕ) (state : σ) (b : Bool) (hb : cells tape pos = some (.inl b)) :
    bussStep (bussBitScan (g := g) tape initial update accept).toMachine w time
        (bussBitScanConfig tape initial update accept heads cells pos false state) =
      some (bussBitScanConfig tape initial update accept heads cells (pos + 1) false
        (update state b)) := by
  rw [bussStep, scanAction]
  simp only [scanTable, Bool.false_eq_true, ite_false, Function.update_self, hb, Option.map_some]
  exact congrArg some
    (scanWrite tape initial update accept heads cells pos state false (update state b) .right)

/-- A blank sets the halting flag without moving a head or changing a cell. -/
theorem bussBitScan_step_blank (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (w : List Bool) (time : ℕ)
    (heads : Fin (T + 2) → ℕ) (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g))
    (pos : ℕ) (state : σ) (hb : cells tape pos = none) :
    bussStep (bussBitScan (g := g) tape initial update accept).toMachine w time
        (bussBitScanConfig tape initial update accept heads cells pos false state) =
      some (bussBitScanConfig tape initial update accept heads cells pos true state) := by
  rw [bussStep, scanAction]
  simp only [scanTable, Bool.false_eq_true, ite_false, Function.update_self, hb, Option.map_some]
  exact congrArg some
    (scanWrite tape initial update accept heads cells pos state true state .stay)

private theorem scanContinue_cons (M : HolzerLogtimeMachine) (w : List Bool) (time : ℕ)
    (z z' : HolzerLogtimeConfig M) (h : bussStep M w time z = some z') (steps : ℕ) :
    bussContinue M w time (some z) (steps + 1) =
      bussContinue M w (time + 1) (some z') steps := by
  induction steps with
  | zero => exact h
  | succ steps ih =>
      change (bussContinue M w time (some z) (steps + 1)).bind
        (bussStep M w (time + (steps + 1))) =
          (bussContinue M w (time + 1) (some z') steps).bind (bussStep M w (time + 1 + steps))
      rw [ih, show time + (steps + 1) = time + 1 + steps by omega]

/-- The scan reads the supplied bits and their following blank in exactly
one step per cell. The selected head stops at the blank. The other
heads and all cells are retained. -/
theorem bussBitScan_continue (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (w : List Bool) (time : ℕ)
    (bits : List Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (state : σ)
    (hread : ∀ k ≤ bits.length, cells tape (pos + k) = bits[k]?.map Sum.inl) :
    bussContinue (bussBitScan (g := g) tape initial update accept).toMachine w time
        (some (bussBitScanConfig tape initial update accept heads cells pos false state))
        (bits.length + 1) =
      some (bussBitScanConfig tape initial update accept heads cells (pos + bits.length) true
        (bits.foldl update state)) := by
  induction bits generalizing time pos state with
  | nil =>
      have hb : cells tape pos = none := hread 0 (Nat.zero_le _)
      simpa only [bussContinue, Option.bind_some, Nat.add_zero, List.length_nil, List.foldl_nil]
        using bussBitScan_step_blank tape initial update accept w time heads cells pos state hb
  | cons b bits ih =>
      have hb : cells tape pos = some (.inl b) := hread 0 (Nat.zero_le _)
      have htail (k : ℕ) (hk : k ≤ bits.length) :
          cells tape (pos + 1 + k) = bits[k]?.map Sum.inl := by
        have h := hread (k + 1) (Nat.succ_le_succ hk)
        rw [List.getElem?_cons_succ] at h
        rw [show pos + 1 + k = pos + (k + 1) by omega]
        exact h
      have hs := bussBitScan_step_digit tape initial update accept w time heads cells pos state b hb
      rw [List.length_cons, scanContinue_cons _ _ _ _ _ hs, List.foldl_cons]
      rw [show pos + (bits.length + 1) = pos + 1 + bits.length by omega]
      exact ih (time + 1) (pos + 1) (update state b) htail

/-- A stopped scan is blocked at every absolute time. -/
theorem bussBitScan_blocked (tape : Fin (T + 2)) (initial : Option Bool → σ) (update : σ → Bool → σ)
    (accept : σ → Bool) (w : List Bool) (time : ℕ) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (state : σ) :
    holzerLogtimeAction (bussBitScan (g := g) tape initial update accept).toMachine w time
        (bussBitScanConfig tape initial update accept heads cells pos true state) = none := by
  rewrite [scanAction]
  rfl

/-- Acceptance of the stopped scan is the supplied test on its accumulated state. -/
theorem bussBitScan_accept (tape : Fin (T + 2)) (initial : Option Bool → σ) (update : σ → Bool → σ)
    (accept : σ → Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (state : σ) :
    (bussBitScan (g := g) tape initial update accept).accept
      (bussBitScanConfig tape initial update accept heads cells pos true state).state =
      accept state := by
  change (let control := (bussBitScanCode σ).symm (bussBitScanCode σ (true, state))
          control.1 && accept control.2) = _
  rewrite [Equiv.symm_apply_apply]
  rfl

/-- Recover the stored halting flag and accumulated state. -/
theorem bussBitScan_decode (tape : Fin (T + 2)) (initial : Option Bool → σ) (update : σ → Bool → σ)
    (accept : σ → Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (halted : Bool) (state : σ) :
    (bussBitScanCode σ).symm
      (bussBitScanConfig tape initial update accept heads cells pos halted state).state =
      (halted, state) :=
  (bussBitScanCode σ).symm_apply_apply _

/-- The scan configuration changes only the selected head. -/
theorem bussBitScanConfig_tapes (tape : Fin (T + 2)) (initial : Option Bool → σ)
    (update : σ → Bool → σ) (accept : σ → Bool) (heads : Fin (T + 2) → ℕ)
    (cells : Fin (T + 2) → ℕ → Option (Bool ⊕ Fin g)) (pos : ℕ) (halted : Bool) (state : σ) :
    let z := bussBitScanConfig tape initial update accept heads cells pos halted state
    z.cells = cells ∧ z.head tape = pos ∧ ∀ i, i ≠ tape → z.head i = heads i := by
  refine ⟨rfl, ?_, ?_⟩
  · exact Function.update_self _ _ _
  · intro i hi
    exact Function.update_of_ne hi _ _


end

end Agafonov.Closing.Holzer2
