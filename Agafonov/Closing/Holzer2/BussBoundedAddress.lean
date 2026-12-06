module
public import Agafonov.Closing.Holzer2.BussComposition
public import Agafonov.Closing.Holzer2.BussDivideThree
public import Agafonov.Closing.Holzer2.BussLengthRuler
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# A bounded Buss address sweep

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. The origin
mirror from the length ruler supplies one countdown step for each
block of output-address digits. Finite control supplies the remaining
constant allowance and the remainder modulo three. Quotient digits
are written in order on a fresh tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

noncomputable section

/-- F+1 digits use one mirror step. After the mirror reaches its
origin, at most C further digits can be consumed. -/
inductive BussCapState (F C : ℕ)
  | enter
  | block (remainder : Fin 3) (offset : Fin (F + 1))
  | tail (remainder : Fin 3) (left : Fin (C + 1))
  | exit (remainder : Fin 3) (overflow : Bool)
  deriving Fintype

/-- At most one quotient bit is written in an instruction. Its
presence advances the address and quotient heads. -/
structure BussCapCommand (F C : ℕ) where
  state : BussCapState F C
  emit : Option Bool
  moveMirror : Bool

/-- The finite transition table, in terms of the mirror marker and
the symbol already under the output-address head. A digit at a zero
budget is observed to decide overflow and is left unconsumed. -/
def bussCapCommand {F C : ℕ} (phase : BussCapState F C) (origin : Bool)
    (digit : Option Bool) : Option (BussCapCommand F C) :=
  match phase with
  | .enter => some ⟨.block 0 0, none, true⟩
  | .block r j =>
      if origin then some ⟨.tail r ⟨C, Nat.lt_succ_self C⟩, none, false⟩
      else
        match digit with
        | none => some ⟨.exit r false, none, false⟩
        | some b =>
            let out := bussDivThreeDigit r b
            if hj : j.val < F then
              some ⟨.block out.2 ⟨j.val + 1, Nat.succ_lt_succ hj⟩, some out.1, false⟩
            else some ⟨.block out.2 0, some out.1, true⟩
  | .tail r left =>
      match digit with
      | none => some ⟨.exit r false, none, false⟩
      | some b =>
          if 0 < left.val then
            let out := bussDivThreeDigit r b
            some ⟨.tail out.2 ⟨left.val - 1, (Nat.sub_le left.val 1).trans_lt left.isLt⟩,
              some out.1, false⟩
          else some ⟨.exit r true, none, false⟩
  | .exit _ _ => none

abbrev CapCell := Option (Bool ⊕ Fin 1)

def capTapeActions {F C : ℕ} (seen : Fin 5 → CapCell)
    (cmd : BussCapCommand F C) : Fin 5 → CapCell × Move :=
  fun i =>
    if i = 4 then
      match cmd.emit with
      | some b => (some (.inl b), .right)
      | none => (seen i, .stay)
    else if i = 1 then (seen i, if cmd.emit.isSome then .right else .stay)
    else if i = 3 then (seen i, if cmd.moveMirror then .left else .stay)
    else (seen i, .stay)

def capBit : CapCell → Option Bool
  | some (.inl b) => some b
  | _ => none

def capCode (F C : ℕ) :
    BussCapState F C ≃ Fin (Fintype.card (BussCapState F C)) :=
  Fintype.equivFin _

/-- The address sweep on the common interface with a ruler and an
extra quotient tape. Entry expects the carried ruler configuration. -/
abbrev bussBoundedAddress (F C : ℕ) : HolzerLogtimeMachine where
  control := Fintype.card (BussCapState F C)
  alphabet := 1
  tapes := 3
  start := fun _ => capCode F C .enter
  accept := fun s =>
    match (capCode F C).symm s with
    | .exit _ overflow => !overflow
    | _ => false
  query := fun _ => false
  next := fun s seen _ =>
    (bussCapCommand ((capCode F C).symm s)
      (decide (seen 3 = some (.inr 0))) (capBit (seen 1))).map
        fun cmd => (capCode F C cmd.state, capTapeActions seen cmd)

/-- The carried ruler remains intact on tapes zero, two, and three.
Tape one retains the supplied address. Tape four holds the emitted
quotient bits, and both sweep heads have passed that many digits. -/
def bussCapConfig {F C : ℕ} (address quotient : List Bool) (e mirror : ℕ)
    (phase : BussCapState F C) : HolzerLogtimeConfig (bussBoundedAddress F C) :=
  ⟨capCode F C phase,
    fun i => if i = 0 then e + 1 else if i = 2 then e
      else if i = 3 then mirror else quotient.length,
    fun i => if i = 0 then bussRulerIndexTape e
      else if i = 1 then fun p => address[p]?.map Sum.inl
      else if i = 2 then bussRulerCountTape e
      else if i = 3 then bussRulerMirrorTape
      else fun p => quotient[p]?.map Sum.inl⟩

/-- The configuration supplied by the ruler, with the quotient tape
initially blank and its head at the origin. -/
def bussCapEntry (F C : ℕ) (address : List Bool) (e : ℕ) :
    HolzerLogtimeConfig (bussBoundedAddress F C) :=
  bussCapConfig address [] e (e + 1) .enter

/-- The finished sweep reports its remainder and overflow flag in
finite control. Active states have no result. -/
def bussCapExitFlags (F C : ℕ) (s : Fin (bussBoundedAddress F C).control) :
    Option (Fin 3 × Bool) :=
  match (capCode F C).symm s with
  | .exit rem overflow => some (rem, overflow)
  | _ => none

/-- A capped-sweep exit returns the state components used to reach it. -/
theorem bussCapExitFlags_config (F C : ℕ) (address quotient : List Bool)
    (e mirror : ℕ) (rem : Fin 3) (overflow : Bool) :
    bussCapExitFlags F C
      (bussCapConfig address quotient e mirror (.exit rem overflow)).state =
      some (rem, overflow) := by
  simp [bussCapExitFlags, bussCapConfig]

private theorem capAppend_tape (q : List Bool) (b : Bool) :
    Function.update (fun j => q[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1)) q.length
        (some (.inl b)) =
      fun j => (q ++ [b])[j]?.map Sum.inl := by
  funext j
  rcases lt_trichotomy j q.length with hj | rfl | hj
  · rw [Function.update_of_ne hj.ne, List.getElem?_append_left hj]
  · rewrite [Function.update_self, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [Function.update_of_ne (Nat.ne_of_gt hj)]
    have hq : q[j]? = none := List.getElem?_eq_none_iff.mpr hj.le
    have hq' : (q ++ [b])[j]? = none := List.getElem?_eq_none_iff.mpr (by
      rw [List.length_append, List.length_singleton]
      omega)
    rw [hq, hq']

private theorem capConfig_eq {F C : ℕ}
    {c d : HolzerLogtimeConfig (bussBoundedAddress F C)}
    (hs : c.state = d.state) (hh : c.head = d.head) (hc : c.cells = d.cells) : c = d := by
  cases c
  cases d
  cases hs
  cases hh
  cases hc
  rfl

/-- The position and tape invariant after one command. -/
def bussCapAdvance {F C : ℕ} (address q : List Bool) (e mirror : ℕ)
    (cmd : BussCapCommand F C) : HolzerLogtimeConfig (bussBoundedAddress F C) :=
  bussCapConfig address (q ++ cmd.emit.toList) e
    (if cmd.moveMirror then mirror - 1 else mirror) cmd.state

private theorem capWrite_correct {F C : ℕ} (address q : List Bool) (e mirror : ℕ)
    (phase : BussCapState F C) (cmd : BussCapCommand F C) :
    bussWrite (bussBoundedAddress F C) (capCode F C cmd.state)
        (capTapeActions (fun i => (bussCapConfig address q e mirror phase).cells i
          ((bussCapConfig address q e mirror phase).head i)) cmd)
        (bussCapConfig address q e mirror phase) =
      bussCapAdvance address q e mirror cmd := by
  obtain ⟨next, emit, left⟩ := cmd
  refine capConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> cases emit <;> cases left <;>
      simp [bussWrite, capTapeActions, bussCapConfig, bussCapAdvance, Move.apply]
    all_goals rfl
  · funext i
    fin_cases i
    · change Function.update (bussRulerIndexTape e) (e + 1)
        (bussRulerIndexTape e (e + 1)) = bussRulerIndexTape e
      exact Function.update_eq_self _ _
    · cases emit <;> exact Function.update_eq_self _ _
    · change Function.update (bussRulerCountTape e) e (bussRulerCountTape e e) =
        bussRulerCountTape e
      exact Function.update_eq_self _ _
    · change Function.update bussRulerMirrorTape mirror (bussRulerMirrorTape mirror) =
        bussRulerMirrorTape
      exact Function.update_eq_self _ _
    · cases emit with
      | none =>
          change Function.update (fun i => q[i]?.map (Sum.inl : Bool → Bool ⊕ Fin 1)) q.length
            (q[q.length]?.map Sum.inl) = (fun i => (q ++ [])[i]?.map Sum.inl)
          rw [List.append_nil]
          exact Function.update_eq_self _ _
      | some b => exact capAppend_tape q b

/-- One actual bounded-sweep instruction has the specified local
effect at any absolute time. It does not use the input oracle. -/
theorem bussCapStep_exact {F C : ℕ} (w address q : List Bool) (time e mirror : ℕ)
    (phase : BussCapState F C) :
    bussStep (bussBoundedAddress F C) w time (bussCapConfig address q e mirror phase) =
      (bussCapCommand phase (decide (mirror = 0)) address[q.length]?).map
        (bussCapAdvance address q e mirror) := by
  let z := bussCapConfig address q e mirror phase
  let seen : Fin 5 → CapCell := fun i => z.cells i (z.head i)
  have hmirror : decide (seen 3 = some (.inr 0)) = decide (mirror = 0) := by
    change decide (bussRulerMirrorTape mirror = some (.inr 0)) = _
    by_cases h : mirror = 0
    · simp [bussRulerMirrorTape, h]
    · simp [bussRulerMirrorTape, h]
  have hbit : capBit (seen 1) = address[q.length]? := by
    change capBit (address[q.length]?.map (Sum.inl : Bool → Bool ⊕ Fin 1)) = _
    cases address[q.length]? <;> rfl
  change ((bussCapCommand ((capCode F C).symm (capCode F C phase))
    (decide (seen 3 = some (.inr 0))) (capBit (seen 1))).map
      (fun cmd => (capCode F C cmd.state, capTapeActions seen cmd))).map
        (fun (s, a) => bussWrite (bussBoundedAddress F C) s a z) = _
  rw [Equiv.symm_apply_apply, hmirror, hbit]
  cases bussCapCommand phase (decide (mirror = 0)) address[q.length]? with
  | none => rfl
  | some cmd =>
      exact congrArg some (capWrite_correct address q e mirror phase cmd)

/-- The initialized mirror loses exactly one unit, and neither sweep head moves. -/
theorem bussCapStep_enter (F C : ℕ) (w address : List Bool) (time e : ℕ) :
    bussStep (bussBoundedAddress F C) w time (bussCapEntry F C address e) =
      some (bussCapConfig address [] e e (.block 0 0)) := by
  rewrite [bussCapEntry, bussCapStep_exact]
  rfl

/-- The command table has no outgoing action from a finished phase. -/
theorem bussCapStep_exit {F C : ℕ} (w address q : List Bool) (time e mirror : ℕ)
    (r : Fin 3) (overflow : Bool) :
    bussStep (bussBoundedAddress F C) w time
      (bussCapConfig address q e mirror (.exit r overflow : BussCapState F C)) = none := by
  rewrite [bussCapStep_exact]
  rfl

/-- The exit flag can distinguish the end of the supplied address
from an unconsumed digit at the budget boundary. -/
theorem bussCapExit_accept {F C : ℕ} (address q : List Bool) (e mirror : ℕ)
    (r : Fin 3) (overflow : Bool) :
    (bussBoundedAddress F C).accept
      (bussCapConfig address q e mirror (.exit r overflow : BussCapState F C)).state =
      !overflow := by
  simp only [bussBoundedAddress, bussCapConfig, Equiv.symm_apply_apply]

private theorem capContinue_cons (M : HolzerLogtimeMachine) (w : List Bool) (time : ℕ)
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

private def capAt {F C : ℕ} (address used : List Bool) (e mirror : ℕ)
    (state : Fin 3 → BussCapState F C) : HolzerLogtimeConfig (bussBoundedAddress F C) :=
  let out := bussDivideThreeDigits used
  bussCapConfig address out.1 e mirror (state out.2)

private theorem capRead_suffix (address used rest : List Bool)
    (h : address = used ++ rest) :
    address[(bussDivideThreeDigits used).1.length]? = rest[0]? := by
  rw [(bussDivideThreeDigits_spec used).1, h, List.getElem?_append_right le_rfl, Nat.sub_self]

private theorem capDigits_snoc (used : List Bool) (b : Bool) :
    bussDivideThreeDigits (used ++ [b]) =
      ((bussDivideThreeDigits used).1 ++ [(bussDivThreeDigit (bussDivideThreeDigits used).2 b).1],
        (bussDivThreeDigit (bussDivideThreeDigits used).2 b).2) := by
  rewrite [bussDivideThreeDigits, List.foldl_append]
  rfl

private def CapFinishes {F C : ℕ} (w address : List Bool) (time e : ℕ)
    (initial : HolzerLogtimeConfig (bussBoundedAddress F C))
    (used rest : List Bool) (budget extra : ℕ) : Prop :=
  ∃ (more after : List Bool) (mirror steps : ℕ),
    more ++ after = rest ∧ more.length ≤ budget ∧ (after ≠ [] → more.length = budget) ∧
    steps ≤ budget + extra ∧
    bussContinue (bussBoundedAddress F C) w time (some initial) steps =
      some (capAt address (used ++ more) e mirror (fun r => .exit r (decide (after ≠ []))))

private theorem capFinishes_stop {F C : ℕ} {w address used rest : List Bool} {time e mirror : ℕ}
    {z : HolzerLogtimeConfig (bussBoundedAddress F C)} {budget extra : ℕ}
    (hextra : 0 < extra) (hbudget : rest ≠ [] → budget = 0)
    (hstep : bussStep (bussBoundedAddress F C) w time z =
      some (capAt address used e mirror (fun r => .exit r (decide (rest ≠ []))))) :
    CapFinishes w address time e z used rest budget extra := by
  refine ⟨[], rest, mirror, 1, rfl, Nat.zero_le _, fun h => (hbudget h).symm, by omega, ?_⟩
  simpa only [bussContinue, Option.bind_some, Nat.add_zero, List.append_nil] using hstep

private theorem capFinishes_cons {F C : ℕ} {w address used rest : List Bool} {time e : ℕ}
    {z z' : HolzerLogtimeConfig (bussBoundedAddress F C)} {budget extra : ℕ} {b : Bool}
    (hstep : bussStep (bussBoundedAddress F C) w time z = some z')
    (hrest : CapFinishes w address (time + 1) e z' (used ++ [b]) rest budget extra) :
    CapFinishes w address time e z used (b :: rest) (budget + 1) extra := by
  obtain ⟨more, after, mirror, steps, hparts, hlen, hfull, htime, hrun⟩ := hrest
  refine ⟨b :: more, after, mirror, steps + 1, congrArg (List.cons b) hparts,
    Nat.succ_le_succ hlen, fun h => congrArg Nat.succ (hfull h), by omega, ?_⟩
  rw [capContinue_cons _ _ _ _ _ hstep]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun

private theorem capFinishes_delay {F C : ℕ} {w address used rest : List Bool} {time e : ℕ}
    {z z' : HolzerLogtimeConfig (bussBoundedAddress F C)} {budget extra : ℕ}
    (hstep : bussStep (bussBoundedAddress F C) w time z = some z')
    (hrest : CapFinishes w address (time + 1) e z' used rest budget extra) :
    CapFinishes w address time e z used rest budget (extra + 1) := by
  obtain ⟨more, after, mirror, steps, hparts, hlen, hfull, htime, hrun⟩ := hrest
  exact ⟨more, after, mirror, steps + 1, hparts, hlen, hfull, by omega,
    (capContinue_cons _ _ _ _ _ hstep steps).trans hrun⟩

private theorem capTail_run {F C : ℕ} (w address : List Bool) (e mirror : ℕ) :
    ∀ (rest used : List Bool) (time : ℕ) (left : Fin (C + 1)),
      address = used ++ rest →
      CapFinishes w address time e
        (capAt (F := F) address used e mirror (fun r => .tail r left))
          used rest left.val 1 := by
  intro rest
  induction rest with
  | nil =>
      intro used time left hadd
      apply capFinishes_stop (mirror := mirror) (by decide) (fun h => (h rfl).elim)
      unfold capAt
      rw [bussCapStep_exact, capRead_suffix _ _ _ hadd]
      simp [bussCapCommand, bussCapAdvance]
  | cons b rest ih =>
      intro used time left hadd
      by_cases hp : 0 < left.val
      · let left' : Fin (C + 1) :=
          ⟨left.val - 1, (Nat.sub_le left.val 1).trans_lt left.isLt⟩
        have hleft : left'.val + 1 = left.val := by
          change left.val - 1 + 1 = left.val
          omega
        have hs : bussStep (bussBoundedAddress F C) w time
              (capAt address used e mirror (fun r => .tail r left)) =
            some (capAt address (used ++ [b]) e mirror (fun r => .tail r left')) := by
          unfold capAt
          rw [bussCapStep_exact, capRead_suffix _ _ _ hadd, capDigits_snoc]
          simp only [bussCapCommand, List.getElem?_cons_zero, ite_eq_left hp]
          rfl
        rw [← hleft]
        exact capFinishes_cons hs (ih (used ++ [b]) (time + 1) left' (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hadd))
      · apply capFinishes_stop (mirror := mirror) (by decide) (fun _ => by omega)
        unfold capAt
        rw [bussCapStep_exact, capRead_suffix _ _ _ hadd]
        simp [bussCapCommand, bussCapAdvance, hp]

private def capBlockBudget (F mirror : ℕ) (j : Fin (F + 1)) : ℕ :=
  (F + 1) * mirror - j.val

private theorem capBlock_progress {F C : ℕ} (w address used : List Bool) (b : Bool)
    (rest : List Bool) (time e mirror : ℕ) (j : Fin (F + 1))
    (hm : mirror ≠ 0) (hadd : address = used ++ b :: rest) :
    ∃ m' j', capBlockBudget F m' j' + 1 = capBlockBudget F mirror j ∧
      bussStep (bussBoundedAddress F C) w time
          (capAt address used e mirror (fun r => .block r j)) =
        some (capAt address (used ++ [b]) e m' (fun r => .block r j')) := by
  have hj := j.isLt
  have hmul : (F + 1) * mirror = (F + 1) * (mirror - 1) + (F + 1) := by
    conv_lhs => rw [show mirror = (mirror - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  by_cases h : j.val < F
  · let j' : Fin (F + 1) := ⟨j.val + 1, Nat.succ_lt_succ h⟩
    refine ⟨mirror, j', ?_, ?_⟩
    · change (F + 1) * mirror - (j.val + 1) + 1 = (F + 1) * mirror - j.val
      omega
    · unfold capAt
      rw [bussCapStep_exact, capRead_suffix _ _ _ hadd, capDigits_snoc]
      simp only [bussCapCommand, decide_eq_false hm, List.getElem?_cons_zero, dite_eq_left h]
      rfl
  · refine ⟨mirror - 1, 0, ?_, ?_⟩
    · change (F + 1) * (mirror - 1) - 0 + 1 = (F + 1) * mirror - j.val
      omega
    · unfold capAt
      rw [bussCapStep_exact, capRead_suffix _ _ _ hadd, capDigits_snoc]
      simp only [bussCapCommand, decide_eq_false hm, List.getElem?_cons_zero, dite_eq_right h]
      rfl

private theorem capBlock_origin_run {F C : ℕ} (w address used rest : List Bool)
    (time e : ℕ) (j : Fin (F + 1)) (hadd : address = used ++ rest) :
    CapFinishes w address time e
      (capAt (C := C) address used e 0 (fun r => .block r j)) used rest C 2 := by
  let left : Fin (C + 1) := ⟨C, Nat.lt_succ_self C⟩
  have hs : bussStep (bussBoundedAddress F C) w time
        (capAt address used e 0 (fun r => .block r j)) =
      some (capAt address used e 0 (fun r => .tail r left)) := by
    unfold capAt
    rw [bussCapStep_exact]
    simp [bussCapCommand, bussCapAdvance]
    rfl
  exact capFinishes_delay hs (capTail_run w address e 0 rest used (time + 1) left hadd)

private theorem capBlock_run {F C : ℕ} (w address : List Bool) (e : ℕ) :
    ∀ (rest used : List Bool) (time mirror : ℕ) (j : Fin (F + 1)),
      address = used ++ rest →
      CapFinishes w address time e
        (capAt (C := C) address used e mirror (fun r => .block r j)) used rest
        (capBlockBudget F mirror j + C) 2 := by
  intro rest
  induction rest with
  | nil =>
      intro used time mirror j hadd
      by_cases hm : mirror = 0
      · subst mirror
        simpa only [capBlockBudget, Nat.mul_zero, Nat.zero_sub, Nat.zero_add] using
          capBlock_origin_run (C := C) w address used [] time e j hadd
      · apply capFinishes_stop (mirror := mirror) (by decide) (fun h => (h rfl).elim)
        unfold capAt
        rw [bussCapStep_exact, capRead_suffix _ _ _ hadd]
        simp [bussCapCommand, bussCapAdvance, hm]
  | cons b rest ih =>
      intro used time mirror j hadd
      by_cases hm : mirror = 0
      · subst mirror
        simpa only [capBlockBudget, Nat.mul_zero, Nat.zero_sub, Nat.zero_add] using
          capBlock_origin_run (C := C) w address used (b :: rest) time e j hadd
      · obtain ⟨m', j', hcount, hs⟩ := capBlock_progress (C := C)
          w address used b rest time e mirror j hm hadd
        have hsum : capBlockBudget F mirror j + C = (capBlockBudget F m' j' + C) + 1 := by omega
        rw [hsum]
        exact capFinishes_cons hs (ih (used ++ [b]) (time + 1) m' j' (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hadd))

private theorem bussCapAction_exit {F C : ℕ} (w address q : List Bool) (time e mirror : ℕ)
    (r : Fin 3) (overflow : Bool) :
    holzerLogtimeAction (bussBoundedAddress F C) w time
      (bussCapConfig address q e mirror (.exit r overflow : BussCapState F C)) = none := by
  have hs := bussCapStep_exit (F := F) (C := C) w address q time e mirror r overflow
  cases ha : holzerLogtimeAction (bussBoundedAddress F C) w time
      (bussCapConfig address q e mirror (.exit r overflow : BussCapState F C)) with
  | none => rfl
  | some a => simp [bussStep, ha] at hs

/-- The bounded stage consumes exactly the smaller of the supplied
address length and the budget. An unread suffix is detected by one
local observation, flagged in finite control, and never traversed. -/
theorem bussBoundedAddress_run (F C : ℕ) (w address : List Bool) (time e : ℕ) :
    ∃ (consumed rest : List Bool) (mirror steps : ℕ),
      consumed ++ rest = address ∧
      consumed.length = min address.length ((F + 1) * e + C) ∧
      steps ≤ (F + 1) * e + C + 3 ∧
      let out := bussDivideThreeDigits consumed
      let final := bussCapConfig address out.1 e mirror
        (.exit out.2 (decide (rest ≠ [])) : BussCapState F C)
      bussContinue (bussBoundedAddress F C) w time (some (bussCapEntry F C address e)) steps =
        some final ∧
      holzerLogtimeAction (bussBoundedAddress F C) w (time + steps) final = none := by
  have hblocks := capBlock_run (F := F) (C := C) w address e address [] (time + 1) e 0 rfl
  have hfull := capFinishes_delay (bussCapStep_enter F C w address time e) hblocks
  obtain ⟨consumed, rest, mirror, steps, hsplit, hlen, hexhaust, htime, hrun⟩ := hfull
  have hlen' : address.length = consumed.length + rest.length := by
    rw [← hsplit, List.length_append]
  have hcap : capBlockBudget F e 0 + C = (F + 1) * e + C := by
    simp only [capBlockBudget, Fin.val_zero, Nat.sub_zero]
  rw [hcap] at hlen hexhaust htime
  refine ⟨consumed, rest, mirror, steps, hsplit, ?_, htime, ?_,
    bussCapAction_exit _ _ _ _ _ _ _ _⟩
  · by_cases hs : rest = []
    · have h : consumed.length = address.length := by
        rw [hs, List.length_nil, Nat.add_zero] at hlen'
        exact hlen'.symm
      rw [h, min_eq_left (h.symm.le.trans hlen)]
    · have h := hexhaust hs
      have hb : (F + 1) * e + C ≤ address.length := by omega
      rw [min_eq_right hb]
      exact h
  · simpa only [capAt, List.nil_append] using hrun

/-- Using the ruler exponent bounds the entire capped stage by a
constant multiple of the logarithm of input length. -/
theorem bussBoundedAddress_time (F C n : ℕ) :
    (F + 1) * bussRulerExponent n + C + 3 ≤
      (2 * (F + 1) + C + 3) * (Nat.log 2 (n + 2) + 1) := by
  let L := Nat.log 2 (n + 2) + 1
  have he : bussRulerExponent n ≤ 2 * L := by
    have h := bussRulerExponent_time n
    change bussRulerExponent n + 2 ≤ 2 * L at h
    omega
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  change (F + 1) * bussRulerExponent n + C + 3 ≤ (2 * (F + 1) + C + 3) * L
  calc
    _ ≤ (F + 1) * (2 * L) + (C + 3) * L := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ he)
        (Nat.le_mul_of_pos_right _ (by omega))
    _ = (2 * (F + 1)) * L + (C + 3) * L := by
      rw [← Nat.mul_assoc, Nat.mul_comm (F + 1) 2]
    _ = _ := by rw [← Nat.add_mul, ← Nat.add_assoc]

private theorem capBinaryFold_lower (bits : List Bool) (acc : ℕ) :
    acc * 2 ^ bits.length ≤ bits.foldl (fun n b => 2 * n + b.toNat) acc := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bits ih =>
      rw [List.length_cons, pow_succ, List.foldl_cons]
      calc
        _ = (2 * acc) * 2 ^ bits.length := by ac_rfl
        _ ≤ (2 * acc + b.toNat) * 2 ^ bits.length :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := ih _

/-- A canonical address longer than a positive bit budget encodes an
index outside any output of length at most two to that budget. -/
theorem bussCanonicalAddress_overlong {address : List Bool} {budget : ℕ}
    (hcanonical : HolzerCanonicalLogtimeAddress address)
    (hbudget : 0 < budget) (hover : budget < address.length) :
    2 ^ budget ≤ bussBinaryValue address := by
  rcases hcanonical with rfl | rfl | ⟨bits, rfl⟩
  · simp at hover
  · simp only [List.length_singleton] at hover
    omega
  · have hlen : budget ≤ bits.length := Nat.le_of_lt_succ hover
    change 2 ^ budget ≤ bits.foldl (fun n b => 2 * n + b.toNat) 1
    have hlower := capBinaryFold_lower bits 1
    rw [Nat.one_mul] at hlower
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hlen).trans hlower


end

end Agafonov.Closing.Holzer2
