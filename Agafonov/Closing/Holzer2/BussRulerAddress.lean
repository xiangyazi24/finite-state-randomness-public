module
public import Agafonov.Closing.Holzer2.BussBoundedAddress
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# The length ruler followed by the bounded address sweep

Buss (1987), Sections 2–3. One extra work tape stays untouched during
the length probes. The dispatch passes the ruler and original address to
the bounded sweep, which writes its quotient on the extra tape.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

/-- Add a stationary work tape at the end, retaining the oracle tape at
index zero and the supplied address at index one. -/
abbrev BussRoutine.withWorkTape {g t c : ℕ} (F : BussRoutine g t c) : BussRoutine g (t + 1) c where
  start := F.start
  accept := F.accept
  query := F.query
  next := fun s seen reply =>
    (F.next s (Fin.init seen) reply).map fun (s', a) =>
      (s', Fin.snoc a (seen (Fin.last (t + 2)), .stay))

/-- Lift a configuration with an arbitrary fixed head and content on
the appended tape. -/
def bussWorkTapeConfig {g t c : ℕ} (F : BussRoutine g t c)
    (z : HolzerLogtimeConfig F.toMachine) (extraHead : ℕ)
    (extraCells : ℕ → Option (Bool ⊕ Fin g)) : HolzerLogtimeConfig F.withWorkTape.toMachine :=
  ⟨z.state, Fin.snoc z.head extraHead, Fin.snoc z.cells extraCells⟩

private theorem bussRulerAddress_config_eq {M : HolzerLogtimeMachine}
    {z z' : HolzerLogtimeConfig M} (hs : z.state = z'.state)
    (hh : z.head = z'.head) (hc : z.cells = z'.cells) : z = z' := by
  cases z
  cases z'
  cases hs
  cases hh
  cases hc
  rfl

/-- The extra tape does not affect any local instruction, including its
input-oracle response. An enabled action leaves that tape stationary. -/
theorem bussWorkTape_action {g t c : ℕ} (F : BussRoutine g t c) (w : List Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) (extraHead : ℕ) (extraCells : ℕ → Option (Bool ⊕ Fin g)) :
    holzerLogtimeAction F.withWorkTape.toMachine w time (bussWorkTapeConfig F z extraHead extraCells) =
      (holzerLogtimeAction F.toMachine w time z).map
        (fun (s, a) => (s, Fin.snoc a (extraCells extraHead, .stay))) := by
  let lift := bussWorkTapeConfig F z extraHead extraCells
  let seen : Fin ((t + 2) + 1) → Option (Bool ⊕ Fin g) := fun i => lift.cells i (lift.head i)
  have hseen : Fin.init seen = fun i => z.cells i (z.head i) := by
    funext i
    change Fin.snoc (α := fun _ => ℕ → Option (Bool ⊕ Fin g)) z.cells extraCells i.castSucc
        (Fin.snoc (α := fun _ => ℕ) z.head extraHead i.castSucc) =
      z.cells i (z.head i)
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hlast : seen (Fin.last (t + 2)) = extraCells extraHead := by
    change Fin.snoc (α := fun _ => ℕ → Option (Bool ⊕ Fin g)) z.cells extraCells (Fin.last (t + 2))
      (Fin.snoc (α := fun _ => ℕ) z.head extraHead (Fin.last (t + 2))) = extraCells extraHead
    rw [Fin.snoc_last, Fin.snoc_last]
  have hindex : lift.cells 0 = z.cells 0 := by
    change Fin.snoc (α := fun _ => ℕ → Option (Bool ⊕ Fin g)) z.cells extraCells
      (0 : Fin ((t + 2) + 1)) = z.cells 0
    rw [show (0 : Fin ((t + 2) + 1)) = (0 : Fin (t + 2)).castSucc from rfl, Fin.snoc_castSucc]
  change (F.next z.state (Fin.init seen)
      (if F.query z.state then some w[holzerLogtimeAddress time (lift.cells 0)]? else none)).map
        (fun (s, a) => (s, Fin.snoc (α := fun _ => Option (Bool ⊕ Fin g) × Move)
          a (seen (Fin.last (t + 2)), Move.stay))) = _
  rewrite [hseen, hlast, hindex, holzerLogtimeAction]
  rfl

private theorem bussWorkTape_write {g t c : ℕ} (F : BussRoutine g t c)
    (z : HolzerLogtimeConfig F.toMachine) (s : Fin c)
    (a : Fin (t + 2) → Option (Bool ⊕ Fin g) × Move)
    (extraHead : ℕ) (extraCells : ℕ → Option (Bool ⊕ Fin g)) :
    bussWrite F.withWorkTape.toMachine s (Fin.snoc a (extraCells extraHead, .stay))
        (bussWorkTapeConfig F z extraHead extraCells) =
      bussWorkTapeConfig F (bussWrite F.toMachine s a z) extraHead extraCells := by
  refine bussRulerAddress_config_eq ?_ ?_ ?_
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bussWrite, bussWorkTapeConfig, Fin.snoc_last, Move.apply]
    · simp only [bussWrite, bussWorkTapeConfig, Fin.snoc_castSucc]
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [bussWrite, bussWorkTapeConfig, Fin.snoc_last, Function.update_eq_self]
    · simp only [bussWrite, bussWorkTapeConfig, Fin.snoc_castSucc]

/-- One widened step is the old step with the extra tape carried
unchanged. -/
theorem bussWorkTape_step {g t c : ℕ} (F : BussRoutine g t c) (w : List Bool) (time : ℕ)
    (z : HolzerLogtimeConfig F.toMachine) (extraHead : ℕ) (extraCells : ℕ → Option (Bool ⊕ Fin g)) :
    bussStep F.withWorkTape.toMachine w time (bussWorkTapeConfig F z extraHead extraCells) =
      (bussStep F.toMachine w time z).map (fun v => bussWorkTapeConfig F v extraHead extraCells) := by
  simp only [bussStep, bussWorkTape_action]
  cases holzerLogtimeAction F.toMachine w time z with
  | none => rfl
  | some inst =>
    obtain ⟨s, a⟩ := inst
    exact congrArg some (bussWorkTape_write F z s a extraHead extraCells)

private theorem bussWorkTape_initial {g t c : ℕ} (F : BussRoutine g t c)
    (address : List Bool) (candidate : Option Bool) :
    holzerLogtimeInitial F.withWorkTape.toMachine address candidate =
      bussWorkTapeConfig F (holzerLogtimeInitial F.toMachine address candidate) 0 (fun _ => none) := by
  refine bussRulerAddress_config_eq ?_ ?_ ?_
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [holzerLogtimeInitial, bussWorkTapeConfig, Fin.snoc_last]
    · simp only [holzerLogtimeInitial, bussWorkTapeConfig, Fin.snoc_castSucc]
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : t + 2 ≠ 1 := by omega
      simp only [holzerLogtimeInitial, bussWorkTapeConfig, Fin.snoc_last, Fin.val_last, ite_eq_right h]
    · simp only [holzerLogtimeInitial, bussWorkTapeConfig, Fin.snoc_castSucc, Fin.val_castSucc]

/-- The initial extra tape is blank and stays at its origin throughout
the widened run. The old evaluator uses the original absolute time. -/
theorem bussWorkTape_run {g t c : ℕ} (F : BussRoutine g t c) (w address : List Bool)
    (candidate : Option Bool) (time : ℕ) :
    holzerLogtimeRun F.withWorkTape.toMachine w address candidate time =
      (holzerLogtimeRun F.toMachine w address candidate time).map (fun z =>
        bussWorkTapeConfig F z 0 (fun _ => none)) := by
  induction time with
  | zero => exact congrArg some (bussWorkTape_initial F address candidate)
  | succ time ih =>
    simp only [bussRun_succ, ih]
    cases holzerLogtimeRun F.toMachine w address candidate time with
    | none => rfl
    | some z => exact bussWorkTape_step F w time z 0 (fun _ => none)

noncomputable section

/-- The length ruler on the five-tape interface. -/
abbrev bussLengthRulerWide : BussRoutine 1 3 3 :=
  (BussRoutine.ofMachine bussLengthRuler).withWorkTape

/-- The address sweep on the same typed tape interface. -/
abbrev bussBoundedAddressRoutine (F C : ℕ) :
    BussRoutine 1 3 (bussBoundedAddress F C).control :=
  BussRoutine.ofMachine (bussBoundedAddress F C)

/-- Execute the length ruler, dispatch, and then sweep the bounded address. -/
def bussRulerAddress (F C : ℕ) : HolzerLogtimeMachine :=
  bussCompose bussLengthRulerWide (bussBoundedAddressRoutine F C)

/-- An exit from the composed address sweep records the exact remainder
and overflow bit in its right-hand control state. -/
def bussRulerAddressExit (F C : ℕ) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (r : Fin 3) (overflow : Bool) :
    HolzerLogtimeConfig (bussRulerAddress F C) :=
  bussComposeRight bussLengthRulerWide (bussBoundedAddressRoutine F C) candidate
    (bussCapConfig address quotient e mirror (.exit r overflow))

private theorem bussRulerAddress_restart (F C : ℕ) (address : List Bool)
    (candidate : Option Bool) (e : ℕ) :
    bussRestart (bussBoundedAddressRoutine F C) candidate
        (bussWorkTapeConfig (BussRoutine.ofMachine bussLengthRuler)
          (bussRulerConfig address 2 e) 0 (fun _ => none)) =
      bussCapEntry F C address e := by
  refine bussRulerAddress_config_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i j
    fin_cases i <;> rfl

/-- The right-hand exit has the nonoverflow acceptance bit. -/
theorem bussRulerAddressExit_accept (F C : ℕ) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (r : Fin 3) (overflow : Bool) :
    (bussRulerAddress F C).accept
      (bussRulerAddressExit F C candidate address quotient e mirror r overflow).state =
      !overflow := by
  unfold bussRulerAddressExit bussRulerAddress
  let z : HolzerLogtimeConfig (bussBoundedAddressRoutine F C).toMachine :=
    bussCapConfig address quotient e mirror (.exit r overflow)
  exact (bussComposeRight_accept bussLengthRulerWide (bussBoundedAddressRoutine F C)
    candidate z).trans (bussCapExit_accept address quotient e mirror r overflow)

/-- The composed exit has the quotient head after the emitted digits,
and the quotient tape holds exactly those digits. -/
theorem bussRulerAddressExit_quotient (F C : ℕ) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (r : Fin 3) (overflow : Bool) :
    let z := bussRulerAddressExit F C candidate address quotient e mirror r overflow
    z.head 4 = quotient.length ∧ z.cells 4 = fun i => quotient[i]?.map Sum.inl :=
  ⟨rfl, rfl⟩

/-- Recover the sweep's result from the stopped composite control. -/
def bussRulerAddressFlags (F C : ℕ) (s : Fin (bussRulerAddress F C).control) :
    Option (Fin 3 × Bool) :=
  (bussComposeRightState bussLengthRulerWide (bussBoundedAddressRoutine F C) s).bind
    (bussCapExitFlags F C)

/-- The final control carries forward the remainder and overflow flag. -/
theorem bussRulerAddressExit_flags (F C : ℕ) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (r : Fin 3) (overflow : Bool) :
    bussRulerAddressFlags F C
      (bussRulerAddressExit F C candidate address quotient e mirror r overflow).state =
      some (r, overflow) := by
  unfold bussRulerAddressFlags bussRulerAddressExit
  let z : HolzerLogtimeConfig (bussBoundedAddressRoutine F C).toMachine :=
    bussCapConfig address quotient e mirror (.exit r overflow)
  have hz := bussComposeRightState_config bussLengthRulerWide
    (bussBoundedAddressRoutine F C) candidate z
  exact (congrArg (fun o => o.bind (bussCapExitFlags F C)) hz).trans
    (bussCapExitFlags_config F C address quotient e mirror r overflow)

private theorem bussRulerAddress_time (F C n sweep : ℕ)
    (hs : sweep ≤ (F + 1) * bussRulerExponent n + C + 3) :
    bussRulerExponent n + 2 + 1 + sweep ≤
      (2 * (F + 1) + C + 6) * (Nat.log 2 (n + 2) + 1) := by
  let L := Nat.log 2 (n + 2) + 1
  have hfirst : bussRulerExponent n + 2 ≤ 2 * L := bussRulerExponent_time n
  have hlast : sweep ≤ (2 * (F + 1) + C + 3) * L := hs.trans (bussBoundedAddress_time F C n)
  have hL : 1 ≤ L := by
    dsimp [L]
    omega
  have he : (2 * (F + 1) + C + 6) * L = 2 * L + (2 * (F + 1) + C + 3) * L + L := by
    ring
  change bussRulerExponent n + 2 + 1 + sweep ≤ (2 * (F + 1) + C + 6) * L
  rw [he]
  omega

/-- The ruler and sweep run in logarithmic time. The right-hand exit
records the exact overflow test, quotient digits, and finite remainder
of the consumed prefix of the input address. -/
theorem bussRulerAddress_run (F C : ℕ) (w address : List Bool) (candidate : Option Bool) :
    let e := bussRulerExponent w.length
    let budget := (F + 1) * e + C
    ∃ (consumed rest : List Bool) (mirror sweep : ℕ),
      consumed ++ rest = address ∧ consumed.length = min address.length budget ∧
      (rest ≠ [] ↔ budget < address.length) ∧
      sweep ≤ budget + 3 ∧
      let time := e + 2 + 1 + sweep
      let out := bussDivideThreeDigits consumed
      let z := bussRulerAddressExit F C candidate address out.1 e mirror out.2 (decide (rest ≠ []))
      time ≤ (2 * (F + 1) + C + 6) * (Nat.log 2 (w.length + 2) + 1) ∧
      holzerLogtimeRun (bussRulerAddress F C) w address candidate time = some z ∧
      holzerLogtimeAction (bussRulerAddress F C) w time z = none ∧
      (bussRulerAddress F C).accept z.state = !(decide (rest ≠ [])) ∧
      z.head 4 = consumed.length ∧
      z.cells 4 = (fun i => out.1[i]?.map Sum.inl) ∧
      bussBinaryValue out.1 = bussBinaryValue consumed / 3 ∧ out.2.val = bussBinaryValue consumed % 3 := by
  let e := bussRulerExponent w.length
  let budget := (F + 1) * e + C
  let wide := bussWorkTapeConfig (BussRoutine.ofMachine bussLengthRuler)
    (bussRulerConfig address 2 e) 0 (fun _ => none)
  have hr : holzerLogtimeRun bussLengthRulerWide.toMachine w address candidate (e + 2) =
      some wide := by
    change holzerLogtimeRun (BussRoutine.ofMachine bussLengthRuler).withWorkTape.toMachine
      w address candidate (e + 2) = some wide
    rewrite [bussWorkTape_run]
    change (holzerLogtimeRun bussLengthRuler w address candidate (e + 2)).map _ = some wide
    exact congrArg (Option.map (fun z => bussWorkTapeConfig (BussRoutine.ofMachine bussLengthRuler)
      z 0 (fun _ => none))) (bussLengthRuler_exit_run w address candidate)
  have hb : holzerLogtimeAction bussLengthRulerWide.toMachine w (e + 2) wide = none := by
    have hhalt := (bussLengthRuler_halts w address candidate).2.2
    calc
      _ = (holzerLogtimeAction bussLengthRuler w (e + 2) (bussRulerConfig address 2 e)).map
          (fun (s, a) => (s, Fin.snoc a (none, .stay))) :=
        bussWorkTape_action (BussRoutine.ofMachine bussLengthRuler) w (e + 2)
          (bussRulerConfig address 2 e) 0 (fun _ => none)
      _ = none := by
        rewrite [hhalt]
        rfl
  obtain ⟨consumed, rest, mirror, sweep, hsplit, hlen, htime, hsweep, hblocked⟩ :=
    bussBoundedAddress_run F C w address (e + 2 + 1) e
  let out := bussDivideThreeDigits consumed
  let exit := bussCapConfig (F := F) (C := C) address out.1 e mirror (.exit out.2 (decide (rest ≠ [])))
  have hentry : bussRestart (bussBoundedAddressRoutine F C) candidate wide =
      bussCapEntry F C address e :=
    bussRulerAddress_restart F C address candidate e
  have hc : bussContinue (bussBoundedAddressRoutine F C).toMachine w (e + 2 + 1)
      (some (bussRestart (bussBoundedAddressRoutine F C) candidate wide)) sweep = some exit := by
    rw [hentry]
    exact hsweep
  have hrest : rest ≠ [] ↔ budget < address.length := by
    have hsize : consumed.length + rest.length = address.length := by
      rw [← List.length_append, hsplit]
    constructor
    · intro hne
      have hp : 0 < rest.length := by
        cases rest with
        | nil => exact (hne rfl).elim
        | cons b bs => exact Nat.succ_pos bs.length
      by_contra hn
      have hfull : consumed.length = address.length := hlen.trans (min_eq_left (by omega))
      omega
    · intro hgt hn
      rw [hn, List.length_nil, Nat.add_zero] at hsize
      have hfull : consumed.length = budget := hlen.trans (min_eq_right hgt.le)
      omega
  obtain ⟨hlq, hq, hmod⟩ := bussDivideThreeDigits_spec consumed
  refine ⟨consumed, rest, mirror, sweep, hsplit, hlen, hrest, htime,
    bussRulerAddress_time F C w.length sweep htime, ?_, ?_, ?_, ?_, ?_, hq, hmod⟩
  · exact bussCompose_run bussLengthRulerWide (bussBoundedAddressRoutine F C) w address candidate
      (e + 2) sweep wide exit hr hb hc
  · exact bussComposeRight_blocked bussLengthRulerWide (bussBoundedAddressRoutine F C)
      w candidate (e + 2 + 1 + sweep) exit hblocked
  · exact bussRulerAddressExit_accept F C candidate address out.1 e mirror out.2 (decide (rest ≠ []))
  · exact (bussRulerAddressExit_quotient F C candidate address out.1 e mirror out.2
      (decide (rest ≠ []))).1.trans hlq
  · exact (bussRulerAddressExit_quotient F C candidate address out.1 e mirror out.2
      (decide (rest ≠ []))).2


end

end Agafonov.Closing.Holzer2
