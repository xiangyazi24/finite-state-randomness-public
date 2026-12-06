module
public import Agafonov.Holzer.LogtimeAccessibility
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# Division by three on the Buss tapes

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. Read an
MSB-first output address on tape one and write the token-index quotient
on tape two. The six digit cases retain a remainder in finite control.
This stage takes one action per supplied digit and one at the blank.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open Agafonov.Holzer.Logspace

/-- The six finite-control cases of long division by three. -/
def bussDivThreeDigit (r : Fin 3) (b : Bool) : Bool × Fin 3 :=
  if r = 0 then (false, if b then 1 else 0)
  else if r = 1 then (b, if b then 0 else 2)
  else (true, if b then 2 else 1)

/-- The digit step preserves the quotient and remainder balance. -/
theorem bussDivThreeDigit_spec (r : Fin 3) (b : Bool) :
    2 * r.val + b.toNat =
      3 * (bussDivThreeDigit r b).1.toNat + (bussDivThreeDigit r b).2.val := by
  fin_cases r <;> cases b <;> rfl

def divideThreeAccum (state : List Bool × Fin 3) (b : Bool) :
    List Bool × Fin 3 :=
  let digit := bussDivThreeDigit state.2 b
  (state.1 ++ [digit.1], digit.2)

/-- The quotient digits have the same width as the supplied address.
Leading zeros represent zero quotient bits exactly as in long division. -/
def bussDivideThreeDigits (address : List Bool) : List Bool × Fin 3 :=
  address.foldl divideThreeAccum ([], 0)

/-- Value of an MSB-first binary word in the Buss address convention. -/
def bussBinaryValue (address : List Bool) : ℕ :=
  address.foldl (fun n b => 2 * n + b.toNat) 0

/-- Appending a least significant digit doubles the previous value
and adds that digit. -/
theorem bussBinaryValue_snoc (bs : List Bool) (b : Bool) :
    bussBinaryValue (bs ++ [b]) = 2 * bussBinaryValue bs + b.toNat := by
  rewrite [bussBinaryValue, List.foldl_append]
  rfl

private theorem divideThreeDigits_snoc (bs : List Bool) (b : Bool) :
    bussDivideThreeDigits (bs ++ [b]) = divideThreeAccum (bussDivideThreeDigits bs) b := by
  rewrite [bussDivideThreeDigits, List.foldl_append]
  rfl

private theorem divideThreeDigits_invariant (address : List Bool) :
    (bussDivideThreeDigits address).1.length = address.length ∧
      bussBinaryValue address = 3 * bussBinaryValue (bussDivideThreeDigits address).1 +
        (bussDivideThreeDigits address).2.val := by
  induction address using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton bs b ih =>
      obtain ⟨hlen, hvalue⟩ := ih
      rw [divideThreeDigits_snoc]
      let Q := (bussDivideThreeDigits bs).1
      let r := (bussDivideThreeDigits bs).2
      let digit := bussDivThreeDigit r b
      change (Q ++ [digit.1]).length = (bs ++ [b]).length ∧
        bussBinaryValue (bs ++ [b]) = 3 * bussBinaryValue (Q ++ [digit.1]) + digit.2.val
      constructor
      · rewrite [List.length_append, List.length_append, hlen]
        rfl
      · rw [bussBinaryValue_snoc, bussBinaryValue_snoc]
        have hstep := bussDivThreeDigit_spec r b
        change bussBinaryValue bs = 3 * bussBinaryValue Q + r.val at hvalue
        change 2 * r.val + b.toNat = 3 * digit.1.toNat + digit.2.val at hstep
        omega

/-- The emitted binary word and the final finite remainder implement
ordinary quotient and remainder for the full supplied address. -/
theorem bussDivideThreeDigits_spec (address : List Bool) :
    (bussDivideThreeDigits address).1.length = address.length ∧
    bussBinaryValue (bussDivideThreeDigits address).1 = bussBinaryValue address / 3 ∧
    (bussDivideThreeDigits address).2.val = bussBinaryValue address % 3 := by
  obtain ⟨hlen, hval⟩ := divideThreeDigits_invariant address
  have hr := (bussDivideThreeDigits address).2.isLt
  exact ⟨hlen, by omega, by omega⟩

abbrev DivideCell := Option (Bool ⊕ Fin 0)
abbrev DivideActions := Fin 3 → DivideCell × Move

/-- Codes 0 through 2 are the running remainders; codes 3 through 5
are the same remainders at exit. -/
def bussDivideThreeState (halted : Bool) (r : Fin 3) : Fin 6 :=
  ⟨if halted then r.val + 3 else r.val, by
    have hr := r.isLt
    cases halted <;> simp <;> omega⟩

def divideWrite (seen : Fin 3 → DivideCell) (b : Bool) : DivideActions :=
  fun i =>
    if i = 2 then (some (.inl b), .right)
    else if i = 1 then (seen i, .right)
    else (seen i, .stay)

def divideStay (seen : Fin 3 → DivideCell) : DivideActions :=
  fun i => (seen i, .stay)

def divideThreeTable (s : Fin 6) (seen : Fin 3 → DivideCell) :
    Option (Fin 6 × DivideActions) :=
  if hs : s.val < 3 then
    let r : Fin 3 := ⟨s.val, hs⟩
    match seen 1 with
    | some (.inl b) =>
        let d := bussDivThreeDigit r b
        some (bussDivideThreeState false d.2, divideWrite seen d.1)
    | _ => some (bussDivideThreeState true r, divideStay seen)
  else none

/-- A finite-state Buss routine for dividing the supplied address
by three. It makes no input queries. -/
abbrev bussDivideThree : HolzerLogtimeMachine where
  control := 6
  alphabet := 0
  tapes := 1
  start := fun _ => bussDivideThreeState false 0
  accept := fun s => decide (3 ≤ s.val)
  query := fun _ => false
  next := fun s seen _ => divideThreeTable s seen

/-- The address tape is preserved. Its head and the quotient head
are at the end of the already processed prefix; tape zero stays blank. -/
def bussDivideThreeConfig (address quotient : List Bool) (r : Fin 3) (halted : Bool) :
    HolzerLogtimeConfig bussDivideThree :=
  ⟨bussDivideThreeState halted r,
    fun i => if i = 0 then 0 else quotient.length,
    fun i p => if i = 0 then none else
      (if i = 1 then address[p]? else quotient[p]?).map Sum.inl⟩

private def divideSeen (c : HolzerLogtimeConfig bussDivideThree) : Fin 3 → DivideCell :=
  fun i => c.cells i (c.head i)

private def divideAdvance (c : HolzerLogtimeConfig bussDivideThree) (s : Fin 6)
    (a : DivideActions) : HolzerLogtimeConfig bussDivideThree :=
  ⟨s, fun i => (a i).2.apply (c.head i),
    fun i => Function.update (c.cells i) (c.head i) (a i).1⟩

private theorem divideConfig_eq {c d : HolzerLogtimeConfig bussDivideThree}
    (hs : c.state = d.state) (hh : c.head = d.head) (hc : c.cells = d.cells) : c = d := by
  cases c
  cases d
  cases hs
  cases hh
  cases hc
  rfl

private theorem divideRun_succ {w address : List Bool} {candidate : Option Bool} {t : ℕ}
    {c : HolzerLogtimeConfig bussDivideThree} {s : Fin 6} {a : DivideActions}
    (hr : holzerLogtimeRun bussDivideThree w address candidate t = some c)
    (ha : holzerLogtimeAction bussDivideThree w t c = some (s, a)) :
    holzerLogtimeRun bussDivideThree w address candidate (t + 1) =
      some (divideAdvance c s a) := by
  rewrite [holzerLogtimeRun, hr, Option.bind_some, ha]
  rfl

private theorem divideInitial_eq (address : List Bool) (candidate : Option Bool) :
    holzerLogtimeInitial bussDivideThree address candidate =
      bussDivideThreeConfig address [] 0 false := by
  refine divideConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> rfl
  · funext i p
    fin_cases i <;> rfl

private theorem divideWritten_digit (q : List Bool) (b : Bool) :
    Function.update (fun j => q[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 0)) q.length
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

private theorem divideAdvance_write (address q : List Bool) (r r' : Fin 3) (b : Bool) :
    divideAdvance (bussDivideThreeConfig address q r false)
        (bussDivideThreeState false r')
        (divideWrite (divideSeen (bussDivideThreeConfig address q r false)) b) =
      bussDivideThreeConfig address (q ++ [b]) r' false := by
  refine divideConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> simp [divideAdvance, divideWrite, bussDivideThreeConfig, Move.apply]
  · funext i
    fin_cases i
    · change Function.update (fun _ : ℕ => (none : DivideCell)) 0 none =
        (fun _ => none)
      exact Function.update_eq_self _ _
    · change Function.update (fun p => address[p]?.map (Sum.inl : Bool → Bool ⊕ Fin 0))
        q.length (address[q.length]?.map Sum.inl) = (fun p => address[p]?.map Sum.inl)
      exact Function.update_eq_self _ _
    · exact divideWritten_digit q b

private theorem divideAdvance_stay (address q : List Bool) (r : Fin 3) :
    divideAdvance (bussDivideThreeConfig address q r false)
        (bussDivideThreeState true r)
        (divideStay (divideSeen (bussDivideThreeConfig address q r false))) =
      bussDivideThreeConfig address q r true := by
  refine divideConfig_eq ?_ ?_ ?_
  · rfl
  · rfl
  · funext i
    change Function.update ((bussDivideThreeConfig address q r false).cells i)
      ((bussDivideThreeConfig address q r false).head i)
      ((bussDivideThreeConfig address q r false).cells i
        ((bussDivideThreeConfig address q r false).head i)) =
      (bussDivideThreeConfig address q r false).cells i
    exact Function.update_eq_self _ _

private theorem divideAction_digit (w address q : List Bool) (t : ℕ) (r : Fin 3)
    (b : Bool) (hb : address[q.length]? = some b) :
    holzerLogtimeAction bussDivideThree w t (bussDivideThreeConfig address q r false) =
      some (bussDivideThreeState false (bussDivThreeDigit r b).2,
        divideWrite (divideSeen (bussDivideThreeConfig address q r false))
          (bussDivThreeDigit r b).1) := by
  have hseen : divideSeen (bussDivideThreeConfig address q r false) 1 = some (.inl b) := by
    change address[q.length]?.map (Sum.inl : Bool → Bool ⊕ Fin 0) = _
    rewrite [hb]
    rfl
  change divideThreeTable (bussDivideThreeState false r)
    (divideSeen (bussDivideThreeConfig address q r false)) = _
  have hr : (bussDivideThreeState false r).val < 3 := r.isLt
  simp only [divideThreeTable, dite_eq_left hr, hseen]
  rfl

private theorem divideAction_blank (w address q : List Bool) (t : ℕ) (r : Fin 3)
    (hb : address[q.length]? = none) :
    holzerLogtimeAction bussDivideThree w t (bussDivideThreeConfig address q r false) =
      some (bussDivideThreeState true r, divideStay
        (divideSeen (bussDivideThreeConfig address q r false))) := by
  have hseen : divideSeen (bussDivideThreeConfig address q r false) 1 = none := by
    change address[q.length]?.map (Sum.inl : Bool → Bool ⊕ Fin 0) = _
    rewrite [hb]
    rfl
  change divideThreeTable (bussDivideThreeState false r)
    (divideSeen (bussDivideThreeConfig address q r false)) = _
  have hr : (bussDivideThreeState false r).val < 3 := r.isLt
  simp only [divideThreeTable, dite_eq_left hr, hseen]
  rfl

/-- The halted remainder has no next instruction on any input. -/
theorem bussDivideThree_exit_blocked (w address q : List Bool) (t : ℕ) (r : Fin 3) :
    holzerLogtimeAction bussDivideThree w t (bussDivideThreeConfig address q r true) = none := by
  change divideThreeTable (bussDivideThreeState true r)
    (divideSeen (bussDivideThreeConfig address q r true)) = none
  have hr : ¬ (bussDivideThreeState true r).val < 3 := by
    change ¬ r.val + 3 < 3
    omega
  rw [divideThreeTable, dite_eq_right hr]

/-- One instruction per digit reaches the quotient and remainder
of the consumed prefix, even when an arbitrary suffix remains. -/
theorem bussDivideThree_prefix_run (w consumed suffix : List Bool) (candidate : Option Bool) :
    holzerLogtimeRun bussDivideThree w (consumed ++ suffix) candidate consumed.length =
      some (bussDivideThreeConfig (consumed ++ suffix) (bussDivideThreeDigits consumed).1
        (bussDivideThreeDigits consumed).2 false) := by
  induction consumed using List.reverseRecOn generalizing suffix with
  | nil =>
      change some (holzerLogtimeInitial bussDivideThree suffix candidate) =
        some (bussDivideThreeConfig suffix [] 0 false)
      rw [divideInitial_eq]
  | append_singleton bs b ih =>
      have hr := ih (b :: suffix)
      have haddr : (bs ++ [b]) ++ suffix = bs ++ b :: suffix := List.append_assoc bs [b] suffix
      have hlen := (bussDivideThreeDigits_spec bs).1
      let q := (bussDivideThreeDigits bs).1
      let r := (bussDivideThreeDigits bs).2
      let address := bs ++ b :: suffix
      have hb : address[q.length]? = some b := by
        change (bs ++ b :: suffix)[(bussDivideThreeDigits bs).1.length]? = some b
        rewrite [hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have ha := divideAction_digit w address q bs.length r b hb
      rw [haddr, List.length_append, List.length_singleton, divideThreeDigits_snoc]
      change holzerLogtimeRun bussDivideThree w address candidate (bs.length + 1) =
        some (bussDivideThreeConfig address (q ++ [(bussDivThreeDigit r b).1])
          (bussDivThreeDigit r b).2 false)
      rw [divideRun_succ hr ha, divideAdvance_write]

/-- After the last digit, one blank-reading step exits. The exact
configuration exposes the unchanged address and the written quotient. -/
theorem bussDivideThree_exit_run (w address : List Bool) (candidate : Option Bool) :
    holzerLogtimeRun bussDivideThree w address candidate (address.length + 1) =
      some (bussDivideThreeConfig address (bussDivideThreeDigits address).1
        (bussDivideThreeDigits address).2 true) := by
  have hr := bussDivideThree_prefix_run w address [] candidate
  rw [List.append_nil] at hr
  let q := (bussDivideThreeDigits address).1
  let r := (bussDivideThreeDigits address).2
  have hlen : q.length = address.length := (bussDivideThreeDigits_spec address).1
  have hb : address[q.length]? = none := List.getElem?_eq_none_iff.mpr hlen.ge
  have ha := divideAction_blank w address q address.length r hb
  rw [divideRun_succ hr ha, divideAdvance_stay]

/-- The exact quotient, the remainder in exit control, and the preserved
address are available after `address.length + 1` local instructions.
The time bound is linear in the length of the supplied address. -/
theorem bussDivideThree_halts (w address : List Bool) (candidate : Option Bool) :
    let q := (bussDivideThreeDigits address).1
    let r := (bussDivideThreeDigits address).2
    let c := bussDivideThreeConfig address q r true
    holzerLogtimeRun bussDivideThree w address candidate (address.length + 1) = some c ∧
      holzerLogtimeAction bussDivideThree w (address.length + 1) c = none ∧
      c.head 1 = address.length ∧ c.head 2 = address.length ∧
      c.cells 1 = (fun p => address[p]?.map Sum.inl) ∧
      c.cells 2 = (fun p => q[p]?.map Sum.inl) ∧
      bussBinaryValue q = bussBinaryValue address / 3 ∧
      c.state.val = bussBinaryValue address % 3 + 3 := by
  obtain ⟨hlen, hq, hr⟩ := bussDivideThreeDigits_spec address
  refine ⟨bussDivideThree_exit_run w address candidate, bussDivideThree_exit_blocked _ _ _ _ _,
    hlen, hlen, rfl, rfl, hq, ?_⟩
  change (bussDivideThreeDigits address).2.val + 3 = bussBinaryValue address % 3 + 3
  rw [hr]


end Agafonov.Closing.Holzer2
