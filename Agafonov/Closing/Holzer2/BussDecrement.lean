module
public import Agafonov.Closing.Holzer2.BussLengthRuler
public import Agafonov.Closing.Holzer2.BussDivideThree
public import Agafonov.Closing.Holzer2.BussComposition
@[expose] public section

/-!
# Binary predecessor on the Buss index tape

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7. Starting
at the last digit, one synchronized pass through the address and
its origin mark supplies the address for a marked input probe.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

/-- Subtract a one-bit borrow from one address digit. The second
component is the borrow passed to the next more significant digit. -/
def bussBorrowDigit (b borrow : Bool) : Bool × Bool := (b != borrow, !b && borrow)

private theorem bussBorrowDigit_balance (b borrow : Bool) :
    b.toNat + 2 * (bussBorrowDigit b borrow).2.toNat =
      (bussBorrowDigit b borrow).1.toNat + borrow.toNat := by
  cases b <;> cases borrow <;> rfl

def bussBorrowAcc (s : List Bool × Bool) (b : Bool) : List Bool × Bool :=
  let d := bussBorrowDigit b s.2
  (d.1 :: s.1, d.2)

/-- Ripple a borrow from the least significant end of a fixed-width numeral. -/
def bussBorrow (bits suffix : List Bool) (borrow : Bool) : List Bool × Bool :=
  bits.reverse.foldl bussBorrowAcc (suffix, borrow)

private theorem bussBorrow_snoc (bits suffix : List Bool) (b borrow : Bool) :
    bussBorrow (bits ++ [b]) suffix borrow =
      bussBorrow bits ((bussBorrowDigit b borrow).1 :: suffix) (bussBorrowDigit b borrow).2 := by
  simp [bussBorrow, List.reverse_append, bussBorrowAcc]

private theorem bussBorrow_append (bits suffix : List Bool) (borrow : Bool) :
    bussBorrow bits suffix borrow = ((bussBorrow bits [] borrow).1 ++ suffix,
      (bussBorrow bits [] borrow).2) := by
  have h (rev : List Bool) (start : List Bool) (carry : Bool) :
      rev.foldl bussBorrowAcc (start ++ suffix, carry) =
        (((rev.foldl bussBorrowAcc (start, carry)).1 ++ suffix),
          (rev.foldl bussBorrowAcc (start, carry)).2) := by
    induction rev generalizing start carry with
    | nil => rfl
    | cons b bs ih =>
      simpa only [List.foldl_cons, bussBorrowAcc, List.cons_append] using
        ih ((bussBorrowDigit b carry).1 :: start) (bussBorrowDigit b carry).2
  exact h bits.reverse [] borrow

private theorem bussBorrowValue_bound (bits : List Bool) :
    bussBinaryValue bits < 2 ^ bits.length := by
  induction bits using List.reverseRecOn with
  | nil => decide
  | append_singleton bits b ih =>
      rw [List.length_append, List.length_singleton, pow_succ, bussBinaryValue_snoc]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The predecessor pass preserves width and implements subtraction
with an underflow at exactly zero. -/
theorem bussBorrow_spec (bits : List Bool) (borrow : Bool) :
    let out := bussBorrow bits [] borrow
    out.1.length = bits.length ∧
      bussBinaryValue bits + out.2.toNat * 2 ^ bits.length =
        bussBinaryValue out.1 + borrow.toNat := by
  induction bits using List.reverseRecOn generalizing borrow with
  | nil => cases borrow <;> decide
  | append_singleton bits b ih =>
      let d := bussBorrowDigit b borrow
      let out := bussBorrow bits [] d.2
      rw [bussBorrow_snoc, bussBorrow_append]
      obtain ⟨hlen, hbal⟩ := ih d.2
      change (out.1 ++ [d.1]).length = (bits ++ [b]).length ∧
        bussBinaryValue (bits ++ [b]) + out.2.toNat * 2 ^ (bits ++ [b]).length =
          bussBinaryValue (out.1 ++ [d.1]) + borrow.toNat
      constructor
      · simp only [List.length_append, List.length_singleton]
        exact congrArg (fun n => n + 1) hlen
      · rw [List.length_append, List.length_singleton, pow_succ,
          bussBinaryValue_snoc, bussBinaryValue_snoc]
        have hd := bussBorrowDigit_balance b borrow
        change b.toNat + 2 * d.2.toNat = d.1.toNat + borrow.toNat at hd
        change bussBinaryValue bits + out.2.toNat * 2 ^ bits.length =
          bussBinaryValue out.1 + d.2.toNat at hbal
        rw [show out.2.toNat * (2 ^ bits.length * 2) =
          2 * (out.2.toNat * 2 ^ bits.length) by ac_rfl]
        omega

/-- With an incoming borrow of one, underflow detects zero.
Without underflow the address represents its ordinary predecessor. -/
theorem bussBorrow_predecessor (bits : List Bool) :
    let out := bussBorrow bits [] true
    (out.2 = true ↔ bussBinaryValue bits = 0) ∧
      (out.2 = false → bussBinaryValue out.1 + 1 = bussBinaryValue bits) := by
  let out := bussBorrow bits [] true
  obtain ⟨hwidth, hbal⟩ := bussBorrow_spec bits true
  have hbound := bussBorrowValue_bound out.1
  change (out.2 = true ↔ bussBinaryValue bits = 0) ∧ _
  change out.1.length = bits.length at hwidth
  change bussBinaryValue bits + out.2.toNat * 2 ^ bits.length =
    bussBinaryValue out.1 + 1 at hbal
  rw [hwidth] at hbound
  cases h : out.2 with
  | false =>
      simp only [h, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at hbal
      constructor
      · constructor
        · intro hfalse
          cases hfalse
        · intro hz
          omega
      · intro _
        exact hbal.symm
  | true =>
      simp only [h, Bool.toNat_true, Nat.one_mul] at hbal
      constructor
      · exact ⟨fun _ => by omega, fun _ => rfl⟩
      · intro hfalse
        cases hfalse

abbrev BorrowCell := Option (Bool ⊕ Fin 1)

private def bussAddressDigit {g : ℕ} (x : Option (Bool ⊕ Fin g)) : Bool :=
  match x with
  | some (.inl _) => true
  | _ => false

private theorem bussAddressDigits {g : ℕ} (bits : List Bool) (m : ℕ)
    (hm : bits.length ≤ m) :
    List.takeWhile bussAddressDigit
      ((List.range m).map (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin g))) =
          bits.map (fun b => some (Sum.inl b)) := by
  induction bits generalizing m with
  | nil =>
      cases m with
      | zero => rfl
      | succ m =>
          rw [List.range_succ_eq_map, List.map_cons]
          rfl
  | cons b bs ih =>
      cases m with
      | zero => simp at hm
      | succ m =>
          have hb : bs.length ≤ m := by simpa using hm
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          change some (Sum.inl b) ::
            List.takeWhile bussAddressDigit
              ((List.range m).map (fun j => bs[j]?.map (Sum.inl : Bool → Bool ⊕ Fin g))) = _
          rw [ih m hb]
          rfl

/-- Once the written tape fits the evaluator's time horizon, a query
sees the ordinary binary numeral with any supplied leading zeros. -/
theorem bussAddressTape_value {g t : ℕ} (bits : List Bool) (ht : bits.length ≤ t + 1) :
    holzerLogtimeAddress t (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin g)) =
      bussBinaryValue bits := by
  change (List.takeWhile bussAddressDigit
    ((List.range (t + 1)).map (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin g)))).foldl _ 0 = _
  rw [bussAddressDigits bits _ ht, List.foldl_map]
  rfl

def borrowCode : Bool × Bool ≃ Fin 4 := by
  exact Fintype.equivFin _

def borrowActions (seen : Fin 4 → BorrowCell) (digit origin : Bool) :
    Fin 4 → BorrowCell × Move :=
  fun i => (if i = 0 then some (.inl digit) else seen i,
    if !origin && (decide (i = 0) || decide (i = 3)) then .left else .stay)

/-- A local finite-control decrement. The state records the borrow
and whether both synchronized heads have reached the origin. -/
abbrev bussDecrement : HolzerLogtimeMachine where
  control := 4
  alphabet := 1
  tapes := 2
  start := fun _ => borrowCode (false, true)
  accept := fun s => !(borrowCode.symm s).2
  query := fun _ => false
  next := fun s seen _ =>
    if (borrowCode.symm s).1 then none
    else match seen 0 with
      | some (.inl b) =>
        let d := bussBorrowDigit b (borrowCode.symm s).2
        let origin := decide (seen 3 = some (.inr 0))
        some (borrowCode (origin, d.2), borrowActions seen d.1 origin)
      | _ => none

/-- Configuration at an arbitrary digit of the index tape. The two
idle tapes retain caller-supplied contents and head positions. -/
def bussBorrowConfig (idle : HolzerLogtimeConfig bussDecrement)
    (bits : List Bool) (i : ℕ) (exit borrow : Bool) : HolzerLogtimeConfig bussDecrement :=
  ⟨borrowCode (exit, borrow),
    fun j => if j = 0 ∨ j = 3 then i else idle.head j,
    fun j => if j = 0 then fun p => bits[p]?.map Sum.inl
      else if j = 3 then bussRulerMirrorTape else idle.cells j⟩

private theorem bussBorrowBit_update (bs tail : List Bool) (b out : Bool) :
    Function.update (fun p => (bs ++ b :: tail)[p]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))
        bs.length (some (.inl out)) =
      fun p => (bs ++ out :: tail)[p]?.map Sum.inl := by
  funext p
  rcases lt_trichotomy p bs.length with hp | rfl | hp
  · rw [Function.update_of_ne hp.ne, List.getElem?_append_left hp, List.getElem?_append_left hp]
  · rw [Function.update_self, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · rw [Function.update_of_ne hp.ne', List.getElem?_append_right hp.le,
      List.getElem?_append_right hp.le]
    obtain ⟨i, hi⟩ : ∃ i, p - bs.length = i + 1 := ⟨p - bs.length - 1, by omega⟩
    rw [hi]
    rfl

private theorem bussBorrow_step (w : List Bool) (time : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bs tail : List Bool) (b borrow : Bool) :
    let d := bussBorrowDigit b borrow
    bussStep bussDecrement w time (bussBorrowConfig idle (bs ++ b :: tail) bs.length false borrow) =
      some (bussBorrowConfig idle (bs ++ d.1 :: tail) (bs.length - 1) (decide (bs.length = 0)) d.2) := by
  let z := bussBorrowConfig idle (bs ++ b :: tail) bs.length false borrow
  let seen (i : Fin 4) := z.cells i (z.head i)
  have hb : seen 0 = some (.inl b) := by
    change (bs ++ b :: tail)[bs.length]?.map (Sum.inl : Bool → Bool ⊕ Fin 1) = _
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hm : decide (seen 3 = some (.inr 0)) = decide (bs.length = 0) := by
    change decide (bussRulerMirrorTape bs.length = some (.inr 0)) = _
    by_cases h : bs.length = 0 <;> simp [bussRulerMirrorTape, h]
  unfold bussStep holzerLogtimeAction
  change (bussDecrement.next (borrowCode (false, borrow)) seen none).map _ = _
  rw [show bussDecrement.next (borrowCode (false, borrow)) seen none =
    some (borrowCode (decide (bs.length = 0), (bussBorrowDigit b borrow).2),
      borrowActions seen (bussBorrowDigit b borrow).1 (decide (bs.length = 0))) by
    simp only [bussDecrement, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, hb, hm]]
  apply congrArg some
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    fin_cases i <;> by_cases h : bs.length = 0 <;>
      simp [bussBorrowConfig, bussWrite, borrowActions, Move.apply, h]
  · funext i
    fin_cases i
    · exact bussBorrowBit_update bs tail b _
    · exact Function.update_eq_self _ _
    · exact Function.update_eq_self _ _
    · exact Function.update_eq_self _ _

private theorem bussBorrow_continue_succ (M : HolzerLogtimeMachine) (w : List Bool)
    (time steps : ℕ) (c : HolzerLogtimeConfig M) :
    bussContinue M w time (some c) (steps + 1) =
      bussContinue M w (time + 1) (bussStep M w time c) steps := by
  induction steps with
  | zero => simp [bussContinue]
  | succ n ih =>
      change (bussContinue M w time (some c) (n + 1)).bind (bussStep M w (time + (n + 1))) =
        (bussContinue M w (time + 1) (bussStep M w time c) n).bind
          (bussStep M w (time + 1 + n))
      rw [ih, show time + (n + 1) = time + 1 + n by omega]

/-- Starting at the last nonblank digit, the physical routine
finishes in one step per digit and puts both heads at the origin. -/
theorem bussDecrement_run (w : List Bool) (time : ℕ) (idle : HolzerLogtimeConfig bussDecrement)
    (bits tail : List Bool) (borrow : Bool) (hb : bits ≠ []) :
    let out := bussBorrow bits tail borrow
    bussContinue bussDecrement w time
      (some (bussBorrowConfig idle (bits ++ tail) (bits.length - 1) false borrow)) bits.length =
      some (bussBorrowConfig idle out.1 0 true out.2) := by
  induction bits using List.reverseRecOn generalizing tail borrow time with
  | nil => exact (hb rfl).elim
  | append_singleton bits b ih =>
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.append_assoc, List.singleton_append, bussBorrow_continue_succ,
        bussBorrow_step, bussBorrow_snoc]
      by_cases he : bits = []
      · subst bits
        rfl
      · have hlen : bits.length ≠ 0 := fun h => he (List.length_eq_zero_iff.mp h)
        rw [decide_eq_false hlen]
        exact ih (time + 1) ((bussBorrowDigit b borrow).1 :: tail)
          (bussBorrowDigit b borrow).2 he

/-- The final state is blocked, with the borrow encoded in its finite
control. Both facts refer to the ordinary machine evaluator. -/
theorem bussDecrement_exit (w : List Bool) (time : ℕ) (idle : HolzerLogtimeConfig bussDecrement)
    (bits : List Bool) (borrow : Bool) :
    let c := bussBorrowConfig idle bits 0 true borrow
    holzerLogtimeAction bussDecrement w time c = none ∧
      bussDecrement.accept c.state = !borrow := by
  simp [holzerLogtimeAction, bussBorrowConfig, bussDecrement]


end

end Agafonov.Closing.Holzer2
