import Agafonov.MultiheadLanguage.Theorem12Plan
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Ring.Int

/-!
# Marker-only signed counters and copying

Ďuriš, Královič and Pardubská, Tight hierarchy of data-independent
multi-head automata, JCSS 114 (2020), Theorem 12, Claims 13–14.
A finite high digit and a physical low digit encode a signed
integer in radix n+2. Carry and borrow are marker-terminated sweeps.
The copying routine uses precisely three heads and preserves the
first coordinate while copying it to the second.

All transitions below consult only the current finite control and
the scanned marker symbols. The length is a parameter of the
correctness proofs, not of a transition table.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-- Compile a finite routine with an optional single action at
each state and view to the existing two-way transition table. -/
def twelveRoutineMachine {S : Type} [Fintype S] {k : ℕ} (s : S)
    (accept : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) →
      Option (S × (Fin k → TwoWayDir))) :
    TwoWayMachine Unit k (Fintype.card S) := by
  classical
  exact {
    start := Fintype.equivFin S s
    final := fun i => accept ((Fintype.equivFin S).symm i)
    table := fun i v =>
      match tick ((Fintype.equivFin S).symm i) v.letters with
      | none => ∅
      | some (j, m) => {(Fintype.equivFin S j, m)} }

/-- Pack a finite control label and physical coordinates. -/
def twelveRoutineConfig {S : Type} [Fintype S] {k : ℕ}
    (s : S) (p : Fin k → ℕ) : Config k (Fintype.card S) :=
  ⟨Fintype.equivFin S s, p⟩

/-- The table has at most one legal action in every view. -/
theorem twelveRoutineMachine_det {S : Type} [Fintype S] {k : ℕ} (s : S)
    (accept : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) →
      Option (S × (Fin k → TwoWayDir))) :
    TwoWayDeterministic (twelveRoutineMachine s accept tick) := by
  classical
  intro i v a b ha hb
  have ha' := ((twoWay_mem_legalActions (twelveRoutineMachine s accept tick) i v a).1 ha).1
  have hb' := ((twoWay_mem_legalActions (twelveRoutineMachine s accept tick) i v b).1 hb).1
  change a ∈ (match tick ((Fintype.equivFin S).symm i) v.letters with
    | none => (∅ : Finset (TwoWayAction (Fintype.card S) k))
    | some (j, m) => {(Fintype.equivFin S j, m)}) at ha'
  change b ∈ (match tick ((Fintype.equivFin S).symm i) v.letters with
    | none => (∅ : Finset (TwoWayAction (Fintype.card S) k))
    | some (j, m) => {(Fintype.equivFin S j, m)}) at hb'
  cases he : tick ((Fintype.equivFin S).symm i) v.letters with
  | none => rw [he] at ha'; simp at ha'
  | some z =>
      rcases z with ⟨j,m⟩
      rw [he] at ha' hb'
      exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm

/-- Realize a prescribed transition, checking each source and
destination bound and every exact movement equation. -/
theorem twelveRoutineMachine_step {S : Type} [Fintype S] {k : ℕ}
    (s : S) (accept : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) →
      Option (S × (Fin k → TwoWayDir)))
    (n : ℕ) (u v : S) (p r : Fin k → ℕ) (m : Fin k → TwoWayDir)
    (hp : ∀ i, p i ≤ n + 1) (hr : ∀ i, r i ≤ n + 1)
    (ht : tick u (fun i => twoWayLetter (List.replicate n ()) (p i)) = some (v,m))
    (hm : ∀ i, TwoWayMoveAt (m i) (p i) (r i)) :
    TwoWayStep false (twelveRoutineMachine s accept tick) (List.replicate n ())
      (twelveRoutineConfig u p) (twelveRoutineConfig v r) := by
  classical
  refine ⟨?_, (Fintype.equivFin S v,m), ?_, rfl, hm, ?_⟩
  · intro i
    change p i ≤ (List.replicate n ()).length + 1
    rw [List.length_replicate]
    exact hp i
  · change (Fintype.equivFin S v,m) ∈
      (match tick ((Fintype.equivFin S).symm (Fintype.equivFin S u))
          (fun i => twoWayLetter (List.replicate n ()) (p i)) with
        | none => (∅ : Finset (TwoWayAction (Fintype.card S) k))
        | some (j, d) => {(Fintype.equivFin S j,d)})
    rw [Equiv.symm_apply_apply, ht]
    exact Finset.mem_singleton_self _
  · intro i
    change r i ≤ (List.replicate n ()).length + 1
    rw [List.length_replicate]
    exact hr i

/-- A routine with an absent action is terminal, even without a
separate halting transition. -/
theorem twelveRoutineMachine_terminal {S : Type} [Fintype S] {k : ℕ}
    (s : S) (accept : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) →
      Option (S × (Fin k → TwoWayDir)))
    (n : ℕ) (u : S) (p : Fin k → ℕ)
    (ht : ∀ v, tick u v = none) :
    TwoWayTerminal false (twelveRoutineMachine s accept tick) (List.replicate n ())
      (twelveRoutineConfig u p) := by
  classical
  intro d hs
  obtain ⟨_, a, ha, _, _, _⟩ := hs
  change a ∈ (match tick ((Fintype.equivFin S).symm (Fintype.equivFin S u))
      (fun i => twoWayLetter (List.replicate n ()) (p i)) with
      | none => (∅ : Finset (TwoWayAction (Fintype.card S) k))
      | some (j,m) => {(Fintype.equivFin S j,m)}) at ha
  rw [Equiv.symm_apply_apply, ht] at ha
  simp at ha

private theorem routine_accept {S : Type} [Fintype S] {k : ℕ} (s : S)
    (accept : S → Bool)
    (tick : S → (Fin k → TwoWaySymbol Unit) → Option (S × (Fin k → TwoWayDir)))
    (u : S) (p : Fin k → ℕ) :
    (twelveRoutineMachine s accept tick).final (twelveRoutineConfig u p).state =
      accept u := by
  change accept ((Fintype.equivFin S).symm (Fintype.equivFin S u)) = accept u
  rw [Equiv.symm_apply_apply]

/-- Marker observations on legal unary coordinates. -/
theorem twelveUnaryLetter_left_iff (n p : ℕ) :
    twoWayLetter (List.replicate n ()) p = .left ↔ p = 0 := by
  cases p with
  | zero => simp [twoWayLetter]
  | succ p =>
      cases he : (List.replicate n ())[p]? <;> simp [twoWayLetter, he]

theorem twelveUnaryLetter_right_iff (n p : ℕ) (hp : p ≤ n + 1) :
    twoWayLetter (List.replicate n ()) p = .right ↔ p = n + 1 := by
  constructor
  · intro he
    cases p with
    | zero => cases he
    | succ p =>
        cases hget : (List.replicate n ())[p]? with
        | none =>
            have hlo := List.getElem?_eq_none_iff.mp hget
            rw [List.length_replicate] at hlo
            omega
        | some a =>
            simp [twoWayLetter, hget] at he
  · intro he
    subst p
    simpa only [List.length_replicate] using
      (twoWayLetter_right (List.replicate n ()))

/-- Signed digit control: choose the magnitude operation, perform
one unit update with a possible sweep, then test zero and stop. -/
inductive TwelveDigitMode
  | entry (plus : Bool)
  | grow
  | shrink
  | carry
  | borrow
  | inspect
  | done (zero : Bool)
  deriving DecidableEq, Fintype

abbrev TwelveDigitState (B : ℕ) := Fin (B + 1) × Bool × TwelveDigitMode

private def digitChoice (zero neg plus : Bool) : Bool × Bool :=
  if zero then (!plus, true) else (neg, plus != neg)

private def digitMagnitude {B : ℕ} (n : ℕ) (high : Fin (B + 1)) (p : ℕ) : ℕ :=
  high.val * (n + 2) + p

private def digitSigned (m : ℕ) (neg : Bool) : ℤ :=
  if neg then -(m : ℤ) else (m : ℤ)

private theorem digit_signed_abs (m : ℕ) (neg : Bool) :
    (digitSigned m neg).natAbs = m := by
  cases neg <;> simp [digitSigned]

private theorem digit_signed_zero_iff (m : ℕ) (neg : Bool) :
    m = 0 ↔ digitSigned m neg = 0 := by
  constructor
  · intro hm
    subst m
    cases neg <;> rfl
  · intro hz
    have h := congrArg Int.natAbs hz
    rw [digit_signed_abs] at h
    exact h

private theorem digit_zero {B : ℕ} (n : ℕ) (high : Fin (B + 1)) (p : ℕ) :
    (high.val = 0 ∧ p = 0) ↔ digitMagnitude n high p = 0 := by
  unfold digitMagnitude
  rw [Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  constructor
  · rintro ⟨hh, hp⟩
    exact ⟨Or.inl hh, hp⟩
  · rintro ⟨hh | hh, hp⟩
    · exact ⟨hh, hp⟩
    · omega

private theorem digit_choice_arithmetic (m : ℕ) (neg plus : Bool) :
    let c := digitChoice (decide (m = 0)) neg plus
    (if plus then digitSigned m neg + 1 else digitSigned m neg - 1) =
      digitSigned (if c.2 then m + 1 else m - 1) c.1 ∧
      (c.2 = false → 0 < m) := by
  cases m <;> cases neg <;> cases plus <;> simp [digitChoice, digitSigned]
  all_goals omega

/-- The literal marker-only transition on one high digit, one sign,
one finite mode and the letter under the counter head. -/
def twelveDigitTick {B : ℕ} (s : TwelveDigitState B) (v : TwoWaySymbol Unit) :
    Option (TwelveDigitState B × TwoWayDir) :=
  match s.2.2 with
  | .entry plus =>
      let c := digitChoice (decide (s.1.val = 0 ∧ v = .left)) s.2.1 plus
      some ((s.1, c.1, if c.2 then .grow else .shrink), .stay)
  | .grow =>
      if v = .right then
        if hb : s.1.val < B then
          some ((⟨s.1.val + 1, by omega⟩, s.2.1, .carry), .stay)
        else none
      else some ((s.1, s.2.1, .inspect), .right)
  | .shrink =>
      if v = .left then
        if hb : 0 < s.1.val then
          some ((⟨s.1.val - 1, by have hh := s.1.isLt; omega⟩, s.2.1, .borrow), .stay)
        else none
      else some ((s.1, s.2.1, .inspect), .left)
  | .carry =>
      if v = .left then some ((s.1,s.2.1,.inspect),.stay)
      else some (s,.left)
  | .borrow =>
      if v = .right then some ((s.1,s.2.1,.inspect),.stay)
      else some (s,.right)
  | .inspect =>
      some ((s.1,s.2.1,.done (decide (s.1.val = 0 ∧ v = .left))),.stay)
  | .done _ => none

private def digitStart (B : ℕ) : TwelveDigitState B := (0,false,.entry true)

private def digitAccept {B : ℕ} (s : TwelveDigitState B) : Bool :=
  match s.2.2 with
  | .done _ => true
  | _ => false

private def digitZeroTest {B : ℕ} (s : TwelveDigitState B) : Bool :=
  match s.2.2 with
  | .done z => z
  | _ => false

private def digitVectorTick {B : ℕ} (s : TwelveDigitState B)
    (v : Fin 1 → TwoWaySymbol Unit) :
    Option (TwelveDigitState B × (Fin 1 → TwoWayDir)) :=
  (twelveDigitTick s (v 0)).map (fun z => (z.1, fun _ => z.2))

private def digitMachine (B : ℕ) : TwoWayMachine Unit 1 (Fintype.card (TwelveDigitState B)) :=
  twelveRoutineMachine (k := 1) (digitStart B) digitAccept (@digitVectorTick B)

/-- The finite program interface exposes the sign, bounded high digit,
and the zero flag only at completion. -/
def twelveUnitCounter (B : ℕ) : TwelveCounterProgram B 0 where
  size := Fintype.card (TwelveDigitState B)
  machine := digitMachine B
  entry := fun plus high neg => Fintype.equivFin (TwelveDigitState B) (high,neg,.entry plus)
  high := fun s => ((Fintype.equivFin (TwelveDigitState B)).symm s).1
  negative := fun s => ((Fintype.equivFin (TwelveDigitState B)).symm s).2.1
  zeroTest := fun s => digitZeroTest ((Fintype.equivFin (TwelveDigitState B)).symm s)

private def digitConfig {B : ℕ} (s : TwelveDigitState B) (p : ℕ) :
    Config 1 (Fintype.card (TwelveDigitState B)) :=
  twelveRoutineConfig s (fun _ => p)

private abbrev DigitReach {B : ℕ} (n : ℕ) (s : TwelveDigitState B) (p : ℕ)
    (t : TwelveDigitState B) (r : ℕ) : Prop :=
  Relation.ReflTransGen (TwoWayStep false (digitMachine B) (List.replicate n ()))
    (digitConfig s p) (digitConfig t r)

private theorem digit_step {B : ℕ} (n : ℕ) (s t : TwelveDigitState B)
    (p r : ℕ) (m : TwoWayDir) (hp : p ≤ n + 1) (hr : r ≤ n + 1)
    (ht : twelveDigitTick s (twoWayLetter (List.replicate n ()) p) = some (t,m))
    (hm : TwoWayMoveAt m p r) :
    TwoWayStep false (digitMachine B) (List.replicate n ()) (digitConfig s p) (digitConfig t r) :=
  twelveRoutineMachine_step (k := 1) (digitStart B) digitAccept (@digitVectorTick B)
    n s t (fun _ => p) (fun _ => r) (fun _ => m)
    (fun _ => hp) (fun _ => hr)
    (congrArg (Option.map (fun z : TwelveDigitState B × TwoWayDir =>
      (z.1, fun _ : Fin 1 => z.2))) ht) (fun _ => hm)

/-- Carry sweep: the high digit has already been incremented;
the physical head returns to zero before inspection. -/
private theorem digit_carry {B : ℕ} (n : ℕ) (high : Fin (B + 1)) (neg : Bool)
    (p : ℕ) (hp : p ≤ n + 1) :
    DigitReach n (high,neg,.carry) p (high,neg,.inspect) 0 := by
  induction p with
  | zero =>
      apply Relation.ReflTransGen.single
      exact digit_step n _ _ 0 0 .stay hp hp (by
        simp [twelveDigitTick, twoWayLetter]) rfl
  | succ p ih =>
      have hb : p ≤ n + 1 := by omega
      have hn : twoWayLetter (List.replicate n ()) (p + 1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (p + 1)).1 he
        omega
      have hs := digit_step n (high,neg,.carry) (high,neg,.carry)
        (p+1) p .left hp hb (by simp [twelveDigitTick, hn]) (by rfl)
      exact Relation.ReflTransGen.head hs (ih hb)

/-- Borrow sweep: after decreasing the high digit, move to the
right marker to realize the radix-minus-one low digit. -/
private theorem digit_borrow {B : ℕ} (n : ℕ) (high : Fin (B + 1)) (neg : Bool) :
    ∀ r p : ℕ, p + r = n + 1 →
      DigitReach n (high,neg,.borrow) p (high,neg,.inspect) (n+1) := by
  intro r
  induction r with
  | zero =>
      intro p hp
      have he : p = n+1 := by omega
      subst p
      apply Relation.ReflTransGen.single
      have hm := (twelveUnaryLetter_right_iff n (n+1) le_rfl).2 rfl
      exact digit_step n _ _ (n+1) (n+1) .stay le_rfl le_rfl
        (by simp [twelveDigitTick, hm]) rfl
  | succ r ih =>
      intro p hp
      have hb : p ≤ n+1 := by omega
      have hb' : p+1 ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) p ≠ .right := by
        intro he
        have H := (twelveUnaryLetter_right_iff n p hb).1 he
        omega
      have hs := digit_step n (high,neg,.borrow) (high,neg,.borrow)
        p (p+1) .right hb hb' (by simp [twelveDigitTick, hn]) (by rfl)
      exact Relation.ReflTransGen.head hs (ih (p+1) (by omega))

/-- Increase the magnitude, provided the new magnitude is in range. -/
private theorem digit_grow {B : ℕ} (n : ℕ) (high : Fin (B+1)) (neg : Bool)
    (p : ℕ) (hp : p ≤ n+1)
    (hcap : digitMagnitude n high p + 1 ≤ B * (n+2) + n+1) :
    ∃ (g : Fin (B+1)) (r : ℕ), r ≤ n+1 ∧
      digitMagnitude n g r = digitMagnitude n high p + 1 ∧
      DigitReach n (high,neg,.grow) p (g,neg,.inspect) r := by
  by_cases hright : p = n+1
  · subst p
    have hlt : high.val < B := by
      have hle : high.val ≤ B := Nat.le_of_lt_succ high.isLt
      by_contra hn
      have he : high.val = B := by omega
      change high.val * (n+2) + (n+1) + 1 ≤ B * (n+2) + n+1 at hcap
      rw [he] at hcap
      omega
    let g : Fin (B+1) := ⟨high.val+1, by omega⟩
    have hl := (twelveUnaryLetter_right_iff n (n+1) le_rfl).2 rfl
    have hs := digit_step n (high,neg,.grow) (g,neg,.carry) (n+1) (n+1)
      .stay le_rfl le_rfl (by simp [twelveDigitTick, hl, hlt, g]) rfl
    refine ⟨g, 0, Nat.zero_le _, ?_,
      Relation.ReflTransGen.head hs (digit_carry n g neg (n+1) le_rfl)⟩
    change (high.val+1)*(n+2)+0 = high.val*(n+2)+(n+1)+1
    rw [Nat.succ_mul]
    omega
  · have hr : p+1 ≤ n+1 := by omega
    have hl : twoWayLetter (List.replicate n ()) p ≠ .right :=
      fun he => hright ((twelveUnaryLetter_right_iff n p hp).1 he)
    refine ⟨high,p+1,hr,?_,Relation.ReflTransGen.single
      (digit_step n _ _ p (p+1) .right hp hr (by simp [twelveDigitTick, hl]) rfl)⟩
    unfold digitMagnitude
    omega

/-- Decrease a positive magnitude. At low digit zero, a borrow
sweep realizes the correct next magnitude. -/
private theorem digit_shrink {B : ℕ} (n : ℕ) (high : Fin (B+1)) (neg : Bool)
    (p : ℕ) (hp : p ≤ n+1) (hpos : 0 < digitMagnitude n high p) :
    ∃ (g : Fin (B+1)) (r : ℕ), r ≤ n+1 ∧
      digitMagnitude n g r + 1 = digitMagnitude n high p ∧
      DigitReach n (high,neg,.shrink) p (g,neg,.inspect) r := by
  by_cases hz : p = 0
  · subst p
    have hlt : 0 < high.val := by
      by_contra hn
      have he : high.val = 0 := by omega
      change 0 < high.val * (n+2) + 0 at hpos
      simp [he] at hpos
    let g : Fin (B+1) := ⟨high.val-1, by have hh := high.isLt; omega⟩
    have hs := digit_step n (high,neg,.shrink) (g,neg,.borrow) 0 0
      .stay hp hp (by simp [twelveDigitTick, twoWayLetter, hlt, g]) rfl
    refine ⟨g,n+1,le_rfl,?_,
      Relation.ReflTransGen.head hs (digit_borrow n g neg (n+1) 0 (by simp))⟩
    change (high.val-1)*(n+2)+(n+1)+1 = high.val*(n+2)+0
    have he : high.val-1+1 = high.val := by omega
    have hm := Nat.succ_mul (high.val-1) (n+2)
    change (high.val-1+1)*(n+2) = (high.val-1)*(n+2)+(n+2) at hm
    rw [he] at hm
    omega
  · have hr : p-1 ≤ n+1 := by omega
    have hl : twoWayLetter (List.replicate n ()) p ≠ .left :=
      fun he => hz ((twelveUnaryLetter_left_iff n p).1 he)
    refine ⟨high,p-1,hr,?_,Relation.ReflTransGen.single
      (digit_step n _ _ p (p-1) .left hp hr (by simp [twelveDigitTick, hl])
        (by change p = p-1+1; omega))⟩
    unfold digitMagnitude
    omega

private theorem digit_decide_marker {B : ℕ} (n : ℕ) (high : Fin (B+1)) (p : ℕ) :
    decide (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left) =
      decide (digitMagnitude n high p = 0) := by
  have he : (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left) =
      (digitMagnitude n high p = 0) := propext
    ((and_congr Iff.rfl (twelveUnaryLetter_left_iff n p)).trans (digit_zero n high p))
  simp only [he]

private theorem digit_entry {B : ℕ} (n : ℕ) (high : Fin (B+1)) (neg plus : Bool)
    (p : ℕ) (hp : p ≤ n+1) :
    let c := digitChoice (decide (digitMagnitude n high p = 0)) neg plus
    DigitReach n (high,neg,.entry plus) p
      (high,c.1,if c.2 then .grow else .shrink) p := by
  dsimp only
  apply Relation.ReflTransGen.single
  apply digit_step n _ _ p p .stay hp hp _ rfl
  change some ((high,
    (digitChoice (decide (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left)) neg plus).1,
    if (digitChoice (decide (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left)) neg plus).2
      then TwelveDigitMode.grow else TwelveDigitMode.shrink), TwoWayDir.stay) = _
  rw [digit_decide_marker]

private theorem digit_inspect {B : ℕ} (n : ℕ) (high : Fin (B+1)) (neg : Bool)
    (p : ℕ) (hp : p ≤ n+1) :
    DigitReach n (high,neg,.inspect) p
      (high,neg,.done (decide (digitMagnitude n high p = 0))) p := by
  apply Relation.ReflTransGen.single
  apply digit_step n _ _ p p .stay hp hp _ rfl
  change some ((high,neg,TwelveDigitMode.done
    (decide (high.val = 0 ∧ twoWayLetter (List.replicate n ()) p = .left))),TwoWayDir.stay) = _
  rw [digit_decide_marker]

/-- Exact correctness of the single physical-head signed unit
counter, including both zero representations and all legal wraps. -/
theorem twelveUnitCounter_correct (B : ℕ) :
    TwelveCounterCorrect (twelveUnitCounter B) twelveUnitCommand := by
  constructor
  · exact twelveRoutineMachine_det _ _ _
  · intro n amount hamount high neg plus p hp
    have ham : amount = 1 := by
      change (1 : ℤ) * (amount : ℤ) = 0 * (n : ℤ) + 1 at hamount
      omega
    subst amount
    dsimp only
    intro hcap
    let m := digitMagnitude n high p
    let c := digitChoice (decide (m = 0)) neg plus
    let target : ℤ := if plus then digitSigned m neg + 1 else digitSigned m neg - 1
    have harith : target = digitSigned (if c.2 then m+1 else m-1) c.1 ∧
        (c.2 = false → 0 < m) := digit_choice_arithmetic m neg plus
    change target.natAbs ≤ B * (n+2) + n+1 at hcap
    have hent : DigitReach n (high,neg,.entry plus) p
        (high,c.1,if c.2 then .grow else .shrink) p :=
      digit_entry n high neg plus p hp
    have hex : ∃ (g : Fin (B+1)) (r : ℕ),
        r ≤ n+1 ∧ digitSigned (digitMagnitude n g r) c.1 = target ∧
          DigitReach n (high,neg,.entry plus) p (g,c.1,.inspect) r := by
      cases hb : c.2 with
      | false =>
          have hpos : 0 < m := harith.2 hb
          obtain ⟨g,r,hr,hm,hreach⟩ := digit_shrink n high c.1 p hp hpos
          have hmag : digitMagnitude n g r = m-1 := by
            change digitMagnitude n g r + 1 = m at hm
            omega
          rw [hb] at hent
          refine ⟨g,r,hr,?_,hent.trans hreach⟩
          rw [hmag]
          have he := harith.1
          rw [hb] at he
          change target = digitSigned (m-1) c.1 at he
          exact he.symm
      | true =>
          have he := harith.1
          rw [hb] at he
          change target = digitSigned (m+1) c.1 at he
          rw [he, digit_signed_abs] at hcap
          obtain ⟨g,r,hr,hm,hreach⟩ := digit_grow n high c.1 p hp hcap
          rw [hb] at hent
          refine ⟨g,r,hr,?_,hent.trans hreach⟩
          rw [hm]
          exact he.symm
    obtain ⟨g,r,hr,hvalue,hreach⟩ := hex
    let z : Bool := decide (digitMagnitude n g r = 0)
    let d := digitConfig (g,c.1,.done z) r
    have hentrypos : (fun i : Fin 1 => if i = 0 then p else 0) = fun _ => p := by
      funext i
      exact if_pos (Subsingleton.elim i (0 : Fin 1))
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_,?_,?_⟩
      · change Relation.ReflTransGen
          (TwoWayStep false (digitMachine B) (List.replicate n ()))
          ⟨Fintype.equivFin (TwelveDigitState B) (high,neg,.entry plus),
            fun i => if i = 0 then p else 0⟩ d
        rw [hentrypos]
        exact hreach.trans (digit_inspect n g c.1 r hr)
      · exact twelveRoutineMachine_terminal (k := 1) (digitStart B) digitAccept
          (@digitVectorTick B)
          n (g,c.1,.done z) (fun _ => r) (fun _ => rfl)
      · exact (routine_accept (k := 1) (digitStart B) digitAccept
          (@digitVectorTick B)
          (g,c.1,.done z) (fun _ => r)).trans rfl
    · change twelveCounterValue n
        (((Fintype.equivFin (TwelveDigitState B)).symm
          (Fintype.equivFin (TwelveDigitState B) (g,c.1,.done z))).1.val) r
        (((Fintype.equivFin (TwelveDigitState B)).symm
          (Fintype.equivFin (TwelveDigitState B) (g,c.1,.done z))).2.1) = target
      rw [Equiv.symm_apply_apply]
      exact hvalue
    · change digitZeroTest ((Fintype.equivFin (TwelveDigitState B)).symm
        (Fintype.equivFin (TwelveDigitState B) (g,c.1,.done z))) = true ↔ target = 0
      rw [Equiv.symm_apply_apply]
      change decide (digitMagnitude n g r = 0) = true ↔ target = 0
      rw [decide_eq_true_eq, ← hvalue]
      exact digit_signed_zero_iff (digitMagnitude n g r) c.1
    · intro i hi
      exact (hi (Fin.ext (by omega))).elim

/-! ### Three-head copying -/

/-- Finite program phases for resetting the two auxiliary heads,
copying time into both, and restoring time from the probe. -/
inductive TwelveCopyMode
  | resetAuxiliary
  | resetProbe
  | distribute
  | restore
  | done
  deriving DecidableEq, Fintype

private def copyAccept : TwelveCopyMode → Bool
  | .done => true
  | _ => false

private def copyPos (x y z : ℕ) : Fin 3 → ℕ := ![x,y,z]
private def copyMoves (x y z : TwoWayDir) : Fin 3 → TwoWayDir := ![x,y,z]

private def copyTick (s : TwelveCopyMode) (v : Fin 3 → TwoWaySymbol Unit) :
    Option (TwelveCopyMode × (Fin 3 → TwoWayDir)) :=
  match s with
  | .resetAuxiliary =>
      if v 1 = .left then some (.resetProbe, copyMoves .stay .stay .stay)
      else some (.resetAuxiliary, copyMoves .stay .left .stay)
  | .resetProbe =>
      if v 2 = .left then some (.distribute, copyMoves .stay .stay .stay)
      else some (.resetProbe, copyMoves .stay .stay .left)
  | .distribute =>
      if v 0 = .left then some (.restore, copyMoves .stay .stay .stay)
      else some (.distribute, copyMoves .left .right .right)
  | .restore =>
      if v 2 = .left then some (.done, copyMoves .stay .stay .stay)
      else some (.restore, copyMoves .right .stay .left)
  | .done => none

/-- The marker-only copy routine uses exactly three physical heads. -/
def twelveCopyMachine : TwoWayMachine Unit 3 (Fintype.card TwelveCopyMode) :=
  twelveRoutineMachine TwelveCopyMode.resetAuxiliary copyAccept copyTick

private def copyCfg (s : TwelveCopyMode) (x y z : ℕ) :
    Config 3 (Fintype.card TwelveCopyMode) :=
  twelveRoutineConfig s (copyPos x y z)

private abbrev CopyReach (n : ℕ) (s : TwelveCopyMode) (x y z : ℕ)
    (t : TwelveCopyMode) (u v w : ℕ) : Prop :=
  Relation.ReflTransGen (TwoWayStep false twelveCopyMachine (List.replicate n ()))
    (copyCfg s x y z) (copyCfg t u v w)

private theorem copy_step (n : ℕ) (s t : TwelveCopyMode) (x y z u v w : ℕ)
    (a b c : TwoWayDir)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1)
    (hu : u ≤ n+1) (hv : v ≤ n+1) (hw : w ≤ n+1)
    (ht : copyTick s (fun i => twoWayLetter (List.replicate n ()) (copyPos x y z i)) =
      some (t, copyMoves a b c))
    (ha : TwoWayMoveAt a x u) (hb : TwoWayMoveAt b y v) (hc : TwoWayMoveAt c z w) :
    TwoWayStep false twelveCopyMachine (List.replicate n ()) (copyCfg s x y z) (copyCfg t u v w) := by
  apply twelveRoutineMachine_step TwelveCopyMode.resetAuxiliary copyAccept copyTick n s t
    (copyPos x y z) (copyPos u v w) (copyMoves a b c)
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · exact ht
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

private theorem copy_resetAuxiliary (n x y z : ℕ)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1) :
    CopyReach n .resetAuxiliary x y z .resetProbe x 0 z := by
  induction y with
  | zero =>
      apply Relation.ReflTransGen.single
      exact copy_step n _ _ x 0 z x 0 z .stay .stay .stay
        hx hy hz hx hy hz (by rfl) rfl rfl rfl
  | succ y ih =>
      have hy' : y ≤ n+1 := by omega
      have hne : twoWayLetter (List.replicate n ()) (y+1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (y+1)).1 he
        omega
      have hs := copy_step n .resetAuxiliary .resetAuxiliary x (y+1) z x y z
        .stay .left .stay hx hy hz hx hy' hz (by
          change (if twoWayLetter (List.replicate n ()) (y+1) = .left then
            some (TwelveCopyMode.resetProbe, copyMoves .stay .stay .stay)
            else some (TwelveCopyMode.resetAuxiliary,copyMoves .stay .left .stay)) = _
          rw [if_neg hne]) rfl rfl rfl
      exact Relation.ReflTransGen.head hs (ih hy')

private theorem copy_resetProbe (n x z : ℕ) (hx : x ≤ n+1) (hz : z ≤ n+1) :
    CopyReach n .resetProbe x 0 z .distribute x 0 0 := by
  induction z with
  | zero =>
      apply Relation.ReflTransGen.single
      exact copy_step n _ _ x 0 0 x 0 0 .stay .stay .stay
        hx (Nat.zero_le _) hz hx (Nat.zero_le _) hz (by rfl) rfl rfl rfl
  | succ z ih =>
      have hz' : z ≤ n+1 := by omega
      have hne : twoWayLetter (List.replicate n ()) (z+1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (z+1)).1 he
        omega
      have hs := copy_step n .resetProbe .resetProbe x 0 (z+1) x 0 z
        .stay .stay .left hx (Nat.zero_le _) hz hx (Nat.zero_le _) hz' (by
          change (if twoWayLetter (List.replicate n ()) (z+1) = .left then
            some (TwelveCopyMode.distribute,copyMoves .stay .stay .stay)
            else some (TwelveCopyMode.resetProbe,copyMoves .stay .stay .left)) = _
          rw [if_neg hne]) rfl rfl rfl
      exact Relation.ReflTransGen.head hs (ih hz')

/-- Move the first head left while duplicating the displacement into
both auxiliary heads. The sum of source and copy positions is
preserved at each movement. -/
private theorem copy_distribute (n : ℕ) :
    ∀ x y : ℕ, x+y ≤ n+1 →
      CopyReach n .distribute x y y .restore 0 (x+y) (x+y) := by
  intro x
  induction x with
  | zero =>
      intro y hb
      have hy : y ≤ n+1 := by omega
      have hs := copy_step n .distribute .restore 0 y y 0 y y
        .stay .stay .stay (Nat.zero_le _) hy hy (Nat.zero_le _) hy hy
        (by rfl) rfl rfl rfl
      simpa only [Nat.zero_add] using Relation.ReflTransGen.single hs
  | succ x ih =>
      intro y hb
      have hx : x+1 ≤ n+1 := by omega
      have hy : y ≤ n+1 := by omega
      have hx' : x ≤ n+1 := by omega
      have hy' : y+1 ≤ n+1 := by omega
      have hne : twoWayLetter (List.replicate n ()) (x+1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (x+1)).1 he
        omega
      have hs := copy_step n .distribute .distribute (x+1) y y x (y+1) (y+1)
        .left .right .right hx hy hy hx' hy' hy' (by
          change (if twoWayLetter (List.replicate n ()) (x+1) = .left then
            some (TwelveCopyMode.restore,copyMoves .stay .stay .stay)
            else some (TwelveCopyMode.distribute,copyMoves .left .right .right)) = _
          rw [if_neg hne]) rfl rfl rfl
      have hr := Relation.ReflTransGen.head hs (ih (y+1) (by omega))
      have he : x+(y+1) = (x+1)+y := by omega
      rw [he] at hr
      exact hr

/-- Restore the first head from the third, leaving the copied
second head untouched. -/
private theorem copy_restore (n : ℕ) :
    ∀ z x y : ℕ, x+z ≤ n+1 → y ≤ n+1 →
      CopyReach n .restore x y z .done (x+z) y 0 := by
  intro z
  induction z with
  | zero =>
      intro x y hb hy
      have hx : x ≤ n+1 := by omega
      have hs := copy_step n .restore .done x y 0 x y 0 .stay .stay .stay
        hx hy (Nat.zero_le _) hx hy (Nat.zero_le _) (by rfl) rfl rfl rfl
      exact Relation.ReflTransGen.single hs
  | succ z ih =>
      intro x y hb hy
      have hx : x ≤ n+1 := by omega
      have hz : z+1 ≤ n+1 := by omega
      have hx' : x+1 ≤ n+1 := by omega
      have hz' : z ≤ n+1 := by omega
      have hne : twoWayLetter (List.replicate n ()) (z+1) ≠ .left := by
        intro he
        have H := (twelveUnaryLetter_left_iff n (z+1)).1 he
        omega
      have hs := copy_step n .restore .restore x y (z+1) (x+1) y z
        .right .stay .left hx hy hz hx' hy hz' (by
          change (if twoWayLetter (List.replicate n ()) (z+1) = .left then
            some (TwelveCopyMode.done,copyMoves .stay .stay .stay)
            else some (TwelveCopyMode.restore,copyMoves .right .stay .left)) = _
          rw [if_neg hne]) rfl rfl rfl
      have hr := Relation.ReflTransGen.head hs (ih (x+1) y (by omega) hy)
      have he : (x+1)+z = x+(z+1) := by omega
      rw [he] at hr
      exact hr

/-- Claim 14: reset scratch and probe, distribute the time coordinate,
and restore time. The resulting configuration is terminal. -/
theorem twelveCopyMachine_correct : TwelveCopyCorrect twelveCopyMachine := by
  refine ⟨twelveRoutineMachine_det _ _ _, ?_⟩
  intro n p hp
  let x := p 0
  let y := p 1
  let z := p 2
  have hx : x ≤ n+1 := hp 0
  have hy : y ≤ n+1 := hp 1
  have hz : z ≤ n+1 := hp 2
  have hpos : p = copyPos x y z := by
    funext i
    fin_cases i <;> rfl
  have ha := copy_resetAuxiliary n x y z hx hy hz
  have hb := copy_resetProbe n x z hx hz
  have hc : CopyReach n .distribute x 0 0 .restore 0 x x :=
    copy_distribute n x 0 (by omega)
  have hd : CopyReach n .restore 0 x x .done x x 0 := by
    simpa only [Nat.zero_add] using (copy_restore n x 0 x (by omega) hx)
  have hreach : CopyReach n .resetAuxiliary x y z .done x x 0 := by
    exact ha.trans (hb.trans (hc.trans hd))
  refine ⟨copyCfg .done x x 0, ⟨?_,?_,?_⟩, rfl, rfl, rfl⟩
  · rw [hpos]
    exact hreach
  · exact twelveRoutineMachine_terminal TwelveCopyMode.resetAuxiliary copyAccept copyTick n
      .done (copyPos x x 0) (fun _ => rfl)
  · exact (routine_accept TwelveCopyMode.resetAuxiliary copyAccept copyTick .done
      (copyPos x x 0)).trans rfl

/-- The exact frozen conjunction of the single-head signed counter
and three-head marker-copy constructions. -/
theorem twelveCounterCopyStatement_holds : twelveCounterCopyStatement :=
  ⟨fun B => ⟨twelveUnitCounter B, twelveUnitCounter_correct B⟩,
    ⟨Fintype.card TwelveCopyMode, twelveCopyMachine, twelveCopyMachine_correct⟩⟩

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveRoutineMachine_det
#print axioms Agafonov.MultiheadLanguage.twelveRoutineMachine_step
#print axioms Agafonov.MultiheadLanguage.twelveRoutineMachine_terminal
#print axioms Agafonov.MultiheadLanguage.twelveUnaryLetter_left_iff
#print axioms Agafonov.MultiheadLanguage.twelveUnaryLetter_right_iff
#print axioms Agafonov.MultiheadLanguage.twelveUnitCounter_correct
#print axioms Agafonov.MultiheadLanguage.twelveCopyMachine_correct
#print axioms Agafonov.MultiheadLanguage.twelveCounterCopyStatement_holds
