import Agafonov.MultiheadLanguage.Theorem12Simulator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Physical countdown and orbit replay

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
Claims 13–14. The first head is the preserved time coordinate.
The second head carries a copy of the time, with a bounded high
digit in the finite state. Each decrement executes exactly one
frozen source action and advances the third head when the selected
source head moves. Borrow sweeps do not execute source actions.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

inductive TwelveCountdownMode
  | consume
  | borrow
  | done
  deriving DecidableEq, Fintype

abbrev TwelveCountdownState (B q : ℕ) :=
  Fin (B + 1) × Fin q × TwelveCountdownMode

/-- Physical coordinates in time, countdown, probe order. -/
def twelveMotionCoordinates (x y z : ℕ) : Fin 3 → ℕ := ![x,y,z]

private def countdownMoves (a b c : TwoWayDir) : Fin 3 → TwoWayDir := ![a,b,c]

private def countdownDirection (b : Bool) : TwoWayDir :=
  if b then .right else .stay

private theorem countdownDirection_move (b : Bool) (p : ℕ) :
    TwoWayMoveAt (countdownDirection b) p (p + b.toNat) := by
  cases b <;> rfl

/-- The frozen table is replayed only in the consume mode. At a
borrow, the high digit decreases and the low digit is swept to
the right marker before another source action may be executed. -/
def twelveCountdownTick {B h q : ℕ} (F : Fin q → Action q h) (i : Fin h)
    (a : TwelveCountdownState B q) (v : Fin 3 → TwoWaySymbol Unit) :
    Option (TwelveCountdownState B q × (Fin 3 → TwoWayDir)) :=
  match a.2.2 with
  | .consume =>
      if v 1 = .left then
        if 0 < a.1.val then
          some ((⟨a.1.val - 1, by have hh := a.1.isLt; omega⟩,
            (F a.2.1).1,.borrow),
            countdownMoves .stay .stay (countdownDirection ((F a.2.1).2 i)))
        else some ((0,a.2.1,.done),countdownMoves .stay .stay .stay)
      else some ((a.1,(F a.2.1).1,.consume),
        countdownMoves .stay .left (countdownDirection ((F a.2.1).2 i)))
  | .borrow =>
      if v 1 = .right then
        some ((a.1,a.2.1,.consume),countdownMoves .stay .stay .stay)
      else some (a,countdownMoves .stay .right .stay)
  | .done => none

private def countdownAccept {B q : ℕ} (a : TwelveCountdownState B q) : Bool :=
  match a.2.2 with
  | .done => true
  | _ => false

/-- A single finite nonsensing machine implements all values of
the bounded high digit and all frozen orbit states. -/
def twelveCountdownMachine {h q : ℕ} (B : ℕ)
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h) :
    TwoWayMachine Unit 3 (Fintype.card (TwelveCountdownState B q)) :=
  twelveRoutineMachine ((0,s,.consume) : TwelveCountdownState B q)
    countdownAccept (twelveCountdownTick F i)

/-- Encode a countdown control label and its three physical positions. -/
def twelveCountdownConfig {B q : ℕ} (a : TwelveCountdownState B q)
    (x y z : ℕ) : Config 3 (Fintype.card (TwelveCountdownState B q)) :=
  twelveRoutineConfig a (twelveMotionCoordinates x y z)

/-- The finite countdown instruction table is deterministic at every view. -/
theorem twelveCountdownMachine_det {h q : ℕ} (B : ℕ)
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h) :
    TwoWayDeterministic (twelveCountdownMachine B F s i) :=
  twelveRoutineMachine_det _ _ _

private abbrev CountdownReach {B h q : ℕ}
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h) (n : ℕ)
    (a : TwelveCountdownState B q) (x y z : ℕ)
    (b : TwelveCountdownState B q) (u v w : ℕ) : Prop :=
  Relation.ReflTransGen (TwoWayStep false (twelveCountdownMachine B F s i)
    (List.replicate n ())) (twelveCountdownConfig a x y z)
      (twelveCountdownConfig b u v w)

private theorem countdown_step {B h q : ℕ}
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h) (n : ℕ)
    (a b : TwelveCountdownState B q) (x y z u v w : ℕ)
    (d e f : TwoWayDir)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1)
    (hu : u ≤ n+1) (hv : v ≤ n+1) (hw : w ≤ n+1)
    (ht : twelveCountdownTick F i a
      (fun j => twoWayLetter (List.replicate n ()) (twelveMotionCoordinates x y z j)) =
        some (b,countdownMoves d e f))
    (hd : TwoWayMoveAt d x u) (he : TwoWayMoveAt e y v)
    (hf : TwoWayMoveAt f z w) :
    TwoWayStep false (twelveCountdownMachine B F s i) (List.replicate n ())
      (twelveCountdownConfig a x y z) (twelveCountdownConfig b u v w) := by
  apply twelveRoutineMachine_step ((0,s,TwelveCountdownMode.consume) : TwelveCountdownState B q)
    countdownAccept (twelveCountdownTick F i) n a b
      (twelveMotionCoordinates x y z) (twelveMotionCoordinates u v w)
      (countdownMoves d e f)
  · intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  · intro j
    fin_cases j
    · exact hu
    · exact hv
    · exact hw
  · exact ht
  · intro j
    fin_cases j
    · exact hd
    · exact he
    · exact hf

/-- Starting with a borrow in progress, sweep the countdown head
right to its marker. Neither the time head nor the probe moves,
and the frozen state is unchanged. -/
private theorem countdown_borrow {B h q : ℕ}
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h)
    (n : ℕ) (g : Fin (B+1)) (a : Fin q) (x z : ℕ)
    (hx : x ≤ n+1) (hz : z ≤ n+1) :
    ∀ r p : ℕ, p+r = n+1 →
      CountdownReach F s i n (g,a,.borrow) x p z (g,a,.consume) x (n+1) z := by
  intro r
  induction r with
  | zero =>
      intro p hp
      have he : p = n+1 := by omega
      subst p
      have hm := (twelveUnaryLetter_right_iff n (n+1) le_rfl).mpr rfl
      apply Relation.ReflTransGen.single
      apply countdown_step F s i n (g,a,.borrow) (g,a,.consume)
        x (n+1) z x (n+1) z .stay .stay .stay
        hx le_rfl hz hx le_rfl hz
      · change (if twoWayLetter (List.replicate n ()) (n+1) = .right then
            some ((g,a,TwelveCountdownMode.consume),countdownMoves .stay .stay .stay)
          else some ((g,a,TwelveCountdownMode.borrow),countdownMoves .stay .right .stay)) = _
        rw [if_pos hm]
      · rfl
      · rfl
      · rfl
  | succ r ih =>
      intro p hp
      have hb : p ≤ n+1 := by omega
      have hb' : p+1 ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) p ≠ .right := by
        intro he
        have H := (twelveUnaryLetter_right_iff n p hb).mp he
        omega
      have hs := countdown_step F s i n (g,a,.borrow) (g,a,.borrow)
        x p z x (p+1) z .stay .right .stay hx hb hz hx hb' hz (by
          change (if twoWayLetter (List.replicate n ()) p = .right then
              some ((g,a,TwelveCountdownMode.consume),countdownMoves .stay .stay .stay)
            else some ((g,a,TwelveCountdownMode.borrow),countdownMoves .stay .right .stay)) = _
          rw [if_neg hn]) rfl rfl rfl
      exact Relation.ReflTransGen.head hs (ih (p+1) (by omega))

/-- Running the autonomous table for a positive number of steps
is one action followed by the orbit started in its target state. -/
theorem twelveOrbitState_consume {h q : ℕ} (F : Fin q → Action q h)
    (s : Fin q) (t : ℕ) :
    twelveOrbitState F s (t+1) = twelveOrbitState F (F s).1 t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun a => (F a).1) ih

/-- The displacement of the initial action adds to that of the
remaining orbit, including when the initial action is stationary. -/
theorem twelveOrbitDisplacement_consume {h q : ℕ} (F : Fin q → Action q h)
    (s : Fin q) (t : ℕ) (i : Fin h) :
    twelveOrbitDisplacement F s (t+1) i =
      ((F s).2 i).toNat + twelveOrbitDisplacement F (F s).1 t i := by
  induction t with
  | zero =>
      change 0 + ((F s).2 i).toNat = ((F s).2 i).toNat + 0
      exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ t ih =>
      change twelveOrbitDisplacement F s (t+1) i +
          ((F (twelveOrbitState F s (t+1))).2 i).toNat =
        ((F s).2 i).toNat + (twelveOrbitDisplacement F (F s).1 t i +
          ((F (twelveOrbitState F (F s).1 t)).2 i).toNat)
      rw [ih,twelveOrbitState_consume]
      exact Nat.add_assoc _ _ _

/-- Each consume step decreases the represented remaining time
by one. The two cases are a physical left move and a borrow sweep.
The induction is on the numerical remaining time, not a machine
state containing the input length. -/
private theorem countdown_replay {B h q : ℕ}
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h) (n x : ℕ)
    (hx : x ≤ n+1) :
    ∀ (t : ℕ) (g : Fin (B+1)) (a : Fin q) (p r : ℕ),
      p ≤ n+1 → g.val*(n+2)+p = t →
      r+twelveOrbitDisplacement F a t i ≤ n+1 →
      CountdownReach F s i n (g,a,.consume) x p r
        (0,twelveOrbitState F a t,.done) x 0
        (r+twelveOrbitDisplacement F a t i) := by
  intro t
  induction t with
  | zero =>
      intro g a p r hp ht hr
      have hpz : p = 0 := by omega
      subst p
      have hg : ¬ 0 < g.val := by
        intro h
        have hm := Nat.mul_pos h (show 0 < n+2 by omega)
        omega
      have hr' : r ≤ n+1 := by
        change r + 0 ≤ n+1 at hr
        exact hr
      change CountdownReach F s i n (g,a,.consume) x 0 r (0,a,.done) x 0 r
      apply Relation.ReflTransGen.single
      apply countdown_step F s i n (g,a,.consume) (0,a,.done)
        x 0 r x 0 r .stay .stay .stay hx hp hr' hx hp hr'
      · change (if (twoWayLetter (List.replicate n ()) 0) = .left then
          (if 0 < g.val then
            some ((⟨g.val-1, by have hh' := g.isLt; omega⟩,
              (F a).1,TwelveCountdownMode.borrow),
              countdownMoves .stay .stay (countdownDirection ((F a).2 i)))
            else some ((0,a,TwelveCountdownMode.done),countdownMoves .stay .stay .stay))
          else some ((g,(F a).1,TwelveCountdownMode.consume),
            countdownMoves .stay .left (countdownDirection ((F a).2 i)))) = _
        rw [if_pos (show twoWayLetter (List.replicate n ()) 0 = .left from rfl),if_neg hg]
      · rfl
      · rfl
      · rfl
  | succ t ih =>
      intro g a p r hp ht hr
      have he := twelveOrbitDisplacement_consume F a t i
      have hstate := twelveOrbitState_consume F a t
      rw [he] at hr
      have hr' : r+((F a).2 i).toNat+
          twelveOrbitDisplacement F (F a).1 t i ≤ n+1 := by
        rw [Nat.add_assoc]
        exact hr
      have hrb : r ≤ n+1 := by omega
      have hnext : r+((F a).2 i).toNat ≤ n+1 := by omega
      have hsum : r+((F a).2 i).toNat+twelveOrbitDisplacement F (F a).1 t i =
          r+twelveOrbitDisplacement F a (t+1) i := by
        rw [he,Nat.add_assoc]
      cases p with
      | zero =>
          have hg : 0 < g.val := by
            by_cases hh : g.val = 0
            · rw [hh,Nat.zero_mul] at ht
              omega
            · omega
          let g' : Fin (B+1) := ⟨g.val-1,by have hh := g.isLt; omega⟩
          have hg' : g.val = g'.val+1 := by
            change g.val = g.val-1+1
            omega
          have hmul : g.val*(n+2) = g'.val*(n+2)+(n+2) := by
            calc
              _ = (g'.val+1)*(n+2) := congrArg (fun u : ℕ => u*(n+2)) hg'
              _ = _ := by rw [Nat.add_mul,Nat.one_mul]
          have hremain : g'.val*(n+2)+(n+1) = t := by omega
          have hs := countdown_step F s i n (g,a,.consume) (g',(F a).1,.borrow)
            x 0 r x 0 (r+((F a).2 i).toNat)
            .stay .stay (countdownDirection ((F a).2 i))
            hx hp hrb hx hp hnext (by
              change (if twoWayLetter (List.replicate n ()) 0 = .left then
                  (if 0 < g.val then
                    some ((⟨g.val-1, by have hh' := g.isLt; omega⟩,
                      (F a).1,TwelveCountdownMode.borrow),
                      countdownMoves .stay .stay (countdownDirection ((F a).2 i)))
                  else some ((0,a,TwelveCountdownMode.done),countdownMoves .stay .stay .stay))
                else some ((g,(F a).1,TwelveCountdownMode.consume),
                  countdownMoves .stay .left (countdownDirection ((F a).2 i)))) = _
              rw [if_pos (show twoWayLetter (List.replicate n ()) 0 = .left from rfl),if_pos hg]) rfl rfl (countdownDirection_move _ _)
          have hb := countdown_borrow F s i n g' (F a).1 x
            (r+((F a).2 i).toNat) hx hnext (n+1) 0 (Nat.zero_add _)
          have htail := ih g' (F a).1 (n+1) (r+((F a).2 i).toNat)
            le_rfl hremain hr'
          rw [hstate,← hsum]
          exact Relation.ReflTransGen.head hs (hb.trans htail)
      | succ p =>
          have hb : p ≤ n+1 := by omega
          have hremain : g.val*(n+2)+p = t := by omega
          have hn : twoWayLetter (List.replicate n ()) (p+1) ≠ .left := by
            intro H
            have H' := (twelveUnaryLetter_left_iff n (p+1)).mp H
            omega
          have hs := countdown_step F s i n (g,a,.consume) (g,(F a).1,.consume)
            x (p+1) r x p (r+((F a).2 i).toNat)
            .stay .left (countdownDirection ((F a).2 i))
            hx hp hrb hx hb hnext (by
              change (if twoWayLetter (List.replicate n ()) (p+1) = .left then
                  (if 0 < g.val then
                    some ((⟨g.val-1, by have hh' := g.isLt; omega⟩,
                      (F a).1,TwelveCountdownMode.borrow),
                      countdownMoves .stay .stay (countdownDirection ((F a).2 i)))
                  else some ((0,a,TwelveCountdownMode.done),countdownMoves .stay .stay .stay))
                else some ((g,(F a).1,TwelveCountdownMode.consume),
                  countdownMoves .stay .left (countdownDirection ((F a).2 i)))) = _
              rw [if_neg hn]) rfl rfl (countdownDirection_move _ _)
          have htail := ih g (F a).1 p (r+((F a).2 i).toNat) hb hremain hr'
          rw [hstate,← hsum]
          exact Relation.ReflTransGen.head hs htail

/-- A bounded high digit and a physical countdown coordinate
realize the prescribed finite orbit. The time head is unchanged,
the countdown is exhausted, and the probe gains exactly the
orbit displacement. All transitions are genuine machine steps. -/
theorem twelveCountdown_correct {B h q : ℕ}
    (F : Fin q → Action q h) (s : Fin q) (i : Fin h)
    (n t : ℕ) (g : Fin (B+1)) (a : Fin q) (x p r : ℕ)
    (hx : x ≤ n+1) (hp : p ≤ n+1)
    (ht : g.val*(n+2)+p = t)
    (hr : r+twelveOrbitDisplacement F a t i ≤ n+1) :
    TwelveRoutineHalts (twelveCountdownMachine B F s i) n
      (twelveCountdownConfig (g,a,.consume) x p r)
      (twelveCountdownConfig (B:=B) (0,twelveOrbitState F a t,.done)
        x 0 (r+twelveOrbitDisplacement F a t i)) := by
  refine ⟨countdown_replay F s i n x hx t g a p r hp ht hr,?_,?_⟩
  · exact twelveRoutineMachine_terminal ((0,s,TwelveCountdownMode.consume) : TwelveCountdownState B q)
      countdownAccept (twelveCountdownTick F i) n
      (0,twelveOrbitState F a t,.done)
      (twelveMotionCoordinates x 0 (r+twelveOrbitDisplacement F a t i))
      (fun _ => rfl)
  · change countdownAccept ((Fintype.equivFin (TwelveCountdownState B q)).symm
      (Fintype.equivFin (TwelveCountdownState B q)
        (0,twelveOrbitState F a t,TwelveCountdownMode.done))) = true
    rw [Equiv.symm_apply_apply]; rfl

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveCountdownMachine_det
#print axioms Agafonov.MultiheadLanguage.twelveOrbitState_consume
#print axioms Agafonov.MultiheadLanguage.twelveOrbitDisplacement_consume
#print axioms Agafonov.MultiheadLanguage.twelveCountdown_correct
