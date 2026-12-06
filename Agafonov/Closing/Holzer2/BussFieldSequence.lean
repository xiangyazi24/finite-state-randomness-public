module
public import Agafonov.Closing.Holzer2.BussFieldTake
public import Agafonov.Closing.Holzer2.BussControlResume
@[expose] public section

/-!
# Repeated ruler-controlled field extraction

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. A fixed
list of sweeps converts several ruler widths into one binary
field without computing the width as a numerical work-tape value.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

abbrev bussFieldStage (C : ℕ) : BussRoutine 1 4 (bussFieldTake C).control :=
  BussRoutine.ofMachine (bussFieldTake C)

def bussFieldStop : BussRoutine 1 4 1 where
  start := fun _ => 0
  accept := fun _ => true
  query := fun _ => false
  next := fun _ _ _ => none

/-- Run a fixed list of field passes. Pass C consumes e+C bits. -/
def bussFieldSequence : List ℕ → Σ c, BussRoutine 1 4 c
  | [] => ⟨1, bussFieldStop⟩
  | C :: cs =>
      let G := (bussFieldSequence cs).2
      let M := bussControlCompose (bussFieldStage C) G (fun b _ => G.start b)
      ⟨M.control, BussRoutine.ofMachine M⟩

/-- The total width is the sum of the requested field lengths. -/
def bussFieldSequenceWidth (e : ℕ) (cs : List ℕ) : ℕ :=
  (cs.map (fun C => e + C)).sum

/-- The step count includes one stationary dispatch per pass. -/
def bussFieldSequenceSteps (e : ℕ) (cs : List ℕ) : ℕ :=
  (cs.map (fun C => 3 * e + 2 * C + 5)).sum

/-- Entry head positions and contents are those of a single field
pass, with the sequence's finite control. -/
def bussFieldSequenceEntry (cs : List ℕ) (address q out : List Bool) (e mirror addrHead : ℕ) :
    HolzerLogtimeConfig (bussFieldSequence cs).2.toMachine :=
  let template := bussFieldTakeEntryAppend 0 address q out e mirror addrHead
  ⟨(bussFieldSequence cs).2.start none, template.head, template.cells⟩

private theorem takeFieldPrefix_compose (q : List Bool) (a b : ℕ) :
    (q.take (q.length - a)).take ((q.take (q.length - a)).length - b) =
      q.take (q.length - (a + b)) := by
  rw [List.length_take, min_eq_left (Nat.sub_le _ _), List.take_take,
    min_eq_left (Nat.sub_le _ _)]
  congr 1
  omega

/-- The sequence appends the full extracted width, leaves exactly
the remaining high quotient, restores the ruler, and blocks. -/
theorem bussFieldSequence_run (cs : List ℕ) (w address q out : List Bool)
    (time e mirror addrHead : ℕ) :
    let M := (bussFieldSequence cs).2.toMachine
    let m := bussFieldSequenceWidth e cs
    let steps := bussFieldSequenceSteps e cs
    let result := bussFieldTakeEntryAppend 0 address (q.take (q.length - m))
      (out ++ bussFieldBits q m) e mirror addrHead
    ∃ z, bussContinue M w time (some (bussFieldSequenceEntry cs address q out e mirror addrHead))
          steps = some z ∧
      holzerLogtimeAction M w (time + steps) z = none ∧
      z.head = result.head ∧ z.cells = result.cells := by
  induction cs generalizing q out time with
  | nil =>
      have hb : bussFieldBits q 0 = [] := List.ofFn_zero
      refine ⟨bussFieldSequenceEntry [] address q out e mirror addrHead, rfl, rfl, ?_, ?_⟩ <;>
        (simp [bussFieldSequenceEntry, bussFieldSequenceWidth, hb]; rfl)
  | cons C cs ih =>
      let F := bussFieldStage C
      let G := (bussFieldSequence cs).2
      let start : Option Bool → Fin (bussFieldTake C).control → Fin (bussFieldSequence cs).1 :=
        fun b _ => G.start b
      let a := 3 * e + 2 * C + 4
      let r := q.take (q.length - (e + C))
      let emit := out ++ bussFieldBits q (e + C)
      let source : HolzerLogtimeConfig F.toMachine :=
        bussFieldTakeEntryAppend C address q out e mirror addrHead
      let middle : HolzerLogtimeConfig F.toMachine :=
        bussFieldTakeExitAppend C address q out e mirror addrHead
      have hf := bussFieldTake_append_run C w address q out time e mirror addrHead
      have hb : holzerLogtimeAction F.toMachine w (time + a) middle = none :=
        bussFieldTake_exit_blocked_append C w address q out (time + a) e mirror addrHead
      obtain ⟨z, hz, hblock, hhead, hcells⟩ := ih r emit (time + a + 1)
      have hentry :
          bussControlRestart (F := F) G start none middle =
            bussFieldSequenceEntry cs address r emit e mirror addrHead := rfl
      rw [← hentry] at hz
      have hfull := bussControlCompose_continue F G start w none time a (bussFieldSequenceSteps e cs)
        source middle z hf hb hz
      have hsteps : bussFieldSequenceSteps e (C :: cs) = a + 1 + bussFieldSequenceSteps e cs := by
        simp only [bussFieldSequenceSteps, List.map_cons, List.sum_cons, a]
      let b := bussFieldSequenceWidth e cs
      have hprefix : r.take (r.length - b) = q.take (q.length - bussFieldSequenceWidth e (C :: cs)) :=
        takeFieldPrefix_compose q (e + C) b
      have hemit : emit ++ bussFieldBits r b = out ++ bussFieldBits q (bussFieldSequenceWidth e (C :: cs)) :=
        (List.append_assoc out (bussFieldBits q (e + C)) (bussFieldBits r b)).trans
          (congrArg (fun bits => out ++ bits) (bussFieldBits_append q (e + C) b).symm)
      let resultOf (rest bits : List Bool) : HolzerLogtimeConfig (bussFieldTake 0) :=
        bussFieldTakeEntryAppend 0 address rest bits e mirror addrHead
      have hresult : resultOf (r.take (r.length - b)) (emit ++ bussFieldBits r b) =
          resultOf (q.take (q.length - bussFieldSequenceWidth e (C :: cs)))
            (out ++ bussFieldBits q (bussFieldSequenceWidth e (C :: cs))) :=
        congrArg₂ resultOf hprefix hemit
      have hh := congrArg (@HolzerLogtimeConfig.head (bussFieldTake 0)) hresult
      have hc := congrArg (@HolzerLogtimeConfig.cells (bussFieldTake 0)) hresult
      let z' := bussControlComposeRight F G start none z
      refine ⟨z', ?_, ?_, ?_, ?_⟩
      · rw [hsteps]
        exact hfull
      · change holzerLogtimeAction (bussControlCompose F G start) w
          (time + bussFieldSequenceSteps e (C :: cs)) z' = none
        have ht : time + bussFieldSequenceSteps e (C :: cs) =
            time + a + 1 + bussFieldSequenceSteps e cs := by rw [hsteps]; omega
        rw [ht]
        exact bussControlComposeRight_blocked F G start w none _ z hblock
      · change z.head = (resultOf (q.take (q.length - bussFieldSequenceWidth e (C :: cs)))
          (out ++ bussFieldBits q (bussFieldSequenceWidth e (C :: cs)))).head
        exact Eq.trans hhead hh
      · change z.cells = (resultOf (q.take (q.length - bussFieldSequenceWidth e (C :: cs)))
          (out ++ bussFieldBits q (bussFieldSequenceWidth e (C :: cs)))).cells
        exact Eq.trans hcells hc


end

end Agafonov.Closing.Holzer2
