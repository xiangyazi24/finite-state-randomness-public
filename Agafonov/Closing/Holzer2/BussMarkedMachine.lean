import Agafonov.Closing.Holzer2.BussMarkedProbe

/-!
# A finite-control machine for marked random access

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3. Starting
with the marked coordinate on the index tape, the routine executes
at most two predecessor passes and two ordinary input queries.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

private inductive MarkPhase where
  | subtractFirst : Fin 4 → MarkPhase
  | probeFirst
  | seekLast
  | subtractSecond : Fin 4 → MarkPhase
  | probeSecond
  | exit : Fin 5 → MarkPhase
  deriving Fintype

private def markCode : MarkPhase ≃ Fin (Fintype.card MarkPhase) := Fintype.equivFin _

private abbrev MarkCell := Option (Bool ⊕ Fin 1)

private def markMoves (seen : Fin 4 → MarkCell) (dir : Move) :
    Fin 4 → MarkCell × Move :=
  fun i => (seen i, if i = 0 ∨ i = 3 then dir else .stay)

private def markStart : Fin 4 := bussDecrement.start none

private def markTable (phase : MarkPhase) (seen : Fin 4 → MarkCell)
    (response : Option (Option Bool)) : Option (MarkPhase × (Fin 4 → MarkCell × Move)) :=
  match phase with
  | .subtractFirst s =>
    match bussDecrement.next s seen none with
    | some (s', a) => some (.subtractFirst s', a)
    | none => some (if bussDecrement.accept s then .probeFirst else .exit 0,
      markMoves seen .stay)
  | .probeFirst =>
    match response with
    | some (some b) => some (.exit (if b then 3 else 2), markMoves seen .stay)
    | some none => some (.seekLast, markMoves seen .stay)
    | none => none
  | .seekLast =>
    match seen 0 with
    | some (.inl _) => some (.seekLast, markMoves seen .right)
    | _ => some (.subtractSecond markStart, markMoves seen .left)
  | .subtractSecond s =>
    match bussDecrement.next s seen none with
    | some (s', a) => some (.subtractSecond s', a)
    | none => some (if bussDecrement.accept s then .probeSecond else .exit 1,
      markMoves seen .stay)
  | .probeSecond =>
    match response with
    | some a => some (.exit (if a.isSome then 1 else 4), markMoves seen .stay)
    | none => none
  | .exit _ => none

/-- Given a nonempty binary numeral on the index tape and both heads
at the last digit, compute the marked observation in finite control. -/
abbrev bussMarkedMachine : HolzerLogtimeMachine where
  control := Fintype.card MarkPhase
  alphabet := 1
  tapes := 2
  start := fun _ => markCode (.subtractFirst markStart)
  accept := fun _ => false
  query := fun s => match markCode.symm s with
    | .probeFirst | .probeSecond => true
    | _ => false
  next := fun s seen response =>
    (markTable (markCode.symm s) seen response).map fun (z, a) => (markCode z, a)

/-- Interpret one of the five halted outcomes. Intermediate states
have no designated observation. -/
def bussMarkedResult (c : HolzerLogtimeConfig bussMarkedMachine) :
    Option (HolzerTapeSym Bool) :=
  match markCode.symm c.state with
  | .exit i =>
      if i = 0 then some .left
      else if i = 1 then some .right
      else if i = 2 then some (.letter false)
      else if i = 3 then some (.letter true)
      else none
  | _ => none

private def markConfig (s : MarkPhase) (z : HolzerLogtimeConfig bussDecrement) :
    HolzerLogtimeConfig bussMarkedMachine :=
  ⟨markCode s, z.head, z.cells⟩

private def markBorrowPhase (second : Bool) (s : Fin 4) : MarkPhase :=
  if second then .subtractSecond s else .subtractFirst s

private def markBorrowConfig (second : Bool) (z : HolzerLogtimeConfig bussDecrement) :
    HolzerLogtimeConfig bussMarkedMachine :=
  markConfig (markBorrowPhase second z.state) z

/-- Entry positions and contents for the marked observation routine. -/
def bussMarkedEntry (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool) :
    HolzerLogtimeConfig bussMarkedMachine :=
  markBorrowConfig false (bussBorrowConfig idle bits (bits.length - 1) false true)

private theorem markAction (w : List Bool) (t : ℕ)
    (z : HolzerLogtimeConfig bussDecrement) (s : MarkPhase) :
    holzerLogtimeAction bussMarkedMachine w t (markConfig s z) =
      (markTable s (fun i => (markConfig s z).cells i ((markConfig s z).head i))
        (match s with
          | .probeFirst | .probeSecond => some w[holzerLogtimeAddress t (z.cells 0)]?
          | _ => none)).map (fun (z', a) => (markCode z', a)) := by
  cases s <;> simp only [holzerLogtimeAction, bussMarkedMachine, markConfig,
    Equiv.symm_apply_apply, if_true, Bool.false_eq_true, if_false]

private theorem markAction_borrow (second : Bool) (w : List Bool) (t : ℕ)
    (z : HolzerLogtimeConfig bussDecrement) :
    holzerLogtimeAction bussMarkedMachine w t (markBorrowConfig second z) =
      (match holzerLogtimeAction bussDecrement w t z with
        | some (s, a) => some (markBorrowPhase second s, a)
        | none =>
          some (if second then
              (if bussDecrement.accept z.state then .probeSecond else .exit 1)
            else (if bussDecrement.accept z.state then .probeFirst else .exit 0),
            markMoves (fun i => z.cells i (z.head i)) .stay)).map
        (fun (s, a) => (markCode s, a)) := by
  unfold markBorrowConfig
  rw [markAction]
  cases second <;> rfl

private theorem markStep_borrow (second : Bool) (w : List Bool) (t : ℕ)
    {z z' : HolzerLogtimeConfig bussDecrement} (h : bussStep bussDecrement w t z = some z') :
    bussStep bussMarkedMachine w t (markBorrowConfig second z) = some (markBorrowConfig second z') := by
  cases he : holzerLogtimeAction bussDecrement w t z with
  | none =>
      rw [bussStep, he] at h
      cases h
  | some action =>
      obtain ⟨s, a⟩ := action
      rw [bussStep, he] at h
      have hz : bussWrite bussDecrement s a z = z' := Option.some.inj h
      subst z'
      rewrite [bussStep, markAction_borrow, he]
      rfl

private theorem markContinue_borrow (second : Bool) (w : List Bool) (t steps : ℕ)
    {z z' : HolzerLogtimeConfig bussDecrement}
    (h : bussContinue bussDecrement w t (some z) steps = some z') :
    bussContinue bussMarkedMachine w t (some (markBorrowConfig second z)) steps =
      some (markBorrowConfig second z') := by
  induction steps generalizing z' with
  | zero =>
      have hz : z = z' := Option.some.inj h
      subst z'
      rfl
  | succ steps ih =>
      simp only [bussContinue] at h ⊢
      cases he : bussContinue bussDecrement w t (some z) steps with
      | none => simp [he] at h
      | some x =>
          rw [he, Option.bind_some] at h
          rw [ih he, Option.bind_some]
          exact markStep_borrow second w _ h

private theorem markContinue_add (w : List Bool) (t a b : ℕ)
    (z : Option (HolzerLogtimeConfig bussMarkedMachine)) :
    bussContinue bussMarkedMachine w t z (a + b) =
      bussContinue bussMarkedMachine w (t + a) (bussContinue bussMarkedMachine w t z a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      change (bussContinue bussMarkedMachine w t z (a + b)).bind
          (bussStep bussMarkedMachine w (t + (a + b))) =
        (bussContinue bussMarkedMachine w (t + a)
          (bussContinue bussMarkedMachine w t z a) b).bind
          (bussStep bussMarkedMachine w (t + a + b))
      rw [ih, Nat.add_assoc]

private theorem markRun_add (w : List Bool) (t a b : ℕ)
    {z z' z'' : HolzerLogtimeConfig bussMarkedMachine}
    (ha : bussContinue bussMarkedMachine w t (some z) a = some z')
    (hb : bussContinue bussMarkedMachine w (t + a) (some z') b = some z'') :
    bussContinue bussMarkedMachine w t (some z) (a + b) = some z'' := by
  rwa [markContinue_add, ha]

private theorem markRun_one (w : List Bool) (t : ℕ)
    {z z' : HolzerLogtimeConfig bussMarkedMachine}
    (h : bussStep bussMarkedMachine w t z = some z') :
    bussContinue bussMarkedMachine w t (some z) 1 = some z' := by
  simpa only [bussContinue, Option.bind_some, Nat.add_zero] using h

private theorem markConfig_move (z : HolzerLogtimeConfig bussDecrement)
    (s s' : MarkPhase) (dir : Move) :
    bussWrite bussMarkedMachine (markCode s')
      (markMoves (fun i => (markConfig s z).cells i ((markConfig s z).head i)) dir)
      (markConfig s z) =
      markConfig s' { z with
        head := fun i => if i = 0 ∨ i = 3 then dir.apply (z.head i) else z.head i } := by
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · funext i
    by_cases hi : i = 0 ∨ i = 3 <;> simp [bussWrite, markMoves, markConfig, Move.apply, hi]
  · funext i
    exact Function.update_eq_self _ _

private theorem markConfig_num_move (idle : HolzerLogtimeConfig bussDecrement)
    (bits : List Bool) (i : ℕ) (exit borrow : Bool) (s s' : MarkPhase) (dir : Move) :
    let z := bussBorrowConfig idle bits i exit borrow
    bussWrite bussMarkedMachine (markCode s')
      (markMoves (fun j => (markConfig s z).cells j ((markConfig s z).head j)) dir)
      (markConfig s z) =
      markConfig s' (bussBorrowConfig idle bits (dir.apply i) exit borrow) := by
  dsimp only
  rw [markConfig_move]
  apply congrArg (markConfig s')
  refine bussConfig_eq ?_ ?_ ?_
  · rfl
  · funext j
    by_cases hj : j = 0 ∨ j = 3 <;> simp [bussBorrowConfig, hj]
  · rfl

private theorem markStep_subExit (second : Bool) (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool) (borrow : Bool) :
    let z := bussBorrowConfig idle bits 0 true borrow
    let s := markBorrowPhase second z.state
    let s' := if second then (if borrow then MarkPhase.exit 1 else .probeSecond)
      else if borrow then .exit 0 else .probeFirst
    bussStep bussMarkedMachine w t (markConfig s z) = some (markConfig s' z) := by
  dsimp only
  change bussStep bussMarkedMachine w t
      (markBorrowConfig second (bussBorrowConfig idle bits 0 true borrow)) =
    _
  obtain ⟨hblock, haccept⟩ := bussDecrement_exit w t idle bits borrow
  change holzerLogtimeAction bussDecrement w t (bussBorrowConfig idle bits 0 true borrow) = none at hblock
  change bussDecrement.accept (bussBorrowConfig idle bits 0 true borrow).state = !borrow at haccept
  rw [bussStep, markAction_borrow, hblock, haccept]
  cases second <;> cases borrow <;>
    exact congrArg some (markConfig_num_move idle bits 0 true _ _ _ .stay)

private theorem markStep_first (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool)
    (ht : bits.length ≤ t + 1) :
    let z := bussBorrowConfig idle bits 0 true false
    let s' := match w[bussBinaryValue bits]? with
      | some bit => MarkPhase.exit (if bit then 3 else 2)
      | none => .seekLast
    bussStep bussMarkedMachine w t (markConfig .probeFirst z) = some (markConfig s' z) := by
  dsimp only
  unfold bussStep
  rw [markAction]
  change ((markTable .probeFirst _ (some w[holzerLogtimeAddress t
    (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]?)).map _).map _ = _
  rw [bussAddressTape_value bits ht]
  cases w[bussBinaryValue bits]? <;>
    exact congrArg some (markConfig_num_move idle bits 0 true false _ _ .stay)

private theorem markStep_second (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool)
    (ht : bits.length ≤ t + 1) :
    let z := bussBorrowConfig idle bits 0 true false
    let s' := MarkPhase.exit (if w[bussBinaryValue bits]?.isSome then 1 else 4)
    bussStep bussMarkedMachine w t (markConfig .probeSecond z) = some (markConfig s' z) := by
  dsimp only
  unfold bussStep
  rw [markAction]
  change ((markTable .probeSecond _ (some w[holzerLogtimeAddress t
    (fun j => bits[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]?)).map _).map _ = _
  rw [bussAddressTape_value bits ht]
  exact congrArg some (markConfig_num_move idle bits 0 true false _ _ .stay)

private theorem markStep_seek (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool) (i : ℕ)
    (hi : i < bits.length) :
    bussStep bussMarkedMachine w t (markConfig .seekLast (bussBorrowConfig idle bits i true false)) =
      some (markConfig .seekLast (bussBorrowConfig idle bits (i + 1) true false)) := by
  let z := bussBorrowConfig idle bits i true false
  let seen : Fin 4 → MarkCell := fun j => (markConfig .seekLast z).cells j ((markConfig .seekLast z).head j)
  have hseen : seen 0 = some (.inl bits[i]) := by
    change bits[i]?.map (Sum.inl : Bool → Bool ⊕ Fin 1) = _
    rewrite [List.getElem?_eq_getElem hi]
    rfl
  unfold bussStep
  rw [markAction]
  change ((markTable .seekLast seen none).map _).map _ = _
  have htab : markTable .seekLast seen none = some (.seekLast, markMoves seen .right) := by
    change (match seen 0 with
      | some (.inl _) => some (MarkPhase.seekLast, markMoves seen .right)
      | _ => some (MarkPhase.subtractSecond markStart, markMoves seen .left)) = _
    rw [hseen]
  rw [htab]
  exact congrArg some (markConfig_num_move idle bits i true false _ _ .right)

private theorem markStep_foundLast (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool) :
    bussStep bussMarkedMachine w t
        (markConfig .seekLast (bussBorrowConfig idle bits bits.length true false)) =
      some (markBorrowConfig true (bussBorrowConfig idle bits (bits.length - 1) false true)) := by
  let z := bussBorrowConfig idle bits bits.length true false
  let seen : Fin 4 → MarkCell := fun j => (markConfig .seekLast z).cells j ((markConfig .seekLast z).head j)
  have hseen : seen 0 = none := by
    change bits[bits.length]?.map (Sum.inl : Bool → Bool ⊕ Fin 1) = _
    have hn : bits[bits.length]? = none := List.getElem?_eq_none_iff.mpr le_rfl
    rewrite [hn]
    rfl
  unfold bussStep
  rw [markAction]
  change ((markTable .seekLast seen none).map _).map _ = _
  have htab : markTable .seekLast seen none =
      some (.subtractSecond markStart, markMoves seen .left) := by
    change (match seen 0 with
      | some (.inl _) => some (MarkPhase.seekLast, markMoves seen .right)
      | _ => some (MarkPhase.subtractSecond markStart, markMoves seen .left)) = _
    rw [hseen]
  rw [htab]
  exact congrArg some (markConfig_num_move idle bits bits.length true false _ _ .left)

private theorem markRun_seek (w : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (bits : List Bool) :
    bussContinue bussMarkedMachine w t
        (some (markConfig .seekLast (bussBorrowConfig idle bits 0 true false))) (bits.length + 1) =
      some (markBorrowConfig true (bussBorrowConfig idle bits (bits.length - 1) false true)) := by
  have hscan (i : ℕ) (hi : i ≤ bits.length) :
      bussContinue bussMarkedMachine w t
        (some (markConfig .seekLast (bussBorrowConfig idle bits 0 true false))) i =
      some (markConfig .seekLast (bussBorrowConfig idle bits i true false)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [bussContinue, ih (by omega), Option.bind_some]
      exact markStep_seek w _ idle bits i (by omega)
  rw [bussContinue, hscan bits.length le_rfl, Option.bind_some]
  exact markStep_foundLast w _ idle bits

private theorem markStop (w : List Bool) (t : ℕ) (z : HolzerLogtimeConfig bussDecrement)
    (i : Fin 5) : holzerLogtimeAction bussMarkedMachine w t (markConfig (.exit i) z) = none := by
  rw [markAction]
  rfl

/-- The final predecessor leaves both active heads at the origin, keeps
the other tapes, and retains the original index width. -/
structure BussMarkedFrame (idle : HolzerLogtimeConfig bussDecrement) (width : ℕ)
    (z : HolzerLogtimeConfig bussMarkedMachine) : Prop where
  indexHead : z.head 0 = 0
  mirrorHead : z.head 3 = 0
  firstHead : z.head 1 = idle.head 1
  secondHead : z.head 2 = idle.head 2
  firstCells : z.cells 1 = idle.cells 1
  secondCells : z.cells 2 = idle.cells 2
  mirrorCells : z.cells 3 = bussRulerMirrorTape
  index : ∃ bits : List Bool, bits.length = width ∧
    z.cells 0 = fun i => bits[i]?.map Sum.inl

private theorem markBorrowFrame (idle : HolzerLogtimeConfig bussDecrement) {width : ℕ}
    (bits : List Bool) (borrow : Bool) (phase : MarkPhase) (hlen : bits.length = width) :
    BussMarkedFrame idle width (markConfig phase (bussBorrowConfig idle bits 0 true borrow)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨bits, hlen, rfl⟩⟩

/-- The two local predecessor passes and the two probes return the
exact marked symbol in a linear number of steps in the supplied width.
The final result includes the tape contents and head positions. -/
theorem bussMarkedMachine_run_frame (w bits : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (hb : bits ≠ []) :
    ∃ steps z, steps ≤ 3 * bits.length + 5 ∧
      bussContinue bussMarkedMachine w t (some (bussMarkedEntry idle bits)) steps = some z ∧
      holzerLogtimeAction bussMarkedMachine w (t + steps) z = none ∧
      bussMarkedResult z = Agafonov.Closing.Holzer.markedQuery w (bussBinaryValue bits) ∧
      BussMarkedFrame idle bits.length z := by
  let first := bussBorrow bits [] true
  let second := bussBorrow first.1 [] true
  let z₁ := bussBorrowConfig idle first.1 0 true first.2
  let z₂ := bussBorrowConfig idle second.1 0 true second.2
  let l := bits.length
  have hf : first.1.length = l := (bussBorrow_spec bits true).1
  have hs : second.1.length = l := (bussBorrow_spec first.1 true).1.trans hf
  have hfirstNonempty : first.1 ≠ [] := by
    intro he
    apply hb
    apply List.length_eq_zero_iff.mp
    exact hf.symm.trans (by rw [he]; rfl)
  have hcalc := bussMarkFromProbes_correct w bits l l (by omega) (by omega)
  change bussMarkFromProbes first.2
    w[holzerLogtimeAddress l (fun j => first.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]?
    second.2 w[holzerLogtimeAddress l (fun j => second.1[j]?.map (Sum.inl : Bool → Bool ⊕ Fin 1))]? = _
    at hcalc
  rw [bussAddressTape_value _ (by omega), bussAddressTape_value _ (by omega)] at hcalc
  have hsub : bussContinue bussDecrement w t
      (some (bussBorrowConfig idle bits (l - 1) false true)) l = some z₁ := by
    simpa only [List.append_nil] using bussDecrement_run w t idle bits [] true hb
  have hr₁ := markContinue_borrow false w t l hsub
  have hstep := markStep_subExit false w (t + l) idle first.1 first.2
  change bussStep bussMarkedMachine w (t + l) (markBorrowConfig false z₁) =
    some (markConfig (if first.2 then .exit 0 else .probeFirst) z₁) at hstep
  have hrun := markRun_add w t l 1 hr₁ (markRun_one w _ hstep)
  cases h₁ : first.2 with
  | true =>
      simp only [h₁, if_true] at hrun
      refine ⟨l + 1, _, by omega, hrun, markStop _ _ _ _, ?_,
        markBorrowFrame idle first.1 first.2 _ hf⟩
      simpa [bussMarkedResult, markConfig, bussMarkFromProbes, h₁] using hcalc
  | false =>
      simp only [h₁, Bool.false_eq_true, if_false] at hrun
      have hz₁ : z₁ = bussBorrowConfig idle first.1 0 true false := by
        change bussBorrowConfig idle first.1 0 true first.2 = _
        rw [h₁]
      have hs₁ := markStep_first w (t + (l + 1)) idle first.1 (by omega)
      dsimp only at hs₁
      rw [← hz₁] at hs₁
      let a := (l + 1) + 1
      have hrp := markRun_add w t (l + 1) 1 hrun (markRun_one w _ hs₁)
      cases hq : w[bussBinaryValue first.1]? with
      | some bit =>
          rw [hq] at hrp
          cases bit
          · refine ⟨a, _, by dsimp [a]; omega, hrp, markStop _ _ _ _, ?_,
              markBorrowFrame idle first.1 first.2 _ hf⟩
            simpa [bussMarkedResult, markConfig, bussMarkFromProbes, h₁, hq] using hcalc
          · refine ⟨a, _, by dsimp [a]; omega, hrp, markStop _ _ _ _, ?_,
              markBorrowFrame idle first.1 first.2 _ hf⟩
            simpa [bussMarkedResult, markConfig, bussMarkFromProbes, h₁, hq] using hcalc
      | none =>
          rw [hq] at hrp
          have hseek := markRun_seek w (t + a) idle first.1
          rw [← hz₁] at hseek
          let v := a + (first.1.length + 1)
          have hv := markRun_add w t a (first.1.length + 1) hrp hseek
          have hsub₂ : bussContinue bussDecrement w (t + v)
              (some (bussBorrowConfig idle first.1 (first.1.length - 1) false true))
                first.1.length = some z₂ := by
            simpa only [List.append_nil] using bussDecrement_run w (t + v) idle first.1 [] true hfirstNonempty
          let u := v + first.1.length
          have hu := markRun_add w t v first.1.length hv (markContinue_borrow true w _ _ hsub₂)
          have hstep₂ := markStep_subExit true w (t + u) idle second.1 second.2
          change bussStep bussMarkedMachine w (t + u) (markBorrowConfig true z₂) =
            some (markConfig (if second.2 then .exit 1 else .probeSecond) z₂) at hstep₂
          have hr₂ := markRun_add w t u 1 hu (markRun_one w _ hstep₂)
          cases h₂ : second.2 with
          | true =>
              simp only [h₂, if_true] at hr₂
              refine ⟨u + 1, _, by dsimp [u, v, a]; omega, hr₂, markStop _ _ _ _, ?_,
                markBorrowFrame idle second.1 second.2 _ hs⟩
              simpa [bussMarkedResult, markConfig, bussMarkFromProbes, h₁, h₂, hq] using hcalc
          | false =>
              simp only [h₂, Bool.false_eq_true, if_false] at hr₂
              have hz₂ : z₂ = bussBorrowConfig idle second.1 0 true false := by
                change bussBorrowConfig idle second.1 0 true second.2 = _
                rw [h₂]
              have ht₂ : second.1.length ≤ t + (u + 1) + 1 := by dsimp [u, v, a]; omega
              have hs₂ := markStep_second w (t + (u + 1)) idle second.1 ht₂
              dsimp only at hs₂
              rw [← hz₂] at hs₂
              have hdone := markRun_add w t (u + 1) 1 hr₂ (markRun_one w _ hs₂)
              refine ⟨(u + 1) + 1, _, by dsimp [u, v, a]; omega, hdone, markStop _ _ _ _, ?_,
                markBorrowFrame idle second.1 second.2 _ hs⟩
              cases hq₂ : w[bussBinaryValue second.1]? <;>
                simpa [bussMarkedResult, markConfig, bussMarkFromProbes, h₁, h₂, hq, hq₂] using hcalc

/-- The marked-symbol result of the two timed predecessor passes. -/
theorem bussMarkedMachine_run (w bits : List Bool) (t : ℕ)
    (idle : HolzerLogtimeConfig bussDecrement) (hb : bits ≠ []) :
    ∃ steps z, steps ≤ 3 * bits.length + 5 ∧
      bussContinue bussMarkedMachine w t (some (bussMarkedEntry idle bits)) steps = some z ∧
      holzerLogtimeAction bussMarkedMachine w (t + steps) z = none ∧
      bussMarkedResult z = Agafonov.Closing.Holzer.markedQuery w (bussBinaryValue bits) := by
  obtain ⟨steps, z, htime, hrun, hstop, hresult, _⟩ := bussMarkedMachine_run_frame w bits t idle hb
  exact ⟨steps, z, htime, hrun, hstop, hresult⟩


end

end Agafonov.Closing.Holzer2
