import Agafonov.MultiheadLanguage.Theorem12MotionFetch
import Agafonov.MultiheadLanguage.Theorem12MotionGuard
import Agafonov.MultiheadLanguage.Theorem12MotionClock

/-!
# Physical duration comparison

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
Claims 13–14 and repaired Lemma 16. A comparison subtracts
the certified duration, remembers the zero bit, and restores
the time counter by adding the same duration. The third head
is not used by either call.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section
/-- Use the first two physical heads for the affine counter. -/
def twelveMotionCompareHeads : Fin 2 ↪ Fin 3 where
  toFun i := ⟨i.val, by have hi := i.isLt; omega⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun u : Fin 3 => u.val) h)
private theorem compare_expand {s : ℕ} (c : Config 2 s) (z : ℕ) :
    twelveExpandConfig twelveMotionCompareHeads (twelveMotionCoordinates 0 0 z) c =
      ⟨c.state,twelveMotionCoordinates (c.pos 0) (c.pos 1) z⟩ := by
  have hp : twelvePlace twelveMotionCompareHeads c.pos (twelveMotionCoordinates 0 0 z) =
      twelveMotionCoordinates (c.pos 0) (c.pos 1) z := by
    funext i
    fin_cases i
    · exact twelve_place_hit twelveMotionCompareHeads c.pos
        (twelveMotionCoordinates 0 0 z) 0
    · exact twelve_place_hit twelveMotionCompareHeads c.pos
        (twelveMotionCoordinates 0 0 z) 1
    · apply twelve_place_miss
      rintro ⟨j,hj⟩
      have he := congrArg Fin.val hj
      change j.val = 2 at he
      have hlt := j.isLt
      omega
  exact congrArg (Config.mk c.state) hp
private theorem compare_bounds (n x z : ℕ) (hx : x ≤ n+1) (hz : z ≤ n+1) :
    ∀ i, twelveMotionCoordinates x 0 z i ≤ n+1 := by
  intro i
  fin_cases i
  · exact hx
  · exact Nat.zero_le _
  · exact hz
private theorem compare_lift_call {s : ℕ} (A : TwoWayMachine Unit 2 s)
    (n z : ℕ) (hz : z ≤ n+1) {c d : Config 2 s}
    (hr : TwelveRoutineHalts A n c d) :
    TwelveRoutineHalts (twelveLiftRoutine twelveMotionCompareHeads A) n
      ⟨c.state,twelveMotionCoordinates (c.pos 0) (c.pos 1) z⟩
      ⟨d.state,twelveMotionCoordinates (d.pos 0) (d.pos 1) z⟩ := by
  let tape := List.replicate n ()
  have htape : tape.length = n := List.length_replicate
  have hr' : TwelveRoutineHalts A tape.length c d := by
    rw [htape]
    exact hr
  have hb : ∀ i, twelveMotionCoordinates 0 0 z i ≤ tape.length+1 := by
    rw [htape]
    exact compare_bounds n 0 z (Nat.zero_le _) hz
  have H := twelve_lift_call twelveMotionCompareHeads A tape
    (twelveMotionCoordinates 0 0 z) hb hr'
  rw [compare_expand c z, compare_expand d z] at H
  exact ⟨H.1,H.2.1,H.2.2⟩
/-- A finite comparison program has a separate entry for each
time high digit. The exit label retains the first call's zero bit
and the restored high digit, not a length-dependent coordinate. -/
structure TwelveMotionCompareProgram (B : ℕ) where
  size : ℕ
  machine : TwoWayMachine Unit 3 size
  entry : Fin (B+1) → Fin size
  high : Fin size → Fin (B+1)
  equal : Fin size → Bool
/-- The unsigned loop clock is restored, the scan head finishes
at zero, and the probe stays in its supplied coordinate. -/
def TwelveMotionCompareCorrect {B : ℕ}
    (P : TwelveMotionCompareProgram B) (E : TwelveAffine) : Prop :=
  TwoWayDeterministic P.machine ∧
  ∀ (n L t : ℕ) (g : Fin (B+1)) (x z : ℕ),
    E.exactAt n L → t ≤ L → L ≤ B*(n+2)+n+1 →
    g.val*(n+2)+x=t → x ≤ n+1 → z ≤ n+1 →
    ∃ d, TwelveRoutineHalts P.machine n
        ⟨P.entry g,twelveMotionCoordinates x 0 z⟩ d ∧
      (P.high d.state).val*(n+2)+d.pos 0=t ∧
      d.pos 0 ≤ n+1 ∧ d.pos 1=0 ∧ d.pos 2=z ∧
      (P.equal d.state=true ↔ t=L)
private inductive CompareSlot
  | subtract
  | restore (equal : Bool)
  deriving DecidableEq, Fintype
private abbrev compareSizes (s : ℕ) : CompareSlot → ℕ := fun _ => s
private def compareRoutines {B : ℕ} (P : TwelveCounterProgram B 1) :
    (j : CompareSlot) → TwoWayMachine Unit 3 (compareSizes P.size j) :=
  fun _ => twelveLiftRoutine twelveMotionCompareHeads P.machine
private def compareEntry {B : ℕ} (P : TwelveCounterProgram B 1)
    (g : Fin (B+1)) : TwelveCallLabel (compareSizes P.size) :=
  ⟨.subtract,P.entry false g false⟩
private def compareContinuation {B : ℕ} (P : TwelveCounterProgram B 1) :
    TwelveCallLabel (compareSizes P.size) →
      Option (TwelveCallLabel (compareSizes P.size))
  | ⟨.subtract,j⟩ =>
      some ⟨.restore (P.zeroTest j),P.entry true (P.high j) (P.negative j)⟩
  | ⟨.restore _,_⟩ => none
private def compareAnswer {s : ℕ} :
    TwelveCallLabel (compareSizes s) → Bool := fun _ => true
private def compareMachine {B : ℕ} (P : TwelveCounterProgram B 1) :
    TwoWayMachine Unit 3 (Fintype.card (TwelveCallLabel (compareSizes P.size))) :=
  twelveCallMachine (compareRoutines P) (compareEntry P 0)
    (compareContinuation P) compareAnswer
private def compareProgram {B : ℕ} (P : TwelveCounterProgram B 1) :
    TwelveMotionCompareProgram B where
  size := Fintype.card (TwelveCallLabel (compareSizes P.size))
  machine := compareMachine P
  entry := fun g => Fintype.equivFin _ (compareEntry P g)
  high := fun j => P.high ((Fintype.equivFin
    (TwelveCallLabel (compareSizes P.size))).symm j).2
  equal := fun j => match ((Fintype.equivFin
    (TwelveCallLabel (compareSizes P.size))).symm j).1 with
    | .subtract => false
    | .restore b => b
private theorem compare_exit_high {B : ℕ} (P : TwelveCounterProgram B 1)
    (j : CompareSlot) (c : Config 3 P.size) :
    (compareProgram P).high (twelveCallConfig (sz:=compareSizes P.size) j c).state =
      P.high c.state := by
  change P.high ((Fintype.equivFin (TwelveCallLabel (compareSizes P.size))).symm
    (Fintype.equivFin (TwelveCallLabel (compareSizes P.size)) ⟨j,c.state⟩)).2 = _
  rw [Equiv.symm_apply_apply]
private theorem compare_exit_equal {B : ℕ} (P : TwelveCounterProgram B 1)
    (b : Bool) (c : Config 3 P.size) :
    (compareProgram P).equal
      (twelveCallConfig (sz:=compareSizes P.size) (CompareSlot.restore b) c).state = b := by
  change (match ((Fintype.equivFin (TwelveCallLabel (compareSizes P.size))).symm
    (Fintype.equivFin (TwelveCallLabel (compareSizes P.size))
      ⟨CompareSlot.restore b,c.state⟩)).1 with
    | CompareSlot.subtract => false
    | CompareSlot.restore u => u) = b
  rw [Equiv.symm_apply_apply]
/-- Theorem 12: one finite call graph performs the comparison for
every admissible length and entry high digit. The subtraction's
zero bit is stored in the restore tag before any restoring step.
Neither the high digit nor that bit is reconstructed from a
separately supplied length at the exit. -/
theorem twelveMotion_compare_exists (E : TwelveAffine) (B : ℕ) :
    ∃ P : TwelveMotionCompareProgram B, TwelveMotionCompareCorrect P E := by
  obtain ⟨P,hP⟩ := twelveAffineCounter_holds E B
  let R := compareRoutines P
  let entry := compareEntry P 0
  let cont := compareContinuation P
  let answer := compareAnswer (s:=P.size)
  have hdet (j : CompareSlot) : TwoWayDeterministic (R j) :=
    twelve_lift_routine_det twelveMotionCompareHeads P.machine hP.1
  refine ⟨compareProgram P,twelve_call_det R hdet entry cont answer,?_⟩
  intro n L t g x z hE ht hL htime hx hz
  have hv : twelveCounterValue n g.val x false = (t : ℤ) := by
    change ((g.val*(n+2)+x : ℕ) : ℤ) = (t : ℤ)
    exact_mod_cast htime
  obtain ⟨c,d,hc,hzero,hcs,hd,hvalue,hds⟩ :=
    twelve_compare_calls P E hP n L t hE ht hL g false x hx hv
  have hcpos : c.pos 1 = 0 := hcs 1 (by decide)
  have hdpos : d.pos 1 = 0 := hds 1 (by decide)
  let a : Config 3 P.size := ⟨P.entry false g false,twelveMotionCoordinates x 0 z⟩
  let c' : Config 3 P.size := ⟨c.state,twelveMotionCoordinates (c.pos 0) 0 z⟩
  let b : Config 3 P.size :=
    ⟨P.entry true (P.high c.state) (P.negative c.state),
      twelveMotionCoordinates (c.pos 0) 0 z⟩
  let d' : Config 3 P.size := ⟨d.state,twelveMotionCoordinates (d.pos 0) 0 z⟩
  let j := CompareSlot.restore (P.zeroTest c.state)
  have hc' : TwelveRoutineHalts (R .subtract) n a c' := by
    have H := compare_lift_call P.machine n z hz hc
    rw [hcpos] at H
    exact H
  have hd' : TwelveRoutineHalts (R j) n b d' := by
    have H := compare_lift_call P.machine n z hz hd
    rw [hdpos] at H
    exact H
  have hcb := twelveMotion_routine_bound (R .subtract) n
    (c:=a) (d:=c') (compare_bounds n x z hx hz) hc'
  have hdb := twelveMotion_routine_bound (R j) n (c:=b) (d:=d')
    (show ∀ i, b.pos i ≤ n+1 from hcb) hd'
  have hs : TwoWayStep false (compareMachine P) (List.replicate n ())
      (twelveCallConfig (sz:=compareSizes P.size) CompareSlot.subtract c')
      (twelveCallConfig (sz:=compareSizes P.size) j b) :=
    twelve_call_return R entry cont answer n CompareSlot.subtract c' hcb
      hc'.2.1 ⟨j,b.state⟩ rfl
  have hr := (twelve_call_reach R entry cont answer (List.replicate n ())
    CompareSlot.subtract hc'.1).tail hs
  have hreach := hr.trans (twelve_call_reach R entry cont answer (List.replicate n ()) j hd'.1)
  have hterm := twelveMotion_call_terminal R entry cont answer (List.replicate n ())
    j d' hd'.2.1 rfl
  let out := twelveCallConfig (sz:=compareSizes P.size) j d'
  refine ⟨out,⟨hreach,hterm,rfl⟩,?_,hdb 0,rfl,rfl,?_⟩
  · change ((compareProgram P).high
      (twelveCallConfig (sz:=compareSizes P.size) j d').state).val *
        (n+2) + d.pos 0 = t
    rw [compare_exit_high]
    exact twelveMotion_counter_magnitude n (P.high d.state).val (d.pos 0) t
      (P.negative d.state) hvalue
  · change (compareProgram P).equal
      (twelveCallConfig (sz:=compareSizes P.size) (CompareSlot.restore (P.zeroTest c.state)) d').state =
        true ↔ t=L
    rw [compare_exit_equal]
    exact hzero


/-! ### Composition of annotated finite call graphs -/

structure TwelveMotionGraph (h : ℕ) (S : Type) [Fintype S] where
  size : S → ℕ
  routine : (j : S) → TwoWayMachine Unit 3 (size j)
  entry : TwelveCallLabel size
  next : TwelveCallLabel size → Option (TwelveCallLabel size)
  instruction : (j : S) → Fin (size j) → TwelveMotionInstruction h

namespace TwelveMotionGraph

variable {h : ℕ} {S : Type} [Fintype S]
/-- Finite cardinality of the disjoint union of all routine controls. -/
abbrev states (G : TwelveMotionGraph h S) := Fintype.card (TwelveCallLabel G.size)
/-- Compile the routine graph to one marker-only three-head machine. -/
def machine (G : TwelveMotionGraph h S) : TwoWayMachine Unit 3 G.states :=
  twelveCallMachine G.routine G.entry G.next (fun _ => true)
/-- Decode the instruction attached to the current routine state. -/
def instr (G : TwelveMotionGraph h S) : Fin G.states → TwelveMotionInstruction h :=
  fun j => let z := (Fintype.equivFin (TwelveCallLabel G.size)).symm j
    G.instruction z.1 z.2
/-- Encode a call label and the three physical coordinates. -/
def atLabel (G : TwelveMotionGraph h S) (j : TwelveCallLabel G.size)
    (v : Fin 3 → ℕ) : Config 3 G.states :=
  twelveCallConfig j.1 ⟨j.2,v⟩
/-- Embed a local configuration into the call graph. -/
abbrev pack (G : TwelveMotionGraph h S) (j : S)
    (c : Config 3 (G.size j)) : Config 3 G.states :=
  G.atLabel ⟨j,c.state⟩ c.pos
private theorem instruction_at (G : TwelveMotionGraph h S) (j : S)
    (c : Config 3 (G.size j)) :
    G.instr (G.pack j c).state = G.instruction j c.state := by
  change G.instruction
    ((Fintype.equivFin (TwelveCallLabel G.size)).symm
      (Fintype.equivFin (TwelveCallLabel G.size) ⟨j,c.state⟩)).1
    ((Fintype.equivFin (TwelveCallLabel G.size)).symm
      (Fintype.equivFin (TwelveCallLabel G.size) ⟨j,c.state⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- Theorem 12: deterministic routines and dispatch give a deterministic call graph. -/
theorem det (G : TwelveMotionGraph h S)
    (hd : ∀ j, TwoWayDeterministic (G.routine j)) :
    TwoWayDeterministic G.machine :=
  twelve_call_det G.routine hd G.entry G.next (fun _ => true)

/-- A real event path whose relevant-event subsequence is the prescribed list. -/
def Trace {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (c d : Config 3 G.states) (xs : List (TwelveReadEvent α h)) : Prop :=
  ∃ es, TwelveEventPath G.machine w G.instr c es d ∧ es.filter twelveEventRelevant = xs

/-- Theorem 12: a zero-step path emits no events. -/
theorem trace_nil {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (c : Config 3 G.states) : G.Trace w c c [] :=
  ⟨[], .nil _, rfl⟩

/-- Theorem 12: concatenate event paths and their relevant subsequences. -/
theorem trace_append {α : Type} {G : TwelveMotionGraph h S} {w : List α}
    {c d e : Config 3 G.states} {xs ys : List (TwelveReadEvent α h)}
    (hp : G.Trace w c d xs) (hq : G.Trace w d e ys) :
    G.Trace w c e (xs ++ ys) := by
  obtain ⟨es,he,hes⟩ := hp
  obtain ⟨fs,hf,hfs⟩ := hq
  refine ⟨es++fs,twelveMotion_path_append G.machine w G.instr he hf,?_⟩
  rw [List.filter_append,hes,hfs]

/-- Theorem 12: lift a local run of idle instructions into the call graph. -/
theorem local_idle {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (j : S) {c d : Config 3 (G.size j)}
    (hi : ∀ u, G.instruction j u = .idle)
    (hr : Relation.ReflTransGen (TwoWayStep false (G.routine j)
      (List.replicate w.length ())) c d) :
    G.Trace w (G.pack j c) (G.pack j d) [] := by
  have hlabel (u : Fin (G.size j)) :
      G.instr (Fintype.equivFin (TwelveCallLabel G.size) ⟨j,u⟩) = .idle := by
    change G.instr (G.pack j ⟨u,fun _ => 0⟩).state = .idle
    exact (instruction_at G j ⟨u,fun _ => 0⟩).trans (hi u)
  exact twelveMotion_call_idle G.routine G.entry G.next (fun _ => true)
    w G.instr j hlabel hr (TwelveEventPath.nil (G.pack j c))

/-- Theorem 12: lift a local event path without changing its recorded events. -/
theorem local_event {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (j : S) {c d : Config 3 (G.size j)}
    {es : List (TwelveReadEvent α h)}
    (hr : TwelveEventPath (G.routine j) w (G.instruction j) c es d) :
    G.Trace w (G.pack j c) (G.pack j d) (es.filter twelveEventRelevant) := by
  have hlabel (u : Fin (G.size j)) :
      G.instr (Fintype.equivFin (TwelveCallLabel G.size) ⟨j,u⟩) =
        G.instruction j u := by
    change G.instr (G.pack j ⟨u,fun _ => 0⟩).state = _
    exact instruction_at G j _
  exact ⟨es,twelveMotion_call_path G.routine G.entry G.next (fun _ => true)
    w G.instr j (G.instruction j) hlabel hr,rfl⟩

/-- Theorem 12: return to the next routine without recording a relevant event. -/
theorem dispatch_idle {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (j : S) (c : Config 3 (G.size j)) (z : TwelveCallLabel G.size)
    (hb : ∀ i,c.pos i ≤ w.length+1)
    (ht : TwoWayTerminal false (G.routine j) (List.replicate w.length ()) c)
    (hn : G.next ⟨j,c.state⟩ = some z)
    (hi : G.instruction j c.state = .idle) :
    G.Trace w (G.pack j c) (G.atLabel z c.pos) [] := by
  have hs := twelve_call_return G.routine G.entry G.next (fun _ => true)
    w.length j c hb ht z hn
  have hil : G.instr (G.pack j c).state = .idle :=
    (instruction_at G j c).trans hi
  exact twelveMotion_path_idle G.machine w G.instr
    (TwelveEventPath.nil (G.pack j c)) hs hil

private theorem dispatch_advance {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (j : S) (c : Config 3 (G.size j)) (z : TwelveCallLabel G.size)
    (hb : ∀ i,c.pos i ≤ w.length+1)
    (ht : TwoWayTerminal false (G.routine j) (List.replicate w.length ()) c)
    (hn : G.next ⟨j,c.state⟩ = some z)
    (hi : G.instruction j c.state = .advance) :
    G.Trace w (G.pack j c) (G.atLabel z c.pos) [.advance] := by
  have hs := twelve_call_return G.routine G.entry G.next (fun _ => true)
    w.length j c hb ht z hn
  have hil : G.instr (G.pack j c).state = .advance :=
    (instruction_at G j c).trans hi
  exact twelveMotion_path_advance G.machine w G.instr
    (TwelveEventPath.nil (G.pack j c)) hs hil

/-- Theorem 12: a terminal local call with no successor is globally terminal. -/
theorem terminal {α : Type} (G : TwelveMotionGraph h S) (w : List α)
    (j : S) (c : Config 3 (G.size j))
    (ht : TwoWayTerminal false (G.routine j) (List.replicate w.length ()) c)
    (hn : G.next ⟨j,c.state⟩ = none) :
    TwoWayTerminal false G.machine (List.replicate w.length ()) (G.pack j c) :=
  twelveMotion_call_terminal G.routine G.entry G.next (fun _ => true)
    (List.replicate w.length ()) j c ht hn

end TwelveMotionGraph

/-- Theorem 12: the constant return routine has no physical step. -/
theorem twelveMotion_constant_terminal (w : List Unit) (c : Config 3 1) :
    TwoWayTerminal false (twoWayConstant Unit 3 true) w c := by
  rintro _ ⟨_,a,ha,_,_,_⟩
  change a ∈ (∅ : Finset (TwoWayAction 1 3)) at ha
  exact (Finset.notMem_empty _ ha).elim

/-- The three heads at their common left marker. -/
abbrev twelveMotionZeroPositions : Fin 3 → ℕ := fun _ => 0

private theorem coordinates_zero : twelveMotionCoordinates 0 0 0 = twelveMotionZeroPositions := by
  funext i
  fin_cases i <;> rfl
private theorem coords_eq {s : ℕ} (c : Config 3 s) (x y z : ℕ)
    (hx : c.pos 0 = x) (hy : c.pos 1 = y) (hz : c.pos 2 = z) :
    c.pos = twelveMotionCoordinates x y z := by
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-! ### Rewind all physical heads -/

private def rewindTick (_ : Unit) (v : Fin 3 → TwoWaySymbol Unit) :
    Option (Unit × (Fin 3 → TwoWayDir)) := by
  classical
  exact if ∀ i, v i = .left then none
    else some ((),fun i => if v i = .left then .stay else .left)

private def rewindMachine : TwoWayMachine Unit 3 (Fintype.card Unit) :=
  twelveRoutineMachine () (fun _ => true) rewindTick

private theorem rewind_det : TwoWayDeterministic rewindMachine :=
  twelveRoutineMachine_det _ _ _

private theorem rewind_terminal (n : ℕ) :
    TwoWayTerminal false rewindMachine (List.replicate n ())
      (twelveRoutineConfig () twelveMotionZeroPositions) := by
  classical
  intro d hs
  obtain ⟨_,a,ha,_,_,_⟩ := hs
  change a ∈ (match rewindTick
      ((Fintype.equivFin Unit).symm (Fintype.equivFin Unit ()))
      (fun i => twoWayLetter (List.replicate n ()) (twelveMotionZeroPositions i)) with
    | none => (∅ : Finset (TwoWayAction (Fintype.card Unit) 3))
    | some (j,m) => {(Fintype.equivFin Unit j,m)}) at ha
  rw [Equiv.symm_apply_apply] at ha
  have hz : rewindTick () (fun i => twoWayLetter (List.replicate n ()) (twelveMotionZeroPositions i)) = none := by
    unfold rewindTick
    exact if_pos (fun _ => rfl)
  rw [hz] at ha
  exact (Finset.notMem_empty _ ha).elim

private theorem rewind_reach (n m : ℕ) (v : Fin 3 → ℕ)
    (hb : ∀ i,v i ≤ n+1) (hm : ∀ i,v i ≤ m) :
    Relation.ReflTransGen (TwoWayStep false rewindMachine (List.replicate n ()))
      (twelveRoutineConfig () v) (twelveRoutineConfig () twelveMotionZeroPositions) := by
  classical
  induction m generalizing v with
  | zero =>
      have he : v = twelveMotionZeroPositions := funext (fun i => Nat.eq_zero_of_le_zero (hm i))
      subst v
      exact Relation.ReflTransGen.refl
  | succ m ih =>
      by_cases hz : ∀ i,v i=0
      · have he : v = twelveMotionZeroPositions := funext hz
        subst v
        exact Relation.ReflTransGen.refl
      · let r : Fin 3 → ℕ := fun i => v i-1
        let mv : Fin 3 → TwoWayDir :=
          fun i => if twoWayLetter (List.replicate n ()) (v i) = .left then .stay else .left
        have hr (i : Fin 3) : r i ≤ n+1 := (Nat.sub_le _ _).trans (hb i)
        have hmr (i : Fin 3) : r i ≤ m := by
          change v i-1 ≤ m
          have h := hm i
          omega
        have hnot : ¬ ∀ i, twoWayLetter (List.replicate n ()) (v i) = .left :=
          fun h => hz (fun i => (twelveUnaryLetter_left_iff n (v i)).mp (h i))
        have ht : rewindTick () (fun i => twoWayLetter (List.replicate n ()) (v i)) =
            some ((),mv) := by
          unfold rewindTick
          rw [if_neg hnot]
        have hmove (i : Fin 3) : TwoWayMoveAt (mv i) (v i) (r i) := by
          by_cases h : v i = 0
          · have hl := (twelveUnaryLetter_left_iff n (v i)).mpr h
            change TwoWayMoveAt
              (if twoWayLetter (List.replicate n ()) (v i) = .left then .stay else .left)
              (v i) (v i-1)
            rw [if_pos hl,h]; rfl
          · have hl : twoWayLetter (List.replicate n ()) (v i) ≠ .left :=
              fun e => h ((twelveUnaryLetter_left_iff n (v i)).mp e)
            change TwoWayMoveAt
              (if twoWayLetter (List.replicate n ()) (v i) = .left then .stay else .left)
              (v i) (v i-1)
            rw [if_neg hl]
            change v i = v i-1+1
            omega
        have hs := twelveRoutineMachine_step () (fun _ => true) rewindTick
          n () () v r mv hb hr ht hmove
        exact Relation.ReflTransGen.head hs (ih r hr hmr)
private theorem rewind_call (n : ℕ) (v : Fin 3 → ℕ) (hb : ∀ i,v i ≤ n+1) :
    TwelveRoutineHalts rewindMachine n ⟨rewindMachine.start,v⟩
      (twelveRoutineConfig () twelveMotionZeroPositions) := by
  refine ⟨rewind_reach n (n+1) v hb hb,rewind_terminal n,?_⟩
  rfl

/-! ### One finite phase controller -/

private inductive PhaseSlot (B h : ℕ)
  | compare
  | fetch (g : Fin (B+1)) (i : Fin h)
  | advance (g : Fin (B+1))
  | increment
  | rewind
  deriving DecidableEq, Fintype

private abbrev phaseSizes {B h : ℕ} (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h) : PhaseSlot B h → ℕ
  | .compare => C.size
  | .fetch g i => (F g i).size
  | .advance _ => 1
  | .increment => (twelveUnitCounter B).size
  | .rewind => Fintype.card Unit

private def phaseReadLabel {B h : ℕ} (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (g : Fin (B+1)) (j : ℕ) : TwelveCallLabel (phaseSizes C F) :=
  if hj : j<h then ⟨.fetch g ⟨j,hj⟩,(F g ⟨j,hj⟩).machine.start⟩
  else ⟨.advance g,⟨0,by exact Nat.zero_lt_one⟩⟩

private def phaseGraph {B h : ℕ} (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h) :
    TwelveMotionGraph h (PhaseSlot B h) where
  size := phaseSizes C F
  routine
    | .compare => C.machine
    | .fetch g i => (F g i).machine
    | .advance _ => twoWayConstant Unit 3 true
    | .increment => twelveMotionIncrementMachine B
    | .rewind => rewindMachine
  entry := ⟨.compare,C.entry 0⟩
  next
    | ⟨.compare,j⟩ =>
        if C.equal j then some ⟨.rewind,rewindMachine.start⟩
        else some (phaseReadLabel C F (C.high j) 0)
    | ⟨.fetch g i,_⟩ => some (phaseReadLabel C F g (i.val+1))
    | ⟨.advance g,_⟩ => some ⟨.increment,(twelveUnitCounter B).entry true g false⟩
    | ⟨.increment,j⟩ => some ⟨.compare,C.entry ((twelveUnitCounter B).high j)⟩
    | ⟨.rewind,_⟩ => none
  instruction
    | .fetch g i => (F g i).instruction
    | .advance _ => fun _ => .advance
    | .compare => fun _ => .idle
    | .increment => fun _ => .idle
    | .rewind => fun _ => .idle

private theorem phaseGraph_det {B h : ℕ} (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (hc : TwoWayDeterministic C.machine)
    (hf : ∀ g i, TwoWayDeterministic (F g i).machine) :
    TwoWayDeterministic (phaseGraph C F).machine := by
  apply TwelveMotionGraph.det
  intro j
  cases j with
  | compare => exact hc
  | fetch g i => exact hf g i
  | advance _g => exact twoWayConstant_deterministic Unit 3 true
  | increment =>
      exact twelve_lift_routine_det twelveMotionTimeHead (twelveUnitCounter B).machine
        (twelveUnitCounter_correct B).1
  | rewind => exact rewind_det

private def phaseFetchEvents {α : Type} {h q : ℕ} (w : List α)
    (p : TwelvePhaseCode h q) (t : ℕ) : List (TwelveReadEvent α h) :=
  List.ofFn (fun i : Fin h => .fetch i
    (twoWayLetter w (twelvePhaseAddress p w.length t i)))

private theorem phase_fetch_chain {α : Type} {B h q : ℕ}
    (A : Machine α h q) (a : α) (w : List α) (p : TwelvePhaseCode h q)
    (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (hF : ∀ g i, TwelveMotionFetchIdleCorrect (F g i) p i g.val)
    (hp : TwelvePhaseRealizes A a w.length p)
    (t : ℕ) (ht : t ≤ p.duration.value w.length)
    (g : Fin (B+1)) (x z : ℕ) (hx : x ≤ w.length+1) (hz : z ≤ w.length+1)
    (htime : g.val*(w.length+2)+x=t) :
    let G := phaseGraph C F
    ∀ j ≤ h, ∃ v, v ≤ w.length+1 ∧
      G.Trace w (G.atLabel (phaseReadLabel C F g 0) (twelveMotionCoordinates x 0 z))
        (G.atLabel (phaseReadLabel C F g j) (twelveMotionCoordinates x 0 v))
        ((phaseFetchEvents w p t).take j) := by
  let G := phaseGraph C F
  change ∀ j : ℕ, j ≤ h → ∃ v, v ≤ w.length+1 ∧
    G.Trace w (G.atLabel (phaseReadLabel C F g 0) (twelveMotionCoordinates x 0 z))
      (G.atLabel (phaseReadLabel C F g j) (twelveMotionCoordinates x 0 v))
      ((phaseFetchEvents w p t).take j)
  intro j
  induction j with
  | zero =>
      intro _
      exact ⟨z,hz,G.trace_nil w _⟩
  | succ j ih =>
      intro hj
      have hjlt : j<h := by omega
      obtain ⟨v,hv,hprefix⟩ := ih (by omega)
      let i : Fin h := ⟨j,hjlt⟩
      let addr := twelvePhaseAddress p w.length t i
      have haddr : addr ≤ w.length+1 :=
        (twelve_phase_address_bound A a w.length p hp t ht i).2
      have hread : phaseReadLabel C F g j =
          ⟨PhaseSlot.fetch g i,(F g i).machine.start⟩ := by
        unfold phaseReadLabel
        rw [dif_pos hjlt]
      obtain ⟨es,c,hpath,hterm,hpos,he,hide⟩ :=
        (hF g i).2 α w t x 0 v hx (Nat.zero_le _) hv htime
          (hp.2.2.2.2.2.1 i) haddr
      have hl := G.local_event w (PhaseSlot.fetch g i) hpath
      rw [he] at hl
      have hb : ∀ k,c.pos k ≤ w.length+1 := by
        rw [hpos]
        exact compare_bounds w.length x addr hx haddr
      have hnext : G.next ⟨PhaseSlot.fetch g i,c.state⟩ =
          some (phaseReadLabel C F g (j+1)) := rfl
      have hret := G.dispatch_idle w (PhaseSlot.fetch g i) c
        (phaseReadLabel C F g (j+1)) hb hterm hnext hide
      have hlocal : G.Trace w
          (G.atLabel (phaseReadLabel C F g j) (twelveMotionCoordinates x 0 v))
          (G.pack (PhaseSlot.fetch g i) c) [.fetch i (twoWayLetter w addr)] := by
        rw [hread]
        exact hl
      have hreturn : G.Trace w (G.pack (PhaseSlot.fetch g i) c)
          (G.atLabel (phaseReadLabel C F g (j+1)) (twelveMotionCoordinates x 0 addr)) [] := by
        rw [← hpos]
        exact hret
      have Hall := TwelveMotionGraph.trace_append (TwelveMotionGraph.trace_append hprefix hlocal) hreturn
      rw [List.append_nil] at Hall
      have hlen : j < (phaseFetchEvents w p t).length := by
        simpa only [phaseFetchEvents,List.length_ofFn] using hjlt
      have hget : (phaseFetchEvents w p t)[j]'hlen =
          TwelveReadEvent.fetch i (twoWayLetter w addr) := by
        let f : Fin h → TwelveReadEvent α h := fun k =>
          .fetch k (twoWayLetter w (twelvePhaseAddress p w.length t k))
        change (List.ofFn f)[j]'hlen = f i
        exact List.getElem_ofFn (f := f) hlen
      refine ⟨addr,haddr,?_⟩
      rw [List.take_succ_eq_append_getElem hlen,hget]
      exact Hall

private theorem phase_read_all {α : Type} {B h q : ℕ}
    (A : Machine α h q) (a : α) (w : List α) (p : TwelvePhaseCode h q)
    (C : TwelveMotionCompareProgram B)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (hF : ∀ g i, TwelveMotionFetchIdleCorrect (F g i) p i g.val)
    (hp : TwelvePhaseRealizes A a w.length p)
    (t : ℕ) (ht : t ≤ p.duration.value w.length)
    (g : Fin (B+1)) (x z : ℕ) (hx : x ≤ w.length+1) (hz : z ≤ w.length+1)
    (htime : g.val*(w.length+2)+x=t) :
    let G := phaseGraph C F
    ∃ v, v ≤ w.length+1 ∧
      G.Trace w (G.atLabel (phaseReadLabel C F g 0) (twelveMotionCoordinates x 0 z))
        (G.atLabel ⟨.advance g,⟨0,by exact Nat.zero_lt_one⟩⟩ (twelveMotionCoordinates x 0 v))
        (phaseFetchEvents w p t) := by
  let G := phaseGraph C F
  obtain ⟨v,hv,H⟩ := phase_fetch_chain A a w p C F hF hp t ht g x z hx hz htime h le_rfl
  have hlabel : phaseReadLabel C F g h =
      ⟨PhaseSlot.advance g,⟨0,by exact Nat.zero_lt_one⟩⟩ := by
    unfold phaseReadLabel
    rw [dif_neg (Nat.lt_irrefl h)]
  have htake : (phaseFetchEvents w p t).take h = phaseFetchEvents w p t := by
    apply List.take_of_length_le
    rw [phaseFetchEvents,List.length_ofFn]
  rw [hlabel,htake] at H
  exact ⟨v,hv,H⟩

private theorem phase_tick {α : Type} {B h q : ℕ}
    (A : Machine α h q) (a : α) (w : List α) (p : TwelvePhaseCode h q)
    (C : TwelveMotionCompareProgram B) (hC : TwelveMotionCompareCorrect C p.duration)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (hF : ∀ g i, TwelveMotionFetchIdleCorrect (F g i) p i g.val)
    (hp : TwelvePhaseRealizes A a w.length p)
    (hcap : p.duration.value w.length ≤ B*(w.length+2)+w.length+1)
    (t : ℕ) (ht : t < p.duration.value w.length)
    (g : Fin (B+1)) (x z : ℕ) (hx : x ≤ w.length+1) (hz : z ≤ w.length+1)
    (htime : g.val*(w.length+2)+x=t) :
    let G := phaseGraph C F
    ∃ (g' : Fin (B+1)) (x' z' : ℕ), x' ≤ w.length+1 ∧ z' ≤ w.length+1 ∧
      g'.val*(w.length+2)+x'=t+1 ∧
      G.Trace w (G.atLabel ⟨.compare,C.entry g⟩ (twelveMotionCoordinates x 0 z))
        (G.atLabel ⟨.compare,C.entry g'⟩ (twelveMotionCoordinates x' 0 z'))
        (twelveStepEvents w p t) := by
  let G := phaseGraph C F
  let n := w.length
  let L := p.duration.value n
  obtain ⟨c,hc,hclock,hcx,hcy,hcz,hequal⟩ :=
    hC.2 n L t g x z hp.2.1 ht.le hcap htime hx hz
  have hcpos : c.pos = twelveMotionCoordinates (c.pos 0) 0 z :=
    coords_eq c _ _ _ rfl hcy hcz
  have hbit : ¬ C.equal c.state = true :=
    fun hb => (ne_of_lt ht) (hequal.mp hb)
  have hcBound : ∀ i,c.pos i ≤ n+1 := by
    rw [hcpos]
    exact compare_bounds n _ z hcx hz
  have hcomp := G.local_idle w PhaseSlot.compare (fun _ => rfl) hc.1
  have hdispatch : G.next ⟨.compare,c.state⟩ =
      some (phaseReadLabel C F (C.high c.state) 0) := by
    change (if C.equal c.state then some ⟨PhaseSlot.rewind,rewindMachine.start⟩
      else some (phaseReadLabel C F (C.high c.state) 0)) = _
    rw [if_neg hbit]
  have hd := G.dispatch_idle w PhaseSlot.compare c
    (phaseReadLabel C F (C.high c.state) 0) hcBound hc.2.1 hdispatch rfl
  have hd' : G.Trace w (G.pack PhaseSlot.compare c)
      (G.atLabel (phaseReadLabel C F (C.high c.state) 0)
        (twelveMotionCoordinates (c.pos 0) 0 z)) [] := by
    rw [← hcpos]
    exact hd
  obtain ⟨v,hv,hreads⟩ := phase_read_all A a w p C F hF hp t ht.le
    (C.high c.state) (c.pos 0) z hcx hz hclock
  let ac : Config 3 (G.size (.advance (C.high c.state))) :=
    ⟨⟨0,by exact Nat.zero_lt_one⟩,twelveMotionCoordinates (c.pos 0) 0 v⟩
  let target : TwelveCallLabel G.size :=
    ⟨.increment,(twelveUnitCounter B).entry true (C.high c.state) false⟩
  have hadv := G.dispatch_advance w (.advance (C.high c.state)) ac target
    (compare_bounds n _ v hcx hv)
    (twelveMotion_constant_terminal (List.replicate n ()) ac) rfl rfl
  have hnextCap : t+1 ≤ B*(n+2)+n+1 :=
    (Nat.succ_le_of_lt ht).trans hcap
  obtain ⟨_,d,hdone,hnew,hdx,hdy,hdz⟩ :=
    twelveMotion_increment B n t (C.high c.state) (c.pos 0) 0 v
      hcx (Nat.zero_le _) hv hclock hnextCap
  have hinc := G.local_idle w PhaseSlot.increment (fun _ => rfl) hdone.1
  have hdpos : d.pos = twelveMotionCoordinates (d.pos 0) 0 v :=
    coords_eq d _ _ _ rfl hdy hdz
  have hdb : ∀ i,d.pos i ≤ n+1 := by
    rw [hdpos]
    exact compare_bounds n _ v hdx hv
  have hret := G.dispatch_idle w PhaseSlot.increment d
    ⟨.compare,C.entry ((twelveUnitCounter B).high d.state)⟩ hdb hdone.2.1 rfl rfl
  have hret' : G.Trace w (G.pack PhaseSlot.increment d)
      (G.atLabel ⟨.compare,C.entry ((twelveUnitCounter B).high d.state)⟩
        (twelveMotionCoordinates (d.pos 0) 0 v)) [] := by
    rw [← hdpos]
    exact hret
  have H := TwelveMotionGraph.trace_append (TwelveMotionGraph.trace_append hcomp hd') hreads
  have H' := TwelveMotionGraph.trace_append
    (TwelveMotionGraph.trace_append (TwelveMotionGraph.trace_append H hadv) hinc) hret'
  refine ⟨(twelveUnitCounter B).high d.state,d.pos 0,v,hdx,hv,hnew,?_⟩
  change G.Trace w _ _ (phaseFetchEvents w p t ++ [.advance])
  simpa only [List.nil_append,List.append_nil] using H'

private theorem phase_loop {α : Type} {B h q : ℕ}
    (A : Machine α h q) (a : α) (w : List α) (p : TwelvePhaseCode h q)
    (C : TwelveMotionCompareProgram B) (hC : TwelveMotionCompareCorrect C p.duration)
    (F : Fin (B+1) → Fin h → TwelveMotionFetchProgram h)
    (hF : ∀ g i, TwelveMotionFetchIdleCorrect (F g i) p i g.val)
    (hp : TwelvePhaseRealizes A a w.length p)
    (hcap : p.duration.value w.length ≤ B*(w.length+2)+w.length+1) :
    let G := phaseGraph C F
    ∀ t ≤ p.duration.value w.length,
      ∃ (g : Fin (B+1)) (x z : ℕ), x ≤ w.length+1 ∧ z ≤ w.length+1 ∧
        g.val*(w.length+2)+x=t ∧
        G.Trace w (twoWayInitial G.machine)
          (G.atLabel ⟨.compare,C.entry g⟩ (twelveMotionCoordinates x 0 z))
          (twelvePhaseEvents w p t) := by
  let G := phaseGraph C F
  change ∀ t : ℕ, t ≤ p.duration.value w.length →
    ∃ (g : Fin (B+1)) (x z : ℕ), x ≤ w.length+1 ∧ z ≤ w.length+1 ∧
      g.val*(w.length+2)+x=t ∧
      G.Trace w (twoWayInitial G.machine)
        (G.atLabel ⟨.compare,C.entry g⟩ (twelveMotionCoordinates x 0 z))
        (twelvePhaseEvents w p t)
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨0,0,0,Nat.zero_le _,Nat.zero_le _,by simp,?_⟩
      have hi : twoWayInitial G.machine =
          G.atLabel ⟨.compare,C.entry 0⟩ (twelveMotionCoordinates 0 0 0) := by
        change G.atLabel ⟨.compare,C.entry 0⟩ twelveMotionZeroPositions = _
        exact congrArg (G.atLabel ⟨.compare,C.entry 0⟩) coordinates_zero.symm
      rw [hi]
      exact G.trace_nil w _
  | succ t ih =>
      intro ht
      obtain ⟨g,x,z,hx,hz,hclock,H⟩ := ih (by omega)
      obtain ⟨g',x',z',hx',hz',hclock',H'⟩ :=
        phase_tick A a w p C hC F hF hp hcap t (by omega) g x z hx hz hclock
      exact ⟨g',x',z',hx',hz',hclock',TwelveMotionGraph.trace_append H H'⟩

/-- Theorem 12, a complete phase returns all physical heads to the
left marker and records precisely its prescribed relevant events.
The last state is idle, allowing an event-free outer return. -/
def TwelveMotionPhaseCorrect {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) (B : ℕ) (p : TwelvePhaseCode h q)
    (P : TwelveMotionFetchProgram h) : Prop :=
  TwoWayDeterministic P.machine ∧
  ∀ w : List α, TwelvePhaseRealizes A a w.length p →
    p.duration.value w.length ≤ B*(w.length+2)+w.length+1 →
    ∃ es c,
      TwelveEventPath P.machine w P.instruction (twoWayInitial P.machine) es c ∧
      TwoWayTerminal false P.machine (List.replicate w.length ()) c ∧
      (∀ i,c.pos i=0) ∧
      es.filter twelveEventRelevant = twelvePhaseEvents w p (p.duration.value w.length) ∧
      P.instruction c.state = .idle

/-- The finite call graph performs exactly L iterations; comparison
at the endpoint branches to an idle rewind without reading at L. -/
theorem twelveMotion_phase_exists {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) (B : ℕ) (p : TwelvePhaseCode h q) :
    ∃ P : TwelveMotionFetchProgram h, TwelveMotionPhaseCorrect A a B p P := by
  classical
  obtain ⟨C,hC⟩ := twelveMotion_compare_exists p.duration B
  let F (g : Fin (B+1)) (i : Fin h) :=
    Classical.choose (twelveMotion_fetch_idle_exists p i g)
  have hF (g : Fin (B+1)) (i : Fin h) : TwelveMotionFetchIdleCorrect (F g i) p i g.val :=
    Classical.choose_spec (twelveMotion_fetch_idle_exists p i g)
  let G := phaseGraph C F
  refine ⟨⟨G.states,G.machine,G.instr⟩,phaseGraph_det C F hC.1
    (fun g i => (hF g i).1),?_⟩
  intro w hp hcap
  let n := w.length
  let L := p.duration.value n
  obtain ⟨g,x,z,hx,hz,hclock,H⟩ := phase_loop A a w p C hC F hF hp hcap L le_rfl
  obtain ⟨c,hc,_hclock,hcx,hcy,hcz,hequal⟩ :=
    hC.2 n L L g x z hp.2.1 le_rfl hcap hclock hx hz
  have hpos : c.pos = twelveMotionCoordinates (c.pos 0) 0 z :=
    coords_eq c _ _ _ rfl hcy hcz
  have hb : ∀ i,c.pos i ≤ n+1 := by
    rw [hpos]
    exact compare_bounds n _ z hcx hz
  have hbit : C.equal c.state = true := hequal.mpr rfl
  have Hc := G.local_idle w PhaseSlot.compare (fun _ => rfl) hc.1
  have hn : G.next ⟨.compare,c.state⟩ = some ⟨.rewind,rewindMachine.start⟩ := by
    change (if C.equal c.state then some ⟨PhaseSlot.rewind,rewindMachine.start⟩
      else some (phaseReadLabel C F (C.high c.state) 0)) = _
    rw [if_pos hbit]; rfl
  have Hd := G.dispatch_idle w PhaseSlot.compare c
    ⟨.rewind,rewindMachine.start⟩ hb hc.2.1 hn rfl
  have hw := rewind_call n c.pos hb
  have Hr := G.local_idle w PhaseSlot.rewind (fun _ => rfl) hw.1
  let out := G.pack PhaseSlot.rewind (twelveRoutineConfig () twelveMotionZeroPositions)
  have Htotal := TwelveMotionGraph.trace_append
    (TwelveMotionGraph.trace_append (TwelveMotionGraph.trace_append H Hc) Hd) Hr
  simp only [List.append_nil] at Htotal
  obtain ⟨es,hpath,hfilter⟩ := Htotal
  exact ⟨es,out,hpath,G.terminal w PhaseSlot.rewind _ hw.2.1 rfl,
    fun _ => rfl,hfilter,TwelveMotionGraph.instruction_at G PhaseSlot.rewind _⟩

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveMotion_compare_exists
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.det
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.trace_nil
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.trace_append
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.local_idle
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.local_event
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.dispatch_idle
#print axioms Agafonov.MultiheadLanguage.TwelveMotionGraph.terminal
#print axioms Agafonov.MultiheadLanguage.twelveMotion_constant_terminal
#print axioms Agafonov.MultiheadLanguage.twelveMotion_phase_exists
