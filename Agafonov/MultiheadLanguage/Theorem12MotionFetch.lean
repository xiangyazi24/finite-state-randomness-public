import Agafonov.MultiheadLanguage.Theorem12MotionCountdown
import Agafonov.MultiheadLanguage.Theorem12MotionEvents
import Agafonov.MultiheadLanguage.Theorem12EmitterCounter

/-!
# Physical symbol fetch at a certified phase address

Theorem 12, JCSS 114 (2020), Claims 13–14 and Lemma 16.
Copy the physical time coordinate, exhaust the copy while replaying
the frozen table, add the exact affine origin to the probe, and
emit one event at the resulting probe coordinate. The time head
is preserved, and the countdown head is returned to the left
marker. A finite call label stores the high digit.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-- The affine origin routine uses the countdown and probe heads. -/
def twelveMotionAuxiliary : Fin 2 ↪ Fin 3 where
  toFun j := ⟨j.val+1,by have hj := j.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change i.val+1=j.val+1 at he
    omega

private theorem motionAuxiliary_miss :
    ¬ ∃ j : Fin 2, twelveMotionAuxiliary j = (0 : Fin 3) := by
  rintro ⟨j,hj⟩
  have he := congrArg Fin.val hj
  change j.val+1=0 at he
  omega

/-- Expanding a two-head call into the auxiliary heads leaves the
time coordinate exactly as supplied. -/
theorem twelveMotion_expand_auxiliary {s : ℕ} (c : Config 2 s) (x : ℕ) :
    twelveExpandConfig twelveMotionAuxiliary (twelveMotionCoordinates x 0 0) c =
      ⟨c.state,twelveMotionCoordinates x (c.pos 0) (c.pos 1)⟩ := by
  have hp : twelvePlace twelveMotionAuxiliary c.pos (twelveMotionCoordinates x 0 0) =
      twelveMotionCoordinates x (c.pos 0) (c.pos 1) := by
    funext i
    fin_cases i
    · exact twelve_place_miss twelveMotionAuxiliary c.pos
        (twelveMotionCoordinates x 0 0) 0 motionAuxiliary_miss
    · exact twelve_place_hit twelveMotionAuxiliary c.pos
        (twelveMotionCoordinates x 0 0) 0
    · exact twelve_place_hit twelveMotionAuxiliary c.pos
        (twelveMotionCoordinates x 0 0) 1
  exact congrArg (Config.mk c.state) hp

/-- Physical bounds are preserved by every terminating routine
started with bounded coordinates. -/
theorem twelveMotion_routine_bound {k s : ℕ} (A : TwoWayMachine Unit k s)
    (n : ℕ) {c d : Config k s} (hc : ∀ i, c.pos i ≤ n+1)
    (hr : TwelveRoutineHalts A n c d) : ∀ i, d.pos i ≤ n+1 := by
  have hreach := hr.1
  cases hreach with
  | refl => exact hc
  | tail _ hs =>
      obtain ⟨_,_,_,_,_,hb⟩ := hs
      rw [List.length_replicate] at hb
      exact hb

/-- A marker-only fetch program has a finite table and finite
instruction labels. The high digit is fixed for this call;
the low digit remains a physical coordinate. -/
structure TwelveMotionFetchProgram (h : ℕ) where
  size : ℕ
  machine : TwoWayMachine Unit 3 size
  instruction : Fin size → TwelveMotionInstruction h

/-- A physical fetch from arbitrary bounded auxiliary coordinates,
with the time encoded by a fixed high digit and the first head.
Its only relevant event is a read at the exact phase address. -/
def TwelveMotionFetchCorrect {h q : ℕ} (P : TwelveMotionFetchProgram h)
    (p : TwelvePhaseCode h q) (i : Fin h) (high : ℕ) : Prop :=
  TwoWayDeterministic P.machine ∧
  ∀ (α : Type) (w : List α) (t x y z : ℕ),
    x ≤ w.length+1 → y ≤ w.length+1 → z ≤ w.length+1 →
    high*(w.length+2)+x = t →
    (p.origin i).exactAt w.length ((p.origin i).value w.length) →
    twelvePhaseAddress p w.length t i ≤ w.length+1 →
    ∃ es c,
      TwelveEventPath P.machine w P.instruction
        ⟨P.machine.start,twelveMotionCoordinates x y z⟩ es c ∧
      TwoWayTerminal false P.machine (List.replicate w.length ()) c ∧
      c.pos = twelveMotionCoordinates x 0 (twelvePhaseAddress p w.length t i) ∧
      es.filter twelveEventRelevant =
        [.fetch i (twoWayLetter w (twelvePhaseAddress p w.length t i))]

/-- A fetch call also returns from an idle-labelled state, so a caller's
stationary return transition does not emit a duplicate read event. -/
def TwelveMotionFetchIdleCorrect {h q : ℕ} (P : TwelveMotionFetchProgram h)
    (p : TwelvePhaseCode h q) (i : Fin h) (high : ℕ) : Prop :=
  TwoWayDeterministic P.machine ∧
  ∀ (α : Type) (w : List α) (t x y z : ℕ),
    x ≤ w.length+1 → y ≤ w.length+1 → z ≤ w.length+1 →
    high*(w.length+2)+x = t →
    (p.origin i).exactAt w.length ((p.origin i).value w.length) →
    twelvePhaseAddress p w.length t i ≤ w.length+1 →
    ∃ es c,
      TwelveEventPath P.machine w P.instruction
        ⟨P.machine.start,twelveMotionCoordinates x y z⟩ es c ∧
      TwoWayTerminal false P.machine (List.replicate w.length ()) c ∧
      c.pos = twelveMotionCoordinates x 0 (twelvePhaseAddress p w.length t i) ∧
      es.filter twelveEventRelevant =
        [.fetch i (twoWayLetter w (twelvePhaseAddress p w.length t i))] ∧
      P.instruction c.state = .idle

private inductive FetchSlot
  | copy
  | replay
  | origin
  | read
  | done
  deriving DecidableEq, Fintype

private def fetchSizes (B q s : ℕ) : FetchSlot → ℕ
  | .copy => Fintype.card TwelveCopyMode
  | .replay => Fintype.card (TwelveCountdownState B q)
  | .origin => s
  | .read => 1
  | .done => 1

private def fetchRoutines {h q s : ℕ} (B : ℕ)
    (p : TwelvePhaseCode h q) (i : Fin h) (A : TwoWayMachine Unit 2 s) :
    (j : FetchSlot) → TwoWayMachine Unit 3 (fetchSizes B q s j)
  | .copy => twelveCopyMachine
  | .replay => twelveCountdownMachine B p.table p.state i
  | .origin => twelveLiftRoutine twelveMotionAuxiliary A
  | .read => twoWayConstant Unit 3 true
  | .done => twoWayConstant Unit 3 true

private def fetchDispatch {h q s B : ℕ} (p : TwelvePhaseCode h q)
    (A : TwoWayMachine Unit 2 s) (g : Fin (B+1)) :
    TwelveCallLabel (fetchSizes B q s) → Option (TwelveCallLabel (fetchSizes B q s))
  | ⟨.copy,_⟩ => some ⟨.replay,(twelveCountdownConfig (g,p.state,.consume) 0 0 0).state⟩
  | ⟨.replay,_⟩ => some ⟨.origin,A.start⟩
  | ⟨.origin,_⟩ => some ⟨.read,⟨0, by exact Nat.zero_lt_one⟩⟩
  | ⟨.read,_⟩ => some ⟨.done,⟨0, by exact Nat.zero_lt_one⟩⟩
  | ⟨.done,_⟩ => none

private def fetchEntry (B q s : ℕ) : TwelveCallLabel (fetchSizes B q s) :=
  ⟨.copy,twelveCopyMachine.start⟩

private def fetchAnswer {B q s : ℕ} (j : TwelveCallLabel (fetchSizes B q s)) : Bool :=
  match j.1 with
  | .done => true
  | _ => false

private def fetchInstruction {h B q s : ℕ} (i : Fin h) :
    Fin (Fintype.card (TwelveCallLabel (fetchSizes B q s))) → TwelveMotionInstruction h :=
  fun j => match ((Fintype.equivFin (TwelveCallLabel (fetchSizes B q s))).symm j).1 with
    | .read => .fetch i
    | _ => .idle

private theorem fetchInstruction_idle {h B q s : ℕ} (i : Fin h)
    (j : FetchSlot) (hj : j ≠ .read) (u : Fin (fetchSizes B q s j)) :
    fetchInstruction (B:=B) (q:=q) (s:=s) i
      (Fintype.equivFin (TwelveCallLabel (fetchSizes B q s)) ⟨j,u⟩) = .idle := by
  unfold fetchInstruction
  rw [Equiv.symm_apply_apply]
  cases j with
  | copy => rfl
  | replay => rfl
  | origin => rfl
  | read => exact (hj rfl).elim
  | done => rfl

private theorem fetchInstruction_read {h B q s : ℕ} (i : Fin h)
    (u : Fin (fetchSizes B q s .read)) :
    fetchInstruction (B:=B) (q:=q) (s:=s) i
      (Fintype.equivFin (TwelveCallLabel (fetchSizes B q s)) ⟨.read,u⟩) = .fetch i := by
  change (match ((Fintype.equivFin (TwelveCallLabel (fetchSizes B q s))).symm
      (Fintype.equivFin (TwelveCallLabel (fetchSizes B q s)) ⟨.read,u⟩)).1 with
    | FetchSlot.read => TwelveMotionInstruction.fetch i
    | _ => TwelveMotionInstruction.idle) = .fetch i
  rw [Equiv.symm_apply_apply]

private theorem fetchConstant_terminal (w : List Unit) (c : Config 3 1) :
    TwoWayTerminal false (twoWayConstant Unit 3 true) w c := by
  rintro d ⟨_,a,ha,_,_,_⟩
  change a ∈ (∅ : Finset (TwoWayAction 1 3)) at ha
  exact (Finset.notMem_empty _ ha).elim

private theorem motionCoordinates_bound (n x y z : ℕ)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hz : z ≤ n+1) :
    ∀ i, twelveMotionCoordinates x y z i ≤ n+1 := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Compose the physical copy, countdown and affine-origin calls.
A separate stationary dispatch emits the single read event, after
all three administrative calls have finished. -/
theorem twelveMotion_fetch_idle_exists {h q B : ℕ}
    (p : TwelvePhaseCode h q) (i : Fin h) (g : Fin (B+1)) :
    ∃ P : TwelveMotionFetchProgram h, TwelveMotionFetchIdleCorrect P p i g.val := by
  obtain ⟨s,A,hA⟩ := twelveAffineProbe_holds (p.origin i)
  let sz := fetchSizes B q s
  let R := fetchRoutines B p i A
  let entry := fetchEntry B q s
  let cont := fetchDispatch p A g
  let answer := fetchAnswer (B:=B) (q:=q) (s:=s)
  let M := twelveCallMachine R entry cont answer
  let instr := fetchInstruction (B:=B) (q:=q) (s:=s) i
  have hdet (j : FetchSlot) : TwoWayDeterministic (R j) := by
    cases j with
    | copy => exact twelveCopyMachine_correct.1
    | replay => exact twelveCountdownMachine_det B p.table p.state i
    | origin => exact twelve_lift_routine_det twelveMotionAuxiliary A hA.1
    | read => exact twoWayConstant_deterministic Unit 3 true
    | done => exact twoWayConstant_deterministic Unit 3 true
  refine ⟨⟨Fintype.card (TwelveCallLabel sz),M,instr⟩,
    twelve_call_det R hdet entry cont answer,?_⟩
  intro α w t x y z hx hy hz ht he hroom
  let n := w.length
  let d := twelveOrbitDisplacement p.table p.state t i
  let a := twelvePhaseAddress p n t i
  have hd : d ≤ n+1 := by
    change (p.origin i).value n + d ≤ n+1 at hroom
    omega
  have ha : a ≤ n+1 := hroom
  let ini : Config 3 (sz .copy) :=
    ⟨twelveCopyMachine.start,twelveMotionCoordinates x y z⟩
  have hinit : (⟨M.start,twelveMotionCoordinates x y z⟩ :
      Config 3 (Fintype.card (TwelveCallLabel sz))) = twelveCallConfig (sz:=sz) FetchSlot.copy ini := rfl
  obtain ⟨c,hc,hcx,hcy,hcz⟩ := twelveCopyMachine_correct.2 n
    (twelveMotionCoordinates x y z) (motionCoordinates_bound n x y z hx hy hz)
  have hcpos : c.pos = twelveMotionCoordinates x x 0 := by
    funext j
    fin_cases j
    · exact hcx
    · exact hcy
    · exact hcz
  have hcb : ∀ j, c.pos j ≤ n+1 := by
    rw [hcpos]
    exact motionCoordinates_bound n x x 0 hx hx (Nat.zero_le _)
  have hcopy : TwelveRoutineHalts (R .copy) n ini c := hc
  have hnil : TwelveEventPath M w instr (twelveCallConfig (sz:=sz) FetchSlot.copy ini)
      [] (twelveCallConfig (sz:=sz) FetchSlot.copy ini) := .nil _
  obtain ⟨es,hpath,hfilter⟩ := twelveMotion_call_idle R entry cont answer w instr
    FetchSlot.copy (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .copy (by decide)) hcopy.1 hnil
  let c₁ : Config 3 (sz .replay) :=
    twelveCountdownConfig (g,p.state,.consume) x x 0
  have hret : cont ⟨.copy,c.state⟩ = some ⟨.replay,c₁.state⟩ := rfl
  have hs : TwoWayStep false M (List.replicate n ())
      (twelveCallConfig (sz:=sz) FetchSlot.copy c)
      (twelveCallConfig (sz:=sz) FetchSlot.replay ⟨c₁.state,c.pos⟩) :=
    twelve_call_return R entry cont answer n FetchSlot.copy c hcb
      hcopy.2.1 ⟨.replay,c₁.state⟩ hret
  have hce : (⟨c₁.state,c.pos⟩ : Config 3 (sz .replay)) = c₁ := by
    change Config.mk c₁.state c.pos = Config.mk c₁.state (twelveMotionCoordinates x x 0)
    exact congrArg (Config.mk c₁.state) hcpos
  rw [hce] at hs
  obtain ⟨es₁,hpath₁,hfilter₁⟩ := twelveMotion_path_idle M w instr hpath hs
    (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .copy (by decide) c.state)
  let c₂ : Config 3 (sz .replay) :=
    twelveCountdownConfig (B:=B) (0,twelveOrbitState p.table p.state t,.done) x 0 d
  have hr : TwelveRoutineHalts (R .replay) n c₁ c₂ := by
    change TwelveRoutineHalts (twelveCountdownMachine B p.table p.state i) n
      (twelveCountdownConfig (g,p.state,.consume) x x 0)
      (twelveCountdownConfig (B:=B) (0,twelveOrbitState p.table p.state t,.done) x 0
        (twelveOrbitDisplacement p.table p.state t i))
    have H := twelveCountdown_correct p.table p.state i n t g p.state x x 0
      hx hx ht (by simpa only [Nat.zero_add] using hd)
    rw [Nat.zero_add] at H
    exact H
  have hcb₂ : ∀ j, c₂.pos j ≤ n+1 :=
    motionCoordinates_bound n x 0 d hx (Nat.zero_le _) hd
  obtain ⟨es₂,hpath₂,hfilter₂⟩ := twelveMotion_call_idle R entry cont answer w instr
    FetchSlot.replay (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .replay (by decide)) hr.1 hpath₁
  let c₃ : Config 3 (sz .origin) := ⟨A.start,twelveMotionCoordinates x 0 d⟩
  have hs₂ : TwoWayStep false M (List.replicate n ())
      (twelveCallConfig (sz:=sz) FetchSlot.replay c₂) (twelveCallConfig (sz:=sz) FetchSlot.origin c₃) :=
    twelve_call_return R entry cont answer n FetchSlot.replay c₂ hcb₂
      hr.2.1 ⟨.origin,A.start⟩ rfl
  obtain ⟨es₃,hpath₃,hfilter₃⟩ := twelveMotion_path_idle M w instr hpath₂ hs₂
    (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .replay (by decide) c₂.state)
  have hroom' : d+(p.origin i).value n ≤ n+1 := by
    change (p.origin i).value n+d ≤ n+1 at hroom
    rw [Nat.add_comm d ((p.origin i).value n)]
    exact hroom
  obtain ⟨v,hv,hv₀,hv₁⟩ := hA.2 n ((p.origin i).value n) d he hroom'
  let u : Config 2 s := ⟨A.start,fun j => if j=0 then 0 else d⟩
  let c₄ : Config 3 (sz .origin) :=
    ⟨v.state,twelveMotionCoordinates x 0 a⟩
  let tape := List.replicate n ()
  have htape : tape.length = n := List.length_replicate
  have hv' : TwelveRoutineHalts A tape.length u v := by
    rw [htape]
    exact hv
  have hbase : ∀ j, twelveMotionCoordinates x 0 0 j ≤ tape.length+1 := by
    rw [htape]
    exact motionCoordinates_bound n x 0 0 hx (Nat.zero_le _) (Nat.zero_le _)
  have H := twelve_lift_call twelveMotionAuxiliary A tape
    (twelveMotionCoordinates x 0 0) hbase hv'
  have hstart : twelveExpandConfig twelveMotionAuxiliary
      (twelveMotionCoordinates x 0 0) u = c₃ :=
    twelveMotion_expand_auxiliary u x
  have hend : twelveExpandConfig twelveMotionAuxiliary
      (twelveMotionCoordinates x 0 0) v = c₄ := by
    rw [twelveMotion_expand_auxiliary,hv₀,hv₁]
    change Config.mk v.state (twelveMotionCoordinates x 0 (d+(p.origin i).value n)) =
      Config.mk v.state (twelveMotionCoordinates x 0 ((p.origin i).value n+d))
    rw [Nat.add_comm d ((p.origin i).value n)]
  rw [hstart,hend] at H
  have hp₄ : Relation.ReflTransGen (TwoWayStep false (R .origin) tape) c₃ c₄ := H.1
  have ht₄ : TwoWayTerminal false (R .origin) tape c₄ := H.2.1
  obtain ⟨es₄,hpath₄,hfilter₄⟩ := twelveMotion_call_idle R entry cont answer w instr
    FetchSlot.origin (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .origin (by decide)) hp₄ hpath₃
  have hb₄ : ∀ j, c₄.pos j ≤ n+1 :=
    motionCoordinates_bound n x 0 a hx (Nat.zero_le _) ha
  let c₅ : Config 3 (sz .read) :=
    ⟨⟨0, by exact Nat.zero_lt_one⟩,twelveMotionCoordinates x 0 a⟩
  have hs₄ : TwoWayStep false M tape
      (twelveCallConfig (sz:=sz) FetchSlot.origin c₄) (twelveCallConfig (sz:=sz) FetchSlot.read c₅) :=
    twelve_call_return R entry cont answer n FetchSlot.origin c₄ hb₄ ht₄
      ⟨.read,c₅.state⟩ rfl
  obtain ⟨es₅,hpath₅,hfilter₅⟩ := twelveMotion_path_idle M w instr hpath₄ hs₄
    (fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .origin (by decide) c₄.state)
  let c₆ : Config 3 (sz .done) :=
    ⟨⟨0, by exact Nat.zero_lt_one⟩,twelveMotionCoordinates x 0 a⟩
  have hb₅ : ∀ j, c₅.pos j ≤ n+1 :=
    motionCoordinates_bound n x 0 a hx (Nat.zero_le _) ha
  have hs₅ : TwoWayStep false M tape
      (twelveCallConfig (sz:=sz) FetchSlot.read c₅) (twelveCallConfig (sz:=sz) FetchSlot.done c₆) :=
    twelve_call_return R entry cont answer n FetchSlot.read c₅ hb₅
      (fetchConstant_terminal tape c₅) ⟨.done,c₆.state⟩ rfl
  obtain ⟨es₆,hpath₆,hfilter₆⟩ := twelveMotion_path_fetch M w instr hpath₅ hs₅ i
    (fetchInstruction_read (B:=B) (q:=q) (s:=s) i c₅.state)
  have hterminal : TwoWayTerminal false M tape (twelveCallConfig (sz:=sz) FetchSlot.done c₆) :=
    twelveMotion_call_terminal R entry cont answer tape FetchSlot.done c₆
      (fetchConstant_terminal tape c₆) rfl
  refine ⟨es₆,twelveCallConfig (sz:=sz) FetchSlot.done c₆,?_,hterminal,rfl,?_,?_⟩
  · change TwelveEventPath M w instr ⟨M.start,twelveMotionCoordinates x y z⟩ es₆
      (twelveCallConfig (sz:=sz) FetchSlot.done c₆)
    rw [hinit]
    exact hpath₆
  · have hzfilter : es₅.filter twelveEventRelevant = [] :=
      hfilter₅.trans (hfilter₄.trans (hfilter₃.trans
        (hfilter₂.trans (hfilter₁.trans hfilter))))
    calc
      _ = es₅.filter twelveEventRelevant ++
          [.fetch i (twoWayLetter w a)] := hfilter₆
      _ = [] ++ [.fetch i (twoWayLetter w a)] :=
        congrArg (fun xs => xs ++ [.fetch i (twoWayLetter w a)]) hzfilter
      _ = _ := rfl
  · exact fetchInstruction_idle (B:=B) (q:=q) (s:=s) i .done (by decide) c₆.state

/-- Theorem 12: Forget the idle-return guarantee to recover the
original fetch contract with its unchanged public statement. -/
theorem twelveMotion_fetch_exists {h q B : ℕ}
    (p : TwelvePhaseCode h q) (i : Fin h) (g : Fin (B+1)) :
    ∃ P : TwelveMotionFetchProgram h, TwelveMotionFetchCorrect P p i g.val := by
  obtain ⟨P,hP⟩ := twelveMotion_fetch_idle_exists p i g
  refine ⟨P,hP.1,?_⟩
  intro α w t x y z hx hy hz ht he hroom
  obtain ⟨es,c,hpath,hterm,hpos,hfilter,_⟩ :=
    hP.2 α w t x y z hx hy hz ht he hroom
  exact ⟨es,c,hpath,hterm,hpos,hfilter⟩


/-- At any local time of a certified phase, the actual physical
fetch program satisfies its address hypotheses. The construction
is independent of the length, with one finite program per high
digit and head index. -/
theorem twelveMotion_phase_fetch {α : Type} {h q B : ℕ}
    (A : Machine α h q) (a : α)
    (p : TwelvePhaseCode h q) (i : Fin h) (g : Fin (B+1)) :
    ∃ P : TwelveMotionFetchProgram h, TwoWayDeterministic P.machine ∧
      ∀ (w : List α) (t x y z : ℕ),
        TwelvePhaseRealizes A a w.length p → t ≤ p.duration.value w.length →
        x ≤ w.length+1 → y ≤ w.length+1 → z ≤ w.length+1 →
        g.val*(w.length+2)+x=t →
        ∃ es c,
          TwelveEventPath P.machine w P.instruction
            ⟨P.machine.start,twelveMotionCoordinates x y z⟩ es c ∧
          TwoWayTerminal false P.machine (List.replicate w.length ()) c ∧
          c.pos = twelveMotionCoordinates x 0 (twelvePhaseAddress p w.length t i) ∧
          es.filter twelveEventRelevant =
            [.fetch i (twoWayLetter w (twelvePhaseAddress p w.length t i))] := by
  obtain ⟨P,hP⟩ := twelveMotion_fetch_exists p i g
  refine ⟨P,hP.1,?_⟩
  intro w t x y z hp ht hx hy hz htime
  exact hP.2 α w t x y z hx hy hz htime (hp.2.2.2.2.2.1 i)
    (twelve_phase_address_bound A a w.length p hp t ht i).2

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveMotion_expand_auxiliary
#print axioms Agafonov.MultiheadLanguage.twelveMotion_routine_bound
#print axioms Agafonov.MultiheadLanguage.twelveMotion_fetch_idle_exists
#print axioms Agafonov.MultiheadLanguage.twelveMotion_fetch_exists
#print axioms Agafonov.MultiheadLanguage.twelveMotion_phase_fetch
