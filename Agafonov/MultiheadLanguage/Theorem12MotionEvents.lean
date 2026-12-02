import Agafonov.MultiheadLanguage.Theorem12Simulator

/-!
# Event-preserving physical calls

Theorem 12, JCSS 114 (2020). Administrative routine steps
do not emit source events. A designated fetch transition observes
the actual third head. A return into a terminal call label ends
the real computation, without producing any padded events.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

/-- A real administrative transition extends an event path without
changing its relevant events. -/
theorem twelveMotion_path_idle {α : Type} {h s : ℕ}
    (A : TwoWayMachine Unit 3 s) (w : List α)
    (instr : Fin s → TwelveMotionInstruction h)
    {c d e : Config 3 s} {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath A w instr c es d)
    (hs : TwoWayStep false A (List.replicate w.length ()) d e)
    (hi : instr d.state = .idle) :
    ∃ fs, TwelveEventPath A w instr c fs e ∧
      fs.filter twelveEventRelevant = es.filter twelveEventRelevant := by
  refine ⟨_, hp.tail hs, ?_⟩
  rw [List.filter_append, hi]
  exact List.append_nil _

/-- A fetch transition records the symbol at the actual probe
coordinate before that transition, not a separately supplied symbol. -/
theorem twelveMotion_path_fetch {α : Type} {h s : ℕ}
    (A : TwoWayMachine Unit 3 s) (w : List α)
    (instr : Fin s → TwelveMotionInstruction h)
    {c d e : Config 3 s} {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath A w instr c es d)
    (hs : TwoWayStep false A (List.replicate w.length ()) d e)
    (i : Fin h) (hi : instr d.state = .fetch i) :
    ∃ fs, TwelveEventPath A w instr c fs e ∧
      fs.filter twelveEventRelevant =
        es.filter twelveEventRelevant ++ [.fetch i (twoWayLetter w (d.pos 2))] := by
  refine ⟨_, hp.tail hs, ?_⟩
  rw [List.filter_append]
  exact (congrArg (fun j => es.filter twelveEventRelevant ++
    [twelveObservedEvent j (twoWayObserve false w d)].filter twelveEventRelevant) hi).trans rfl

/-- A designated advance transition appends exactly one update
event, with no dependence on the observed data. -/
theorem twelveMotion_path_advance {α : Type} {h s : ℕ}
    (A : TwoWayMachine Unit 3 s) (w : List α)
    (instr : Fin s → TwelveMotionInstruction h)
    {c d e : Config 3 s} {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath A w instr c es d)
    (hs : TwoWayStep false A (List.replicate w.length ()) d e)
    (hi : instr d.state = .advance) :
    ∃ fs, TwelveEventPath A w instr c fs e ∧
      fs.filter twelveEventRelevant =
        es.filter twelveEventRelevant ++ [.advance] := by
  refine ⟨_, hp.tail hs, ?_⟩
  rw [List.filter_append]
  exact (congrArg (fun j => es.filter twelveEventRelevant ++
    [twelveObservedEvent j (twoWayObserve false w d)].filter twelveEventRelevant) hi).trans rfl

section Calls

variable {S : Type} [Fintype S] {sz : S → ℕ}

/-- Lift the entire finite execution of a routine whose states
are labeled idle. The surrounding event path need not start at
the initial configuration of the call machine. -/
theorem twelveMotion_call_idle {α : Type} {h : ℕ}
    (P : (s : S) → TwoWayMachine Unit 3 (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool)
    (w : List α)
    (instr : Fin (Fintype.card (TwelveCallLabel sz)) → TwelveMotionInstruction h)
    (s : S)
    (hi : ∀ j : Fin (sz s), instr (Fintype.equivFin (TwelveCallLabel sz) ⟨s,j⟩) = .idle)
    {a b : Config 3 (sz s)}
    (hr : Relation.ReflTransGen (TwoWayStep false (P s) (List.replicate w.length ())) a b)
    {c : Config 3 (Fintype.card (TwelveCallLabel sz))}
    {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath (twelveCallMachine P entry cont answer) w instr c es
      (twelveCallConfig s a)) :
    ∃ fs, TwelveEventPath (twelveCallMachine P entry cont answer) w instr c fs
      (twelveCallConfig s b) ∧
      fs.filter twelveEventRelevant = es.filter twelveEventRelevant := by
  induction hr with
  | refl => exact ⟨es,hp,rfl⟩
  | tail _ hs ih =>
      obtain ⟨fs,hfs,he⟩ := ih
      obtain ⟨gs,hgs,hg⟩ := twelveMotion_path_idle
        (twelveCallMachine P entry cont answer) w instr hfs
        (twelve_call_step P entry cont answer (List.replicate w.length ()) s hs)
        (hi _)
      exact ⟨gs,hgs,hg.trans he⟩

/-- If a local routine has no physical successor and no return
label, its encoded configuration in the call machine is terminal.
This uses the effective action table, not an accepting-state test. -/
theorem twelveMotion_call_terminal
    (P : (s : S) → TwoWayMachine Unit 3 (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool)
    (w : List Unit) (s : S) (c : Config 3 (sz s))
    (ht : TwoWayTerminal false (P s) w c)
    (hc : cont ⟨s,c.state⟩ = none) :
    TwoWayTerminal false (twelveCallMachine P entry cont answer) w
      (twelveCallConfig s c) := by
  classical
  intro e he
  obtain ⟨hb,a,ha,_,hm,hd⟩ := he
  change a ∈ twelveCallTable P cont
    ((Fintype.equivFin (TwelveCallLabel sz)).symm
      (Fintype.equivFin (TwelveCallLabel sz) ⟨s,c.state⟩))
    (twoWayObserve false w c) at ha
  rw [Equiv.symm_apply_apply] at ha
  change a ∈ (if ((P s).legalActions c.state (twoWayObserve false w c)).Nonempty then
    ((P s).legalActions c.state (twoWayObserve false w c)).image (twelveCallAction s)
    else match cont ⟨s,c.state⟩ with
      | none => ∅
      | some z => {(Fintype.equivFin (TwelveCallLabel sz) z,fun _ => .stay)}) at ha
  by_cases hn : ((P s).legalActions c.state (twoWayObserve false w c)).Nonempty
  · rw [if_pos hn] at ha
    obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp ha
    exact ht ⟨b.1,e.pos⟩ ((twoWayStep_iff_legal false (P s) w c _).mpr
      ⟨hb,b,hb',rfl,hm,hd⟩)
  · rw [if_neg hn,hc] at ha
    exact (Finset.notMem_empty _ ha).elim


/-- Real event paths concatenate with their entire event lists,
including administrative events. -/
theorem twelveMotion_path_append {α : Type} {h s : ℕ}
    (A : TwoWayMachine Unit 3 s) (w : List α)
    (instr : Fin s → TwelveMotionInstruction h)
    {c d e : Config 3 s} {es fs : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath A w instr c es d)
    (hq : TwelveEventPath A w instr d fs e) :
    TwelveEventPath A w instr c (es++fs) e := by
  induction hq with
  | nil => simpa only [List.append_nil] using hp
  | tail _ hs ih =>
      rw [← List.append_assoc]
      exact ih.tail hs

/-- Lift a complete local event path to a call machine when
the outer instruction labels agree with the local labels.
No event is lost or synthesized by the state encoding. -/
theorem twelveMotion_call_path {α : Type} {h : ℕ}
    (P : (s : S) → TwoWayMachine Unit 3 (sz s))
    (entry : TwelveCallLabel sz)
    (cont : TwelveCallLabel sz → Option (TwelveCallLabel sz))
    (answer : TwelveCallLabel sz → Bool) (w : List α)
    (instr : Fin (Fintype.card (TwelveCallLabel sz)) → TwelveMotionInstruction h)
    (s : S) (localInstr : Fin (sz s) → TwelveMotionInstruction h)
    (hi : ∀ j : Fin (sz s),
      instr (Fintype.equivFin (TwelveCallLabel sz) ⟨s,j⟩) = localInstr j)
    {a b : Config 3 (sz s)} {es : List (TwelveReadEvent α h)}
    (hp : TwelveEventPath (P s) w localInstr a es b) :
    TwelveEventPath (twelveCallMachine P entry cont answer) w instr
      (twelveCallConfig s a) es (twelveCallConfig s b) := by
  induction hp with
  | nil => exact .nil _
  | @tail d e es _ hs ih =>
      have H := ih.tail
        (twelve_call_step P entry cont answer (List.replicate w.length ()) s hs)
      have he : twelveObservedEvent (instr (twelveCallConfig s d).state)
          (twoWayObserve false w (twelveCallConfig s d)) =
          twelveObservedEvent (localInstr d.state) (twoWayObserve false w d) := by
        change twelveObservedEvent
          (instr (Fintype.equivFin (TwelveCallLabel sz) ⟨s,d.state⟩))
          (twoWayObserve false w d) = _
        rw [hi]
      rw [he] at H
      exact H

end Calls

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveMotion_path_idle
#print axioms Agafonov.MultiheadLanguage.twelveMotion_path_fetch
#print axioms Agafonov.MultiheadLanguage.twelveMotion_path_advance
#print axioms Agafonov.MultiheadLanguage.twelveMotion_call_idle
#print axioms Agafonov.MultiheadLanguage.twelveMotion_call_terminal
#print axioms Agafonov.MultiheadLanguage.twelveMotion_path_append
#print axioms Agafonov.MultiheadLanguage.twelveMotion_call_path
