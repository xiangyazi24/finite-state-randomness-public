import Agafonov.MultiheadLanguage.Theorem12Motion

/-!
# Descriptor motion compiler

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12.
Evaluate the length guards by a unary scan, dispatch to the
selected finite list of phase programs, and return from each
phase with all three heads at the left marker. The ordered
relevant events are exactly the descriptor events.
-/

namespace Agafonov.MultiheadLanguage

noncomputable section

private abbrev motionDescriptor {h q : ℕ} (D : List (TwelveDescriptor h q))
    (i : Fin D.length) : TwelveDescriptor h q :=
  D[i.val]'i.isLt

private abbrev MotionPhaseIndex {h q : ℕ} (D : List (TwelveDescriptor h q)) :=
  Σ i : Fin D.length, Fin (motionDescriptor D i).phases.length

private abbrev motionPhase {h q : ℕ} (D : List (TwelveDescriptor h q))
    (j : MotionPhaseIndex D) : TwelvePhaseCode h q :=
  (motionDescriptor D j.1).phases[j.2.val]'j.2.isLt

private abbrev MotionDispatchSlot {h q : ℕ} (D : List (TwelveDescriptor h q)) :=
  Unit ⊕ (MotionPhaseIndex D ⊕ Bool)

private abbrev motionGuardSlot {h q : ℕ} (D : List (TwelveDescriptor h q)) :
    MotionDispatchSlot D :=
  Sum.inl ()

private abbrev motionPhaseSlot {h q : ℕ} (D : List (TwelveDescriptor h q))
    (j : MotionPhaseIndex D) : MotionDispatchSlot D :=
  Sum.inr (Sum.inl j)

private abbrev motionDoneSlot {h q : ℕ} (D : List (TwelveDescriptor h q))
    (b : Bool) : MotionDispatchSlot D :=
  Sum.inr (Sum.inr b)

private abbrev motionDispatchSizes {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h) :
    MotionDispatchSlot D → ℕ
  | Sum.inl _ => Fintype.card (TwelveGuardMotionState U.control)
  | Sum.inr (Sum.inl j) => (P j).size
  | Sum.inr (Sum.inr _) => 1

private def motionDoneLabel {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (b : Bool) : TwelveCallLabel (motionDispatchSizes U P) :=
  ⟨motionDoneSlot D b,⟨0,Nat.zero_lt_one⟩⟩

private def motionPhaseLabel {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (i : Fin D.length) (j : ℕ) : TwelveCallLabel (motionDispatchSizes U P) :=
  if hj : j < (motionDescriptor D i).phases.length then
    ⟨motionPhaseSlot D ⟨i,⟨j,hj⟩⟩,(P ⟨i,⟨j,hj⟩⟩).machine.start⟩
  else motionDoneLabel U P false

private def motionDispatchGraph {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h) :
    TwelveMotionGraph h (MotionDispatchSlot D) where
  size := motionDispatchSizes U P
  routine
    | Sum.inl _ => twelveGuardMotionMachine U.control
    | Sum.inr (Sum.inl j) => (P j).machine
    | Sum.inr (Sum.inr _) => twoWayConstant Unit 3 true
  entry := ⟨motionGuardSlot D,(twelveGuardMotionMachine U.control).start⟩
  next
    | ⟨Sum.inl _,s⟩ =>
        if twelveGuardMotionEmpty U.control s then
          some (motionDoneLabel U P true)
        else match U.select (twelveGuardMotionControl U.control s) with
          | some i => some (motionPhaseLabel U P i 0)
          | none => some (motionDoneLabel U P false)
    | ⟨Sum.inr (Sum.inl j),_⟩ => some (motionPhaseLabel U P j.1 (j.2.val+1))
    | ⟨Sum.inr (Sum.inr _),_⟩ => none
  instruction
    | Sum.inl _ => fun _ => .idle
    | Sum.inr (Sum.inl j) => (P j).instruction
    | Sum.inr (Sum.inr _) => fun _ => .idle

private theorem motionDispatch_det {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (hU : TwoWayDeterministic (twelveGuardMotionMachine U.control))
    (hP : ∀ j, TwoWayDeterministic (P j).machine) :
    TwoWayDeterministic (motionDispatchGraph U P).machine := by
  apply TwelveMotionGraph.det
  intro s
  cases s with
  | inl _ => exact hU
  | inr s =>
      cases s with
      | inl j => exact hP j
      | inr _ => exact twoWayConstant_deterministic Unit 3 true

private def motionDispatchEmpty {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (G : TwelveMotionGraph h (MotionDispatchSlot D)) : Fin G.states → Bool :=
  fun s => match ((Fintype.equivFin (TwelveCallLabel G.size)).symm s).1 with
    | Sum.inr (Sum.inr b) => b
    | _ => false

private theorem motionDone_tag {h q : ℕ} {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (b : Bool) :
    let G := motionDispatchGraph U P
    motionDispatchEmpty G (G.atLabel (motionDoneLabel U P b)
      twelveMotionZeroPositions).state = b := by
  let G := motionDispatchGraph U P
  let j := motionDoneLabel U P b
  change (match ((Fintype.equivFin (TwelveCallLabel G.size)).symm
      (Fintype.equivFin (TwelveCallLabel G.size) j)).1 with
    | Sum.inr (Sum.inr v) => v
    | _ => false) = b
  rw [Equiv.symm_apply_apply]
  rfl

private theorem motionDone_terminal {α : Type} {h q : ℕ}
    {D : List (TwelveDescriptor h q)} (U : TwelveGuardSelector D)
    (P : MotionPhaseIndex D → TwelveMotionFetchProgram h) (w : List α) (b : Bool) :
    let G := motionDispatchGraph U P
    TwoWayTerminal false G.machine (List.replicate w.length ())
      (G.atLabel (motionDoneLabel U P b) twelveMotionZeroPositions) := by
  let G := motionDispatchGraph U P
  let c : Config 3 (G.size (motionDoneSlot D b)) :=
    ⟨⟨0,Nat.zero_lt_one⟩,twelveMotionZeroPositions⟩
  exact G.terminal w (motionDoneSlot D b) c
    (twelveMotion_constant_terminal (List.replicate w.length ()) c) rfl

/-- Theorem 12: the semantic events of two consecutive phase
lists concatenate in their original order. -/
private theorem descriptorEvents_append {α : Type} {h q : ℕ} (w : List α)
    (ps rs : List (TwelvePhaseCode h q)) :
    twelveDescriptorEvents w (ps++rs) =
      twelveDescriptorEvents w ps ++ twelveDescriptorEvents w rs := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change twelvePhaseEvents w p (p.duration.value w.length) ++
          twelveDescriptorEvents w (ps++rs) =
        (twelvePhaseEvents w p (p.duration.value w.length) ++
          twelveDescriptorEvents w ps) ++ twelveDescriptorEvents w rs
      rw [ih,List.append_assoc]

/-- One certified phase and its outer return, from the left
markers to the left markers, preserve precisely its relevant events. -/
private theorem motionDispatch_phase {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (hP : ∀ j, TwelveMotionPhaseCorrect A a (q*(h+1)+1) (motionPhase D j) (P j))
    (w : List α) (i : Fin D.length) (j : ℕ)
    (hj : j < (motionDescriptor D i).phases.length)
    (hd : (motionDescriptor D i).valid A a w.length) :
    let G := motionDispatchGraph U P
    G.Trace w (G.atLabel (motionPhaseLabel U P i j) twelveMotionZeroPositions)
      (G.atLabel (motionPhaseLabel U P i (j+1)) twelveMotionZeroPositions)
      (twelvePhaseEvents w ((motionDescriptor D i).phases[j]'hj)
        (((motionDescriptor D i).phases[j]'hj).duration.value w.length)) := by
  let G := motionDispatchGraph U P
  let ij : MotionPhaseIndex D := ⟨i,⟨j,hj⟩⟩
  let p := motionPhase D ij
  let s := motionPhaseSlot D ij
  have hm : p ∈ (motionDescriptor D i).phases := List.getElem_mem hj
  have hp := hd.2.2 p hm
  have hcap := twelveMotion_phase_capacity A a w.length
    (motionDescriptor D i) hd p hm (p.duration.value w.length) le_rfl
  obtain ⟨es,c,hpath,hterm,hzero,he,hide⟩ := (hP ij).2 w hp hcap
  have hlabel : motionPhaseLabel U P i j = ⟨s,(P ij).machine.start⟩ := by
    unfold motionPhaseLabel
    rw [dif_pos hj]
  have hlocal : G.Trace w
      (G.atLabel (motionPhaseLabel U P i j) twelveMotionZeroPositions)
      (G.pack s c) (twelvePhaseEvents w p (p.duration.value w.length)) := by
    have H := G.local_event w s hpath
    rw [he] at H
    rw [hlabel]
    exact H
  have hpos : c.pos = twelveMotionZeroPositions := funext hzero
  have hb : ∀ k,c.pos k ≤ w.length+1 := by
    rw [hpos]
    exact fun _ => Nat.zero_le _
  have hn : G.next ⟨s,c.state⟩ = some (motionPhaseLabel U P i (j+1)) := rfl
  have H := G.dispatch_idle w s c (motionPhaseLabel U P i (j+1)) hb hterm hn hide
  have hret : G.Trace w (G.pack s c)
      (G.atLabel (motionPhaseLabel U P i (j+1)) twelveMotionZeroPositions) [] := by
    rw [← hpos]
    exact H
  have Htotal := TwelveMotionGraph.trace_append hlocal hret
  rw [List.append_nil] at Htotal
  exact Htotal

/-- Every initial segment of a descriptor has a real execution
in the same finite call graph. The index of the next phase is
finite control, not an extra physical counter. -/
private theorem motionDispatch_chain {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (hP : ∀ j, TwelveMotionPhaseCorrect A a (q*(h+1)+1) (motionPhase D j) (P j))
    (w : List α) (i : Fin D.length)
    (hd : (motionDescriptor D i).valid A a w.length) :
    let G := motionDispatchGraph U P
    ∀ j ≤ (motionDescriptor D i).phases.length,
      G.Trace w (G.atLabel (motionPhaseLabel U P i 0) twelveMotionZeroPositions)
        (G.atLabel (motionPhaseLabel U P i j) twelveMotionZeroPositions)
        (twelveDescriptorEvents w ((motionDescriptor D i).phases.take j)) := by
  let G := motionDispatchGraph U P
  change ∀ j : ℕ, j ≤ (motionDescriptor D i).phases.length →
    G.Trace w (G.atLabel (motionPhaseLabel U P i 0) twelveMotionZeroPositions)
      (G.atLabel (motionPhaseLabel U P i j) twelveMotionZeroPositions)
      (twelveDescriptorEvents w ((motionDescriptor D i).phases.take j))
  intro j
  induction j with
  | zero =>
      intro _
      exact G.trace_nil w _
  | succ j ih =>
      intro hj
      have hjlt : j < (motionDescriptor D i).phases.length := by omega
      have H := ih (Nat.le_of_lt hjlt)
      have H' := motionDispatch_phase A a U P hP w i j hjlt hd
      have Htotal := TwelveMotionGraph.trace_append H H'
      rw [List.take_succ_eq_append_getElem hjlt,descriptorEvents_append]
      change G.Trace w _ _
        (twelveDescriptorEvents w ((motionDescriptor D i).phases.take j) ++
          (twelvePhaseEvents w ((motionDescriptor D i).phases[j]'hjlt)
            (((motionDescriptor D i).phases[j]'hjlt).duration.value w.length) ++ []))
      rw [List.append_nil]
      exact Htotal

private theorem motionDispatch_descriptor {α : Type} {h q : ℕ}
    (A : Machine α h q) (a : α) {D : List (TwelveDescriptor h q)}
    (U : TwelveGuardSelector D) (P : MotionPhaseIndex D → TwelveMotionFetchProgram h)
    (hP : ∀ j, TwelveMotionPhaseCorrect A a (q*(h+1)+1) (motionPhase D j) (P j))
    (w : List α) (i : Fin D.length)
    (hd : (motionDescriptor D i).valid A a w.length) :
    let G := motionDispatchGraph U P
    G.Trace w (G.atLabel (motionPhaseLabel U P i 0) twelveMotionZeroPositions)
      (G.atLabel (motionDoneLabel U P false) twelveMotionZeroPositions)
      (twelveDescriptorEvents w (motionDescriptor D i).phases) := by
  let G := motionDispatchGraph U P
  let L := (motionDescriptor D i).phases.length
  have H : G.Trace w (G.atLabel (motionPhaseLabel U P i 0) twelveMotionZeroPositions)
      (G.atLabel (motionPhaseLabel U P i L) twelveMotionZeroPositions)
      (twelveDescriptorEvents w ((motionDescriptor D i).phases.take L)) :=
    motionDispatch_chain A a U P hP w i hd L le_rfl
  have hlabel : motionPhaseLabel U P i L = motionDoneLabel U P false := by
    unfold motionPhaseLabel
    have hn : ¬ L < (motionDescriptor D i).phases.length := Nat.lt_irrefl L
    rw [dif_neg hn]
  have htake : (motionDescriptor D i).phases.take L = (motionDescriptor D i).phases :=
    List.take_of_length_le le_rfl
  rw [hlabel,htake] at H
  exact H

/-- Theorem 12: a finite marker controller realizes the entire
descriptor family. For a positive input length it uses a guard
whose certificate is valid, and for the empty input it returns
through the separate tagged terminal state. -/
theorem twelveMotionCompilerStatement_holds : twelveMotionCompilerStatement := by
  classical
  intro α _inst h q A a _hh D _hA _hD hcert
  obtain ⟨U,hUdet,hU⟩ := twelveMotion_guard_exists A a D hcert
  let P (j : MotionPhaseIndex D) : TwelveMotionFetchProgram h :=
    Classical.choose (twelveMotion_phase_exists A a (q*(h+1)+1) (motionPhase D j))
  have hP (j : MotionPhaseIndex D) :
      TwelveMotionPhaseCorrect A a (q*(h+1)+1) (motionPhase D j) (P j) :=
    Classical.choose_spec (twelveMotion_phase_exists A a (q*(h+1)+1) (motionPhase D j))
  let G := motionDispatchGraph U P
  refine ⟨⟨G.states,G.machine,motionDispatch_det U P hUdet (fun j => (hP j).1),
    G.instr,motionDispatchEmpty G,?_⟩⟩
  intro w
  obtain ⟨c,hc,hzero,hempty,hselect⟩ := hU w.length
  have hscan : G.Trace w (twoWayInitial G.machine)
      (G.pack (motionGuardSlot D) c) [] :=
    G.local_idle w (motionGuardSlot D) (fun _ => rfl) hc.1
  have hpos : c.pos = twelveMotionZeroPositions := funext hzero
  have hb : ∀ j,c.pos j ≤ w.length+1 := by
    rw [hpos]
    exact fun _ => Nat.zero_le _
  by_cases hn : w.length = 0
  · have hbit : twelveGuardMotionEmpty U.control c.state = true := hempty.mpr hn
    have hnext : G.next ⟨motionGuardSlot D,c.state⟩ =
        some (motionDoneLabel U P true) := by
      change (if twelveGuardMotionEmpty U.control c.state then
        some (motionDoneLabel U P true)
        else match U.select (twelveGuardMotionControl U.control c.state) with
          | some i => some (motionPhaseLabel U P i 0)
          | none => some (motionDoneLabel U P false)) = _
      rw [if_pos hbit]
    have hr := G.dispatch_idle w (motionGuardSlot D) c
      (motionDoneLabel U P true) hb hc.2.1 hnext rfl
    have hret : G.Trace w (G.pack (motionGuardSlot D) c)
        (G.atLabel (motionDoneLabel U P true) twelveMotionZeroPositions) [] := by
      rw [← hpos]
      exact hr
    obtain ⟨es,hpath,_⟩ := TwelveMotionGraph.trace_append hscan hret
    refine ⟨es,G.atLabel (motionDoneLabel U P true) twelveMotionZeroPositions,
      hpath,motionDone_terminal U P w true,?_,?_⟩
    · exact ⟨fun _ => List.length_eq_zero_iff.mp hn,
        fun _ => motionDone_tag U P true⟩
    · intro hlen
      omega
  · have hlen : 1 ≤ w.length := by omega
    obtain ⟨i,hi,hguard,hvalid⟩ := hselect hlen
    have hbit : ¬ twelveGuardMotionEmpty U.control c.state = true :=
      fun he => hn (hempty.mp he)
    have hnext : G.next ⟨motionGuardSlot D,c.state⟩ =
        some (motionPhaseLabel U P i 0) := by
      change (if twelveGuardMotionEmpty U.control c.state then
        some (motionDoneLabel U P true)
        else match U.select (twelveGuardMotionControl U.control c.state) with
          | some j => some (motionPhaseLabel U P j 0)
          | none => some (motionDoneLabel U P false)) = _
      rw [if_neg hbit,hi]
    have hr := G.dispatch_idle w (motionGuardSlot D) c
      (motionPhaseLabel U P i 0) hb hc.2.1 hnext rfl
    have hret : G.Trace w (G.pack (motionGuardSlot D) c)
        (G.atLabel (motionPhaseLabel U P i 0) twelveMotionZeroPositions) [] := by
      rw [← hpos]
      exact hr
    have hphases := motionDispatch_descriptor A a U P hP w i hvalid
    have H := TwelveMotionGraph.trace_append
      (TwelveMotionGraph.trace_append hscan hret) hphases
    change G.Trace w (twoWayInitial G.machine)
      (G.atLabel (motionDoneLabel U P false) twelveMotionZeroPositions)
      (twelveDescriptorEvents w (motionDescriptor D i).phases) at H
    obtain ⟨es,hpath,he⟩ := H
    refine ⟨es,G.atLabel (motionDoneLabel U P false) twelveMotionZeroPositions,
      hpath,motionDone_terminal U P w false,?_,?_⟩
    · have htag := motionDone_tag U P false
      constructor
      · intro ht
        have hf : false = true := htag.symm.trans ht
        cases hf
      · intro hw
        exact (hn (congrArg List.length hw)).elim
    · intro _
      exact ⟨motionDescriptor D i,List.getElem_mem i.isLt,hguard,he⟩

/-- Theorem 12: the physical controller with finite payload
registers implements the frozen language simulator. -/
theorem twelveSimulatorStatement_holds : twelveSimulatorStatement :=
  twelve_simulator_of_motion_compiler twelveMotionCompilerStatement_holds

/-- Theorem 12: every language recognized by a deterministic
data-independent one-way multihead machine has a deterministic
three-head two-way data-independent machine. -/
theorem theorem12 : theorem12Statement :=
  twelve_theorem_of_simulator twelveSimulatorStatement_holds

end
end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveMotionCompilerStatement_holds
#print axioms Agafonov.MultiheadLanguage.twelveSimulatorStatement_holds
#print axioms Agafonov.MultiheadLanguage.theorem12
