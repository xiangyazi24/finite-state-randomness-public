import Agafonov.Holzer.GeneralProgramStatement
import Agafonov.Holzer.BranchingProgramProof

/-!
# General-alphabet configuration graph

Holzer (2002), Lemma 12. The finite configuration encoding is imported
unchanged; only the timed graph over the input alphabet is generalized.
-/

namespace Agafonov.Holzer

/-- Timed configuration edges can be computed from the k observed
symbols. Their definition retains legal movement, so a blocked
configuration has no outgoing graph edge. -/
def HolzerGenSlotEdge {α : Type} {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (w : List α) (t : ℕ) (s r : ProgramSlot k q w.length) : Prop :=
  HolzerStep (HolzerNonuniformExecution M) w t (slotConfig s) (slotConfig r)

/-- Reachability in the timed slot graph, including the empty program. -/
def HolzerGenSlotReach {α : Type} {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (w : List α) : ℕ → ProgramSlot k q w.length → Prop
  | 0,s => s = programSlot (HolzerInitial M.start)
  | t+1,s => ∃ r, HolzerGenSlotReach M w t r ∧ HolzerGenSlotEdge M w t r s

/-- Lemma 12: the imported configuration-slot equivalence preserves every timed run. -/
theorem holzerGenSlotReach_iff_run {α : Type} {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (w : List α) (t : ℕ) (s : ProgramSlot k q w.length) :
    HolzerGenSlotReach M w t s ↔ HolzerRun (HolzerNonuniformExecution M) w t (slotConfig s) := by
  induction t generalizing s with
  | zero =>
      constructor
      · intro hs
        change s = programSlot (HolzerInitial M.start) at hs
        subst s
        rfl
      · intro hs
        change slotConfig s = HolzerInitial M.start at hs
        change s = programSlot (HolzerInitial M.start)
        cases s with
        | mk p v =>
          exact congrArg programSlot hs
  | succ t ih =>
      constructor
      · rintro ⟨r,hr,he⟩
        exact ⟨slotConfig r,(ih r).mp hr,he⟩
      · rintro ⟨c,hc,he⟩
        exact ⟨programSlot c,(ih (programSlot c)).mpr hc,he⟩

/-- Graph acceptance is exactly the nonuniform completed-program
acceptance, not entry into an accepting state at an intermediate layer. -/
theorem holzerGenSlotAccepts_iff {α : Type} {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (w : List α) :
    HolzerNonuniformAccepts M w ↔
      ∃ s : ProgramSlot k q w.length,
        HolzerGenSlotReach M w (M.program w.length).length s ∧ s.1 ∈ M.final := by
  constructor
  · rintro ⟨c,hc,hf⟩
    exact ⟨programSlot c,(holzerGenSlotReach_iff_run M w _ _).mpr hc,hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨slotConfig s,(holzerGenSlotReach_iff_run M w _ s).mp hs,hf⟩

/-- A graph edge is determined by its effective action and bounded
source configuration. This is useful when refining the finite
choice of legal actions into binary split nodes. -/
theorem holzerGenSlotEdge_unique {α : Type} {k q : ℕ} (M : HolzerNonuniformMachine α k q)
    (hd : HolzerNuDeterministic M) (w : List α) (t : ℕ)
    (s r v : ProgramSlot k q w.length)
    (hr : HolzerGenSlotEdge M w t s r) (hv : HolzerGenSlotEdge M w t s v) : r = v := by
  obtain ⟨a,δ,hδ,ha,hs,hp⟩ := hr
  obtain ⟨b,η,hη,hb,hs',hp'⟩ := hv
  change (M.program w.length)[t]? = some δ at hδ
  change (M.program w.length)[t]? = some η at hη
  have he : δ = η := Option.some.inj (hδ.symm.trans hη)
  subst η
  have hm : δ ∈ M.program w.length := List.mem_of_getElem? hδ
  have hab := hd w.length δ hm (slotConfig s).state
    (HolzerObserve w (slotConfig s)) a b ha hb
  subst b
  apply Prod.ext
  · exact hs.trans hs'.symm
  · funext i
    apply Fin.ext
    have hi := hp i
    have hj := hp' i
    change Int.ofNat (r.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i) at hi
    change Int.ofNat (v.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i) at hj
    simp only [Int.ofNat_eq_natCast] at hi hj
    omega

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenSlotReach_iff_run
#print axioms Agafonov.Holzer.holzerGenSlotAccepts_iff
#print axioms Agafonov.Holzer.holzerGenSlotEdge_unique
