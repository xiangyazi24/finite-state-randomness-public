import Agafonov.Holzer.LemmaTwo
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Filter

/-!
# Reachable subsets and common movements

Holzer (2002), Lemma 3. A subset represents all states of genuine
prefixes at one time, at their shared position vector. The local
construction retains only legal actions and checks that their motion
vectors agree.
-/

namespace Agafonov.Holzer

abbrev HolzerSubsetSize (q : ℕ) := Fintype.card (Finset (Fin q))

noncomputable def holzerSubsetCode (q : ℕ) :
    Finset (Fin q) ≃ Fin (HolzerSubsetSize q) :=
  Fintype.equivFin _

/-- The targets of all legal actions from a subset in one local view. -/
noncomputable def holzerSubsetTargets {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (S : Finset (Fin q))
    (v : HolzerView α k) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun z =>
    ∃ s ∈ S, ∃ a, HolzerEnabled δ s v a ∧ a.1 = z)

theorem holzer_mem_subsetTargets {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (S : Finset (Fin q))
    (v : HolzerView α k) (z : Fin q) :
    z ∈ holzerSubsetTargets δ S v ↔
      ∃ s ∈ S, ∃ a, HolzerEnabled δ s v a ∧ a.1 = z := by
  classical
  unfold holzerSubsetTargets
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A common movement has at least one witness and is shared by
every enabled action of the subset. -/
def HolzerSubsetMotion {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (S : Finset (Fin q))
    (v : HolzerView α k) (m : Fin k → HolzerDir) : Prop :=
  (∃ s ∈ S, ∃ a, HolzerEnabled δ s v a ∧ a.2 = m) ∧
    ∀ s ∈ S, ∀ a, HolzerEnabled δ s v a → a.2 = m

theorem holzerSubsetMotion_unique {α : Type} {k q : ℕ}
    {δ : HolzerInstruction α k q} {S : Finset (Fin q)}
    {v : HolzerView α k} {m m' : Fin k → HolzerDir}
    (h : HolzerSubsetMotion δ S v m)
    (h' : HolzerSubsetMotion δ S v m') : m = m' := by
  obtain ⟨s, hs, a, ha, he⟩ := h.1
  exact he.symm.trans (h'.2 s hs a ha)

theorem holzerSubsetMotion_legal {α : Type} {k q : ℕ}
    {δ : HolzerInstruction α k q} {S : Finset (Fin q)}
    {v : HolzerView α k} {m : Fin k → HolzerDir}
    (h : HolzerSubsetMotion δ S v m) : HolzerLegal v m := by
  obtain ⟨s, _hs, a, ha, he⟩ := h.1
  rw [← he]
  exact ha.2

/-- The positions of configurations with identical head coordinates
give identical nonsensing observations. -/
theorem holzerObserve_pos {α : Type} {k q r : ℕ}
    (w : List α) (c : HolzerConfig k q w.length)
    (d : HolzerConfig k r w.length) (h : c.pos = d.pos) :
    HolzerObserve w c = HolzerObserve w d := by
  unfold HolzerObserve
  rw [h]

/-- Finite subsets record precisely the reachable configurations at
a common position vector, and are supported by a genuine prefix. -/
def HolzerSubsetRep {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (S : Finset (Fin q)) (p : Fin k → Fin (w.length + 2)) : Prop :=
  (∃ c, HolzerRun E w t c) ∧
    ∀ c, HolzerRun E w t c ↔ c.state ∈ S ∧ c.pos = p

theorem holzerSubsetRep_initial {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) :
    HolzerSubsetRep E w 0 {E.start}
      (HolzerInitial (k := k) (n := w.length) E.start).pos := by
  refine ⟨⟨HolzerInitial E.start, rfl⟩, ?_⟩
  intro c
  constructor
  · intro hc
    change c = HolzerInitial E.start at hc
    subst c
    exact ⟨Finset.mem_singleton_self _, rfl⟩
  · rintro ⟨hs, hp⟩
    have he : c.state = E.start := Finset.mem_singleton.mp hs
    change c = HolzerInitial E.start
    cases c with
    | mk s p =>
        change s = E.start at he
        subst s
        change p = (HolzerInitial (k := k) (n := w.length) E.start).pos at hp
        subst p
        rfl

/-- Each member of a represented subset supplies a legal prefix
with the represented positions. -/
theorem holzerSubsetRep_run {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} {w : List α} {t : ℕ}
    {S : Finset (Fin q)} {p : Fin k → Fin (w.length + 2)}
    (hrep : HolzerSubsetRep E w t S p) {s : Fin q} (hs : s ∈ S) :
    HolzerRun E w t (⟨s,p⟩ : HolzerConfig k q w.length) :=
  (hrep.2 _).mpr ⟨hs, rfl⟩

/-- Every enabled action of a represented subset has the motion
of any one enabled action, by the common-movement lemma. -/
theorem holzerSubsetRep_motion {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} {w : List α} {t : ℕ}
    {S : Finset (Fin q)} {p : Fin k → Fin (w.length + 2)}
    (hrep : HolzerSubsetRep E w t S p) (hP : HolzerP E)
    (δ : HolzerInstruction α k q) (hδ : E.instructionAt w.length t = some δ)
    (s : Fin q) (hs : s ∈ S) (a : HolzerAction k q)
    (ha : HolzerEnabled δ s (fun i => HolzerRead w (p i)) a) :
    HolzerSubsetMotion δ S (fun i => HolzerRead w (p i)) a.2 := by
  refine ⟨⟨s, hs, a, ha, rfl⟩, ?_⟩
  intro s' hs' b hb
  let c : HolzerConfig k q w.length := ⟨s,p⟩
  let d : HolzerConfig k q w.length := ⟨s',p⟩
  obtain ⟨c', hc'⟩ := HolzerLocalStep_exists δ w c a ha
  obtain ⟨d', hd'⟩ := HolzerLocalStep_exists δ w d b hb
  exact HolzerP_commonMoves hP w w rfl t d d' c c' b a
    (holzerSubsetRep_run hrep hs') (holzerSubsetRep_run hrep hs)
    ⟨δ, hδ, hd'⟩ ⟨δ, hδ, hc'⟩

/-- The target subset and its positions represent precisely the
prefixes one transition later. -/
theorem holzerSubsetRep_step {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} {w : List α} {t : ℕ}
    {S : Finset (Fin q)} {p p' : Fin k → Fin (w.length + 2)}
    (hrep : HolzerSubsetRep E w t S p)
    (δ : HolzerInstruction α k q) (hδ : E.instructionAt w.length t = some δ)
    (m : Fin k → HolzerDir)
    (hm : HolzerSubsetMotion δ S (fun i => HolzerRead w (p i)) m)
    (hpos : ∀ i, Int.ofNat (p' i).val = Int.ofNat (p i).val + HolzerOffset (m i)) :
    HolzerSubsetRep E w (t+1)
      (holzerSubsetTargets δ S (fun i => HolzerRead w (p i))) p' := by
  have hreach (z : Fin q)
      (hz : z ∈ holzerSubsetTargets δ S (fun i => HolzerRead w (p i))) :
      HolzerRun E w (t+1) (⟨z,p'⟩ : HolzerConfig k q w.length) := by
    obtain ⟨s, hs, a, ha, he⟩ := (holzer_mem_subsetTargets δ S _ z).mp hz
    refine ⟨⟨s,p⟩, holzerSubsetRep_run hrep hs, a, δ, hδ, ha, he.symm, ?_⟩
    intro i
    have hma := hm.2 s hs a ha
    change Int.ofNat (p' i).val = Int.ofNat (p i).val + HolzerOffset (a.2 i)
    rw [hma]
    exact hpos i
  constructor
  · obtain ⟨s, hs, a, ha, _⟩ := hm.1
    exact ⟨⟨a.1,p'⟩, hreach a.1
      ((holzer_mem_subsetTargets δ S _ a.1).mpr ⟨s,hs,a,ha,rfl⟩)⟩
  · intro c
    constructor
    · rintro ⟨d, hd, a, η, hη, ha, hstate, hmove⟩
      have he : η = δ := Option.some.inj (hη.symm.trans hδ)
      subst η
      obtain ⟨hs, hp⟩ := (hrep.2 d).mp hd
      have hen : HolzerEnabled δ d.state (fun i => HolzerRead w (p i)) a := by
        change HolzerEnabled δ d.state (fun i => HolzerRead w (d.pos i)) a at ha
        rw [hp] at ha
        exact ha
      refine ⟨(holzer_mem_subsetTargets δ S _ c.state).mpr
        ⟨d.state,hs,a,hen,hstate.symm⟩, ?_⟩
      funext i
      apply Fin.ext
      have hma := hm.2 d.state hs a hen
      have hi := hmove i
      rw [hp, hma] at hi
      have hj := hpos i
      simp only [Int.ofNat_eq_natCast] at hi hj
      omega
    · rintro ⟨hs, hp⟩
      cases c with
      | mk z u =>
          change u = p' at hp
          subst u
          exact hreach z hs

/-- At a represented configuration, lack of enabled local actions
is equivalent to blocking the timed execution at that slot. -/
theorem holzerBlocked_iff_no_action {α : Type} {k q : ℕ}
    {E : HolzerExecution α k q} {w : List α} {t : ℕ}
    (c : HolzerConfig k q w.length)
    (δ : HolzerInstruction α k q) (hδ : E.instructionAt w.length t = some δ) :
    HolzerBlocked E w t c ↔
      ¬ ∃ a, HolzerEnabled δ c.state (HolzerObserve w c) a := by
  constructor
  · rintro hb ⟨a, ha⟩
    obtain ⟨d, hd⟩ := HolzerLocalStep_exists δ w c a ha
    exact hb d ⟨a,δ,hδ,hd⟩
  · intro hn d hd
    obtain ⟨a, η, hη, ha, _, _⟩ := hd
    have he : η = δ := Option.some.inj (hη.symm.trans hδ)
    subst η
    exact hn ⟨a,ha⟩

/-- A single-valued subset instruction, disabled on incompatible
motion vectors as well as on empty action sets. -/
noncomputable def holzerSubsetInstruction {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) : HolzerInstruction α k (HolzerSubsetSize q) := by
  classical
  exact fun s v =>
    if h : ∃ m, HolzerSubsetMotion δ ((holzerSubsetCode q).symm s) v m then
      {((holzerSubsetCode q) (holzerSubsetTargets δ ((holzerSubsetCode q).symm s) v),
        Classical.choose h)}
    else ∅

theorem holzerSubsetInstruction_enabled {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (s : Fin (HolzerSubsetSize q))
    (v : HolzerView α k) (a : HolzerAction k (HolzerSubsetSize q)) :
    HolzerEnabled (holzerSubsetInstruction δ) s v a ↔
      a.1 = (holzerSubsetCode q) (holzerSubsetTargets δ ((holzerSubsetCode q).symm s) v) ∧
        HolzerSubsetMotion δ ((holzerSubsetCode q).symm s) v a.2 := by
  classical
  unfold HolzerEnabled
  unfold holzerSubsetInstruction
  split
  · rename_i hm
    constructor
    · rintro ⟨ha, _⟩
      have he := Finset.mem_singleton.mp ha
      subst a
      exact ⟨rfl, Classical.choose_spec hm⟩
    · rintro ⟨hs, ha⟩
      refine ⟨Finset.mem_singleton.mpr ?_, holzerSubsetMotion_legal ha⟩
      exact Prod.ext hs (holzerSubsetMotion_unique ha (Classical.choose_spec hm))
  · rename_i hn
    constructor
    · rintro ⟨ha, _⟩
      exact (Finset.notMem_empty a ha).elim
    · rintro ⟨_, ha⟩
      exact (hn ⟨a.2,ha⟩).elim

theorem holzerSubsetInstruction_deterministic {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) :
    HolzerDeterministic (holzerSubsetInstruction δ) := by
  intro s v a b ha hb
  obtain ⟨ha', hma⟩ := (holzerSubsetInstruction_enabled δ s v a).mp ha
  obtain ⟨hb', hmb⟩ := (holzerSubsetInstruction_enabled δ s v b).mp hb
  exact Prod.ext (ha'.trans hb'.symm) (holzerSubsetMotion_unique hma hmb)

theorem holzerSubsetInstruction_oneWay {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (h : HolzerOneWay δ) :
    HolzerOneWay (holzerSubsetInstruction δ) := by
  intro s v a ha i
  have hm := ((holzerSubsetInstruction_enabled δ s v a).mp ha).2
  obtain ⟨x,_hx,b,hb,he⟩ := hm.1
  rw [← he]
  exact h x v b hb i

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzer_mem_subsetTargets
#print axioms Agafonov.Holzer.holzerSubsetMotion_unique
#print axioms Agafonov.Holzer.holzerSubsetMotion_legal
#print axioms Agafonov.Holzer.holzerObserve_pos
#print axioms Agafonov.Holzer.holzerSubsetRep_initial
#print axioms Agafonov.Holzer.holzerSubsetRep_run
#print axioms Agafonov.Holzer.holzerSubsetRep_motion
#print axioms Agafonov.Holzer.holzerSubsetRep_step
#print axioms Agafonov.Holzer.holzerBlocked_iff_no_action
#print axioms Agafonov.Holzer.holzerSubsetInstruction_enabled
#print axioms Agafonov.Holzer.holzerSubsetInstruction_deterministic
#print axioms Agafonov.Holzer.holzerSubsetInstruction_oneWay
