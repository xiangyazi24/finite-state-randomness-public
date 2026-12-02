import Agafonov.Holzer.ComplexityStatement
import Agafonov.Holzer.BranchingProgramProof
import Agafonov.Holzer.SubsetKernel
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# Uniform machines as polynomial nonuniform machines

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), §2 and Corollary 16.
A shortest run to a configuration has no repeated configurations.
The simulator executes the uniform instruction with stationary padding
at blocked entries, then checks blockedness at the last slot. It
preserves the original control states, heads, and accepting states.
-/

namespace Agafonov.Holzer

noncomputable section

private theorem uniform_slot_step {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (δ : HolzerInstruction α k q)
    (h : E.instructionAt w.length t = some δ)
    (c d : HolzerConfig k q w.length) :
    HolzerStep E w t c d ↔ ∃ a, HolzerLocalStep δ w c a d := by
  constructor
  · rintro ⟨a,η,hη,ha⟩
    have he := Option.some.inj (hη.symm.trans h)
    subst η
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,δ,h,ha⟩

private theorem uniform_step_time {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (s t : ℕ)
    (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerUniformExecution M) w s c d ↔
      HolzerStep (HolzerUniformExecution M) w t c d :=
  (uniform_slot_step (HolzerUniformExecution M) w s M.instruction rfl c d).trans
    (uniform_slot_step (HolzerUniformExecution M) w t M.instruction rfl c d).symm

private theorem uniform_blocked_time {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (s t : ℕ)
    (c : HolzerConfig k q w.length) :
    HolzerBlocked (HolzerUniformExecution M) w s c ↔
      HolzerBlocked (HolzerUniformExecution M) w t c := by
  constructor
  · intro h d hd
    exact h d ((uniform_step_time M w s t c d).mpr hd)
  · intro h d hd
    exact h d ((uniform_step_time M w s t c d).mp hd)

private def uniformBudget (k q n : ℕ) : ℕ :=
  q*(n+2)^k

/-- Each time along a shortest prefix is itself the least reaching time
of its configuration. This proves the no-repetition property without
requiring a separately chosen infinite trajectory (Holzer, §2). -/
private theorem uniform_shortest_prefix {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerUniformExecution M) w t c)
    (hm : ∀ s, HolzerRun (HolzerUniformExecution M) w s c → t ≤ s) :
    ∀ i ≤ t, ∃ d : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w i d ∧
      ∀ s, HolzerRun (HolzerUniformExecution M) w s d → i ≤ s := by
  induction t generalizing c with
  | zero =>
      intro i hi
      have he : i = 0 := by omega
      subst i
      exact ⟨c,hr,hm⟩
  | succ t ih =>
      intro i hi
      by_cases he : i = t+1
      · subst i
        exact ⟨c,hr,hm⟩
      · obtain ⟨p,hp,hstep⟩ := hr
        have hmin (s : ℕ) (hs : HolzerRun (HolzerUniformExecution M) w s p) :
            t ≤ s := by
          have hrun : HolzerRun (HolzerUniformExecution M) w (s+1) c :=
            ⟨p,hs,(uniform_step_time M w t s p c).mp hstep⟩
          have hh := hm (s+1) hrun
          omega
        exact ih p hp hmin i (by omega)

/-- Every reachable configuration has a run of length strictly below
the number of configuration slots, even for a nondeterministic machine
with cycles (Holzer, §2; finite configuration graph in Lemma 12). -/
private theorem uniform_run_bounded {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α)
    (c : HolzerConfig k q w.length)
    (hex : ∃ t, HolzerRun (HolzerUniformExecution M) w t c) :
    ∃ t < uniformBudget k q w.length,
      HolzerRun (HolzerUniformExecution M) w t c := by
  classical
  let t := Nat.find hex
  have hr : HolzerRun (HolzerUniformExecution M) w t c := Nat.find_spec hex
  have hm (s : ℕ) (hs : HolzerRun (HolzerUniformExecution M) w s c) : t ≤ s :=
    Nat.find_min' hex hs
  have hprefix (i : Fin (t+1)) :
      ∃ d : HolzerConfig k q w.length,
        HolzerRun (HolzerUniformExecution M) w i.val d ∧
        ∀ s, HolzerRun (HolzerUniformExecution M) w s d → i.val ≤ s :=
    uniform_shortest_prefix M w t c hr hm i.val (by have hh := i.isLt; omega)
  let f : Fin (t+1) → HolzerConfig k q w.length :=
    fun i => Classical.choose (hprefix i)
  have hf (i : Fin (t+1)) :
      HolzerRun (HolzerUniformExecution M) w i.val (f i) ∧
      ∀ s, HolzerRun (HolzerUniformExecution M) w s (f i) → i.val ≤ s :=
    Classical.choose_spec (hprefix i)
  have hinj : Function.Injective (fun i : Fin (t+1) => programSlot (f i)) := by
    intro i j hij
    have he : f i = f j := (programSlot_equiv k q w.length).injective hij
    apply Fin.ext
    apply le_antisymm
    · apply (hf i).2 j.val
      rw [he]
      exact (hf j).1
    · apply (hf j).2 i.val
      rw [← he]
      exact (hf i).1
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin,programSlot_card] at hc
  refine ⟨t,?_,hr⟩
  change t < q*(w.length+2)^k
  omega

private def uniformIdleAction {k q : ℕ} (s : Fin q) : HolzerAction k q :=
  (s,fun _ => HolzerDir.stay)

private theorem uniform_idle_legal {α : Type} {k q : ℕ}
    (s : Fin q) (v : HolzerView α k) :
    HolzerLegal v (uniformIdleAction (k := k) s).2 := by
  intro i
  constructor
  · intro _ h
    cases h
  · intro _ h
    cases h

private def uniformIdleTable {α : Type} {k q : ℕ} :
    HolzerInstruction α k q := by
  classical
  exact fun s _ => {uniformIdleAction s}

private theorem uniform_idle_enabled {α : Type} {k q : ℕ}
    (s : Fin q) (v : HolzerView α k) (a : HolzerAction k q) :
    HolzerEnabled uniformIdleTable s v a ↔ a = uniformIdleAction s := by
  classical
  constructor
  · intro h
    have hm := h.1
    change a ∈ ({uniformIdleAction s} : Finset (HolzerAction k q)) at hm
    exact Finset.mem_singleton.mp hm
  · intro h
    subst a
    exact ⟨Finset.mem_singleton_self _,uniform_idle_legal s v⟩

private theorem uniform_idle_step {α : Type} {k q : ℕ}
    (w : List α) (c d : HolzerConfig k q w.length) :
    (∃ a, HolzerLocalStep uniformIdleTable w c a d) ↔ d = c := by
  constructor
  · rintro ⟨a,ha,hs,hp⟩
    have he := (uniform_idle_enabled c.state (HolzerObserve w c) a).mp ha
    subst a
    apply (programSlot_equiv k q w.length).injective
    apply Prod.ext
    · exact hs
    · funext i
      apply Fin.ext
      change (d.pos i).val = (c.pos i).val
      have hi := hp i
      change Int.ofNat (d.pos i).val =
        Int.ofNat (c.pos i).val + HolzerOffset .stay at hi
      simp only [HolzerOffset,add_zero,Int.ofNat_eq_natCast] at hi
      omega
  · intro h
    subst d
    refine ⟨uniformIdleAction c.state,
      (uniform_idle_enabled c.state (HolzerObserve w c) _).mpr rfl,rfl,?_⟩
    intro i
    change Int.ofNat (c.pos i).val =
      Int.ofNat (c.pos i).val + HolzerOffset .stay
    simp [HolzerOffset]

/-- If simulation is permitted, nonblocked entries execute the original
actions. Otherwise such entries are disabled. In either instruction,
a genuinely blocked entry has exactly one stationary action (Holzer, §2).
The second instruction is a terminal blockedness test. -/
private def uniformTable {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (permit : Bool) :
    HolzerInstruction α k q := by
  classical
  exact fun s v =>
    if ∃ a, HolzerEnabled δ s v a then
      if permit then δ s v else ∅
    else uniformIdleTable s v

private theorem uniform_enabled_congr {α : Type} {k q : ℕ}
    {δ η : HolzerInstruction α k q} (s : Fin q) (v : HolzerView α k)
    (a : HolzerAction k q) (h : δ s v = η s v) :
    HolzerEnabled δ s v a ↔ HolzerEnabled η s v a := by
  unfold HolzerEnabled
  rw [h]

private theorem uniform_table_enabled {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (permit : Bool)
    (s : Fin q) (v : HolzerView α k) (a : HolzerAction k q) :
    HolzerEnabled (uniformTable δ permit) s v a ↔
      (permit = true ∧ HolzerEnabled δ s v a) ∨
      ((¬ ∃ b, HolzerEnabled δ s v b) ∧ a = uniformIdleAction s) := by
  classical
  by_cases he : ∃ b, HolzerEnabled δ s v b
  · cases permit with
    | false =>
        have ht : uniformTable δ false s v = ∅ := by
          simp [uniformTable,he]
        change (a ∈ uniformTable δ false s v ∧ HolzerLegal v a.2) ↔ _
        rw [ht]
        simp [he]
    | true =>
        have ht : uniformTable δ true s v = δ s v := by
          simp [uniformTable,he]
        rw [uniform_enabled_congr (δ := uniformTable δ true) (η := δ) s v a ht]
        simp [he]
  · have ht : uniformTable δ permit s v = uniformIdleTable s v := by
      simp [uniformTable,he]
    rw [uniform_enabled_congr (δ := uniformTable δ permit) (η := uniformIdleTable) s v a ht,
      uniform_idle_enabled]
    have hn : ¬ HolzerEnabled δ s v a := fun ha => he ⟨a,ha⟩
    simp [he,hn]

private theorem uniform_table_det {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (permit : Bool)
    (hd : HolzerDeterministic δ) : HolzerDeterministic (uniformTable δ permit) := by
  intro s v a b ha hb
  rcases (uniform_table_enabled δ permit s v a).mp ha with ⟨_,ha⟩ | ⟨hna,ha⟩
  · rcases (uniform_table_enabled δ permit s v b).mp hb with ⟨_,hb⟩ | ⟨hnb,_⟩
    · exact hd s v a b ha hb
    · exact (hnb ⟨a,ha⟩).elim
  · rcases (uniform_table_enabled δ permit s v b).mp hb with ⟨_,hb⟩ | ⟨_,hb⟩
    · exact (hna ⟨b,hb⟩).elim
    · exact ha.trans hb.symm

private theorem uniform_table_oneWay {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (permit : Bool)
    (hw : HolzerOneWay δ) : HolzerOneWay (uniformTable δ permit) := by
  intro s v a ha i
  rcases (uniform_table_enabled δ permit s v a).mp ha with ⟨_,ha⟩ | ⟨_,he⟩
  · exact hw s v a ha i
  · subst a
    intro h
    cases h

private theorem uniform_table_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (permit : Bool) (w : List α) (t : ℕ)
    (c d : HolzerConfig k q w.length) :
    (∃ a, HolzerLocalStep (uniformTable M.instruction permit) w c a d) ↔
      (permit = true ∧ HolzerStep (HolzerUniformExecution M) w t c d) ∨
      (HolzerBlocked (HolzerUniformExecution M) w t c ∧ d = c) := by
  have hb := holzerBlocked_iff_no_action
    (E := HolzerUniformExecution M) (w := w) (t := t) c M.instruction rfl
  have hu := uniform_slot_step (HolzerUniformExecution M) w t M.instruction rfl c d
  constructor
  · rintro ⟨a,ha,hs,hp⟩
    rcases (uniform_table_enabled M.instruction permit c.state
      (HolzerObserve w c) a).mp ha with ⟨he,ha⟩ | ⟨hn,he⟩
    · exact Or.inl ⟨he,hu.mpr ⟨a,ha,hs,hp⟩⟩
    · have hi := (uniform_idle_enabled c.state (HolzerObserve w c) a).mpr he
      exact Or.inr ⟨hb.mpr hn,(uniform_idle_step w c d).mp ⟨a,hi,hs,hp⟩⟩
  · rintro (⟨he,hstep⟩ | ⟨hblock,hd⟩)
    · obtain ⟨a,ha,hs,hp⟩ := hu.mp hstep
      exact ⟨a,(uniform_table_enabled M.instruction permit c.state
        (HolzerObserve w c) a).mpr (Or.inl ⟨he,ha⟩),hs,hp⟩
    · obtain ⟨a,ha,hs,hp⟩ := (uniform_idle_step w c d).mpr hd
      have he := (uniform_idle_enabled c.state (HolzerObserve w c) a).mp ha
      exact ⟨a,(uniform_table_enabled M.instruction permit c.state
        (HolzerObserve w c) a).mpr (Or.inr ⟨hb.mp hblock,he⟩),hs,hp⟩

/-- The configuration budget plus the blockedness test is polynomial
in the input length, including length zero (Holzer, Corollary 16). -/
private def uniformSimulator {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerNonuniformMachine α k q where
  start := M.start
  final := M.final
  program n := List.replicate (uniformBudget k q n) (uniformTable M.instruction true) ++
    [uniformTable M.instruction false]
  polynomial := by
    refine ⟨q*2^k+1,k,by omega,?_⟩
    intro n
    simp only [List.length_append,List.length_replicate,List.length_singleton,uniformBudget]
    have hp : (n+2)^k ≤ 2^k*(n+1)^k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have hone : 1 ≤ (n+1)^k := pow_pos (Nat.succ_pos n) _
    calc
      _ ≤ q*(2^k*(n+1)^k)+(n+1)^k :=
        Nat.add_le_add (Nat.mul_le_mul_left q hp) hone
      _ = _ := by ring

private theorem uniform_simulator_length {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (n : ℕ) :
    ((uniformSimulator M).program n).length = uniformBudget k q n+1 := by
  simp [uniformSimulator]

private theorem uniform_simulator_det {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (h : HolzerDeterministic M.instruction) :
    HolzerNuDeterministic (uniformSimulator M) := by
  intro n δ hδ
  change δ ∈ List.replicate (uniformBudget k q n) (uniformTable M.instruction true) ++
    [uniformTable M.instruction false] at hδ
  rcases List.mem_append.mp hδ with hp | ht
  · have he := List.eq_of_mem_replicate hp
    subst δ
    exact uniform_table_det M.instruction true h
  · have he := List.mem_singleton.mp ht
    subst δ
    exact uniform_table_det M.instruction false h

private theorem uniform_simulator_oneWay {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (h : HolzerOneWay M.instruction) :
    HolzerNuOneWay (uniformSimulator M) := by
  intro n δ hδ
  change δ ∈ List.replicate (uniformBudget k q n) (uniformTable M.instruction true) ++
    [uniformTable M.instruction false] at hδ
  rcases List.mem_append.mp hδ with hp | ht
  · have he := List.eq_of_mem_replicate hp
    subst δ
    exact uniform_table_oneWay M.instruction true h
  · have he := List.mem_singleton.mp ht
    subst δ
    exact uniform_table_oneWay M.instruction false h

private theorem uniform_simulation_slot {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (n t : ℕ) (ht : t < uniformBudget k q n) :
    (HolzerNonuniformExecution (uniformSimulator M)).instructionAt n t =
      some (uniformTable M.instruction true) := by
  change (List.replicate (uniformBudget k q n) (uniformTable M.instruction true) ++
    [uniformTable M.instruction false])[t]? = _
  have hlt : t < (List.replicate (uniformBudget k q n)
      (uniformTable M.instruction true)).length := by
    rw [List.length_replicate]
    exact ht
  rw [List.getElem?_append_left hlt]
  exact List.getElem?_replicate_of_lt ht

private theorem uniform_terminal_slot {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (n : ℕ) :
    (HolzerNonuniformExecution (uniformSimulator M)).instructionAt n (uniformBudget k q n) =
      some (uniformTable M.instruction false) := by
  change (List.replicate (uniformBudget k q n) (uniformTable M.instruction true) ++
    [uniformTable M.instruction false])[uniformBudget k q n]? = _
  have hle : (List.replicate (uniformBudget k q n)
      (uniformTable M.instruction true)).length ≤ uniformBudget k q n := by
    rw [List.length_replicate]
  rw [List.getElem?_append_right hle,List.length_replicate,Nat.sub_self]
  rfl

private theorem uniform_simulation_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (ht : t < uniformBudget k q w.length) (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerNonuniformExecution (uniformSimulator M)) w t c d ↔
      HolzerStep (HolzerUniformExecution M) w t c d ∨
      (HolzerBlocked (HolzerUniformExecution M) w t c ∧ d = c) := by
  have h := (uniform_slot_step (HolzerNonuniformExecution (uniformSimulator M))
    w t (uniformTable M.instruction true) (uniform_simulation_slot M w.length t ht) c d).trans
    (uniform_table_step M true w t c d)
  constructor
  · intro hs
    rcases h.mp hs with ⟨_,hs⟩ | hs
    · exact Or.inl hs
    · exact Or.inr hs
  · rintro (hs | hs)
    · exact h.mpr (Or.inl ⟨rfl,hs⟩)
    · exact h.mpr (Or.inr hs)

private theorem uniform_terminal_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (c d : HolzerConfig k q w.length) :
    HolzerStep (HolzerNonuniformExecution (uniformSimulator M)) w
      (uniformBudget k q w.length) c d ↔
      HolzerBlocked (HolzerUniformExecution M) w (uniformBudget k q w.length) c ∧ d = c := by
  have h := (uniform_slot_step (HolzerNonuniformExecution (uniformSimulator M))
    w (uniformBudget k q w.length) (uniformTable M.instruction false)
    (uniform_terminal_slot M w.length) c d).trans
    (uniform_table_step M false w (uniformBudget k q w.length) c d)
  constructor
  · intro hs
    rcases h.mp hs with ⟨he,_⟩ | hs
    · cases he
    · exact hs
  · intro hs
    exact h.mpr (Or.inr hs)

private theorem uniform_run_lift {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (ht : t ≤ uniformBudget k q w.length) (c : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerUniformExecution M) w t c) :
    HolzerRun (HolzerNonuniformExecution (uniformSimulator M)) w t c := by
  induction t generalizing c with
  | zero => exact hr
  | succ t ih =>
      obtain ⟨p,hp,hstep⟩ := hr
      exact ⟨p,ih (by omega) p hp,
        (uniform_simulation_step M w t (by omega) p c).mpr (Or.inl hstep)⟩

/-- Erase the stationary padding steps. Every configuration in the
simulation prefix is reachable in the original uniform machine. -/
private theorem uniform_run_erase {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (ht : t ≤ uniformBudget k q w.length) (c : HolzerConfig k q w.length)
    (hr : HolzerRun (HolzerNonuniformExecution (uniformSimulator M)) w t c) :
    ∃ s ≤ t, HolzerRun (HolzerUniformExecution M) w s c := by
  induction t generalizing c with
  | zero => exact ⟨0,le_rfl,hr⟩
  | succ t ih =>
      obtain ⟨p,hp,hstep⟩ := hr
      obtain ⟨s,hst,hs⟩ := ih (by omega) p hp
      rcases (uniform_simulation_step M w t (by omega) p c).mp hstep with h | ⟨_,he⟩
      · exact ⟨s+1,by omega,p,hs,(uniform_step_time M w t s p c).mp h⟩
      · subst c
        exact ⟨s,by omega,hs⟩

private theorem uniform_run_wait {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (c : HolzerConfig k q w.length)
    (s d : ℕ) (ht : s+d ≤ uniformBudget k q w.length)
    (hr : HolzerRun (HolzerNonuniformExecution (uniformSimulator M)) w s c)
    (hb : HolzerBlocked (HolzerUniformExecution M) w s c) :
    HolzerRun (HolzerNonuniformExecution (uniformSimulator M)) w (s+d) c := by
  induction d with
  | zero => exact hr
  | succ d ih =>
      have hblocked := (uniform_blocked_time M w s (s+d) c).mp hb
      exact ⟨c,ih (by omega),
        (uniform_simulation_step M w (s+d) (by omega) c c).mpr
          (Or.inr ⟨hblocked,rfl⟩)⟩

/-- The blocked-final convention is preserved in both directions.
An accepting run can be shortened, padded, and tested; conversely,
the test establishes actual uniform blockedness (Holzer, §2). -/
private theorem uniform_simulator_accepts {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) :
    HolzerNonuniformAccepts (uniformSimulator M) w ↔ HolzerUniformAccepts M w := by
  constructor
  · rintro ⟨d,hr,hf⟩
    rw [uniform_simulator_length] at hr
    obtain ⟨c,hc,hstep⟩ := hr
    obtain ⟨hb,he⟩ := (uniform_terminal_step M w c d).mp hstep
    subst d
    obtain ⟨s,_,hs⟩ := uniform_run_erase M w (uniformBudget k q w.length) le_rfl c hc
    exact ⟨s,c,⟨hs,(uniform_blocked_time M w (uniformBudget k q w.length) s c).mp hb⟩,hf⟩
  · rintro ⟨t,c,⟨hr,hb⟩,hf⟩
    obtain ⟨s,hsb,hs⟩ := uniform_run_bounded M w c ⟨t,hr⟩
    have hbs := (uniform_blocked_time M w t s c).mp hb
    have hlift := uniform_run_lift M w s hsb.le c hs
    have he : s+(uniformBudget k q w.length-s) = uniformBudget k q w.length := by
      omega
    have hwait := uniform_run_wait M w c s (uniformBudget k q w.length-s)
      (by rw [he]) hlift hbs
    rw [he] at hwait
    have hbt := (uniform_blocked_time M w s (uniformBudget k q w.length) c).mp hbs
    refine ⟨c,?_,hf⟩
    rw [uniform_simulator_length]
    exact ⟨c,hwait,(uniform_terminal_step M w c c).mpr ⟨hbt,rfl⟩⟩

/-- Holzer, Corollary 16: ordinary uniform machines embed in polynomial
nonuniform machines with the same number of heads and both flags
unchanged. The last slot checks blockedness, not just the state. -/
theorem HolzerUniformToNonuniformStatement_holds : HolzerUniformToNonuniformStatement := by
  intro k det oneWay L h
  obtain ⟨hfin,hne,hk,q,M,hd,hw,hL⟩ := h
  refine ⟨hfin,hne,hk,q,uniformSimulator M,
    fun he => uniform_simulator_det M (hd he),
    fun he => uniform_simulator_oneWay M (hw he),?_⟩
  rw [← hL]
  ext w
  exact uniform_simulator_accepts M w

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.HolzerUniformToNonuniformStatement_holds
