module
public import Agafonov.Holzer.AdviceScheduledSlots
public import Agafonov.Holzer.HeadsTrackCore
@[expose] public section

/-!
# Semantic and graph width in configuration programs

Holzer (2002), Theorem 8. A candidate-configuration program on the actual
input can have many graph-reachable and graph-co-reachable slots even
when all genuine prefixes have a common head position. The spurious
paths use contradictory observations of the same input variable.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

/-- A configuration or one of the two absorbing verdicts. -/
abbrev PruningSlot (k q n : ℕ) := HolzerConfig k q n ⊕ Bool

/-- The actual-input edge predicate. A live source either makes a
legal transition or, if blocked, enters its verdict slot. -/
def pruningStep {k q n : ℕ} (M : HolzerMachine Bool k q) (x : Fin n → Bool) :
    PruningSlot k q n → PruningSlot k q n → Prop
  | .inl c, .inl d => ∃ a,
      HolzerEnabled M.instruction c.state (adviceView c.pos (adviceBit x c.pos)) a ∧
      d.state = a.1 ∧ ∀ i, Int.ofNat (d.pos i).val =
        Int.ofNat (c.pos i).val + HolzerOffset (a.2 i)
  | .inl c, .inr b =>
      (¬ ∃ a, HolzerEnabled M.instruction c.state (adviceView c.pos (adviceBit x c.pos)) a) ∧
      b = decide (c.state ∈ M.final)
  | .inr b, .inr b' => b' = b
  | .inr _, .inl _ => False

/-- Forget the edge labels, not the individual realizability of an edge. -/
def pruningGraphEdge {k q n : ℕ} (M : HolzerMachine Bool k q)
    (s z : PruningSlot k q n) : Prop :=
  ∃ x : Fin n → Bool, pruningStep M x s z

/-- Paths of exactly the specified length in the given edge relation. -/
def pruningPath {S : Type} (E : S → S → Prop) : ℕ → S → S → Prop
  | 0, s, z => z = s
  | t + 1, s, z => ∃ u, pruningPath E t s u ∧ E u z

private theorem pruningPath_append {S : Type} {E : S → S → Prop}
    {t u : ℕ} {s v z : S} (h₁ : pruningPath E t s v)
    (h₂ : pruningPath E u v z) : pruningPath E (t+u) s z := by
  induction u generalizing z with
  | zero =>
    change z = v at h₂
    subst z
    exact h₁
  | succ u ih =>
    obtain ⟨r,hr,he⟩ := h₂
    exact ⟨r,ih (z := r) hr,he⟩

private theorem pruningPath_single {S : Type} {E : S → S → Prop} {s z : S}
    (h : E s z) : pruningPath E 1 s z := ⟨s,rfl,h⟩

private theorem pruningPath_loop {S : Type} {E : S → S → Prop} {s : S}
    (h : E s s) (t : ℕ) : pruningPath E t s s := by
  induction t with
  | zero => rfl
  | succ t ih => exact ⟨s,ih,h⟩

/-- On one fixed word, remaining in live slots is exactly a real run;
previous observations cannot change between successive edges. -/
theorem pruningPath_live_iff {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool)
    (t : ℕ) (c : HolzerConfig k q w.length) :
    pruningPath (pruningStep M (HolzerBPInput w)) t (.inl (HolzerInitial M.start)) (.inl c) ↔
    HolzerRun (HolzerUniformExecution M) w t c := by
  induction t generalizing c with
  | zero =>
    simp [pruningPath,HolzerRun,HolzerUniformExecution]
  | succ t ih =>
    constructor
    · rintro ⟨u,hu,he⟩
      cases u with
      | inr b => exact False.elim he
      | inl d =>
        refine ⟨d,(ih d).mp hu,(Logspace.heads_uniform_step M w t d c).mpr ?_⟩
        change ∃ a, HolzerEnabled M.instruction d.state
          (adviceView d.pos (adviceBit (HolzerBPInput w) d.pos)) a ∧ _ at he
        rw [advice_view_actual] at he
        exact he
    · rintro ⟨d,hd,he⟩
      refine ⟨.inl d,(ih d).mpr hd,?_⟩
      change ∃ a, HolzerEnabled M.instruction d.state
        (adviceView d.pos (adviceBit (HolzerBPInput w) d.pos)) a ∧ _
      rw [advice_view_actual]
      exact (Logspace.heads_uniform_step M w t d c).mp he

/-- The edge entering a verdict is exactly a blocked configuration
with the corresponding accepting or rejecting state. -/
theorem pruningStep_latch_iff {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool)
    (t : ℕ) (c : HolzerConfig k q w.length) (b : Bool) :
    pruningStep M (HolzerBPInput w) (.inl c) (.inr b) ↔
      HolzerBlocked (HolzerUniformExecution M) w t c ∧ b = decide (c.state ∈ M.final) := by
  change ((¬ ∃ a, HolzerEnabled M.instruction c.state
    (adviceView c.pos (adviceBit (HolzerBPInput w) c.pos)) a) ∧
      b = decide (c.state ∈ M.final)) ↔ _
  rw [advice_view_actual,Logspace.heads_uniform_blocked]

/-- The accepting or rejecting verdict at time T is precisely a
matching blocked finite prefix strictly before T. -/
theorem pruningPath_verdict_iff {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool)
    (T : ℕ) (b : Bool) :
    pruningPath (pruningStep M (HolzerBPInput w)) T
      (.inl (HolzerInitial M.start)) (.inr b) ↔
      ∃ t < T, ∃ c : HolzerConfig k q w.length,
        HolzerMaximalFinite (HolzerUniformExecution M) w t c ∧ b = decide (c.state ∈ M.final) := by
  induction T with
  | zero => simp [pruningPath]
  | succ T ih =>
    constructor
    · rintro ⟨u,hu,he⟩
      cases u with
      | inl c =>
        have hb := (pruningStep_latch_iff M w T c b).mp he
        exact ⟨T,by omega,c,⟨(pruningPath_live_iff M w T c).mp hu,hb.1⟩,hb.2⟩
      | inr b' =>
        change b = b' at he
        subst b'
        obtain ⟨t,ht,c,hc,hb⟩ := ih.mp hu
        exact ⟨t,by omega,c,hc,hb⟩
    · rintro ⟨t,ht,c,hc,hb⟩
      by_cases he : t = T
      · subst t
        exact ⟨.inl c,(pruningPath_live_iff M w T c).mpr hc.1,
          (pruningStep_latch_iff M w T c b).mpr ⟨hc.2,hb⟩⟩
      · exact ⟨.inr b,ih.mpr ⟨t,by omega,c,hc,hb⟩,rfl⟩

/-- The configuration-count cutoff suffices to detect either finite
verdict. The shortest-path bound does not require determinism. -/
theorem pruningPath_cutoff_verdict_iff {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (b : Bool) :
    pruningPath (pruningStep M (HolzerBPInput w)) (q * (w.length+2)^k)
      (.inl (HolzerInitial M.start)) (.inr b) ↔
      ∃ t, ∃ c : HolzerConfig k q w.length,
        HolzerMaximalFinite (HolzerUniformExecution M) w t c ∧ b = decide (c.state ∈ M.final) := by
  rw [pruningPath_verdict_iff]
  constructor
  · rintro ⟨t,_,c,hc,hb⟩
    exact ⟨t,c,hc,hb⟩
  · rintro ⟨t,c,hc,hb⟩
    obtain ⟨u,hu,hr⟩ := Logspace.heads_run_short M w c ⟨t,hc.1⟩
    have hblock := (Logspace.heads_uniform_blocked M w u c).mpr
      ((Logspace.heads_uniform_blocked M w t c).mp hc.2)
    exact ⟨u,hu,c,⟨hr,hblock⟩,hb⟩

/-- Acceptance at the cutoff uses only the accepting latch; reaching
an active final configuration, or merely remaining live, does not accept. -/
theorem pruningPath_accepts_iff {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool) :
    pruningPath (pruningStep M (HolzerBPInput w)) (q * (w.length+2)^k)
      (.inl (HolzerInitial M.start)) (.inr true) ↔ HolzerUniformAccepts M w := by
  rw [pruningPath_cutoff_verdict_iff]
  constructor
  · rintro ⟨t,c,hc,hb⟩
    exact ⟨t,c,hc,of_decide_eq_true hb.symm⟩
  · rintro ⟨t,c,hc,hf⟩
    exact ⟨t,c,hc,(decide_eq_true hf).symm⟩

private theorem pruningRun_unique {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (w : List Bool) (t : ℕ)
    (c d : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c)
    (hr : HolzerRun (HolzerUniformExecution M) w t d) : c = d := by
  induction t generalizing c d with
  | zero => exact hc.trans hr.symm
  | succ t ih =>
    obtain ⟨u,hu,hcu⟩ := hc
    obtain ⟨v,hv,hdv⟩ := hr
    have he := ih u v hu hv
    subst v
    obtain ⟨a,ha⟩ := (Logspace.heads_uniform_step M w t u c).mp hcu
    obtain ⟨b,hb⟩ := (Logspace.heads_uniform_step M w t u d).mp hdv
    have hab := hd _ _ _ _ ha.1 hb.1
    subst b
    have hs : c.state = d.state := ha.2.1.trans hb.2.1.symm
    have hp : c.pos = d.pos := by
      funext i
      apply Fin.ext
      have h₁ := ha.2.2 i
      have h₂ := hb.2.2 i
      exact Int.ofNat.inj (h₁.trans h₂.symm)
    cases c with
    | mk cs cp =>
      cases d with
      | mk ds dp =>
        change cs = ds at hs
        change cp = dp at hp
        subst ds
        subst dp
        rfl

/-- A divergent deterministic computation reaches neither verdict:
its unique actual prefix extends at every time. -/
theorem pruningPath_infinite_no_verdict {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (w : List Bool)
    (r : ℕ → HolzerConfig k q w.length)
    (h : HolzerInfiniteRun (HolzerUniformExecution M) w r) (T : ℕ) (b : Bool) :
    ¬ pruningPath (pruningStep M (HolzerBPInput w)) T
      (.inl (HolzerInitial M.start)) (.inr b) := by
  intro hp
  obtain ⟨t,_,c,hc,_⟩ := (pruningPath_verdict_iff M w T b).mp hp
  have hr (s : ℕ) : HolzerRun (HolzerUniformExecution M) w s (r s) := by
    induction s with
    | zero => exact h.1
    | succ s ih => exact ⟨r s,ih,h.2 s⟩
  have he := pruningRun_unique M hd w t c (r t) hc.1 (hr t)
  subst c
  exact hc.2 (r (t+1)) (h.2 t)

/-- Enter state `s` and move the single head in direction `d`. -/
def pruningAction (s : Fin 3) (d : HolzerDir) : HolzerAction 1 3 :=
  (s,fun _ => d)

/-- The unique enabled action of the pruning machine on a tape symbol, if any. -/
def pruningChoice (s : Fin 3) : HolzerTapeSym Bool → Option (HolzerAction 1 3)
  | .letter false =>
    if s = 0 then some (pruningAction 1 .stay)
    else if s = 2 then some (pruningAction 2 .stay) else none
  | .letter true =>
    if s = 1 then some (pruningAction 2 .stay)
    else if s = 2 then some (pruningAction 2 .right) else none
  | _ => none

/-- The instruction of the pruning machine. -/
def pruningInstruction : HolzerInstruction Bool 1 3 := fun s v =>
  match pruningChoice s (v 0) with
  | none => ∅
  | some a => {a}

/-- A start state stores a zero, the next state can enter the third
state only on a contradictory reread, and that third state can move or
stay on ordinary cells. Only the third state is final. -/
def pruningMachine : HolzerMachine Bool 1 3 := ⟨0,{2},pruningInstruction⟩

private theorem pruningInstruction_mem (s : Fin 3) (v : HolzerView Bool 1)
    (a : HolzerAction 1 3) :
    a ∈ pruningMachine.instruction s v ↔ pruningChoice s (v 0) = some a := by
  change (a ∈ (match pruningChoice s (v 0) with
    | none => ∅ | some a' => {a'})) ↔ _
  cases h : pruningChoice s (v 0) <;> simp [eq_comm]

/-- Every entry has at most one legal action. -/
theorem pruningMachine_deterministic : HolzerDeterministic pruningMachine.instruction := by
  intro s v a b ha hb
  exact Option.some.inj (((pruningInstruction_mem s v a).mp ha.1).symm.trans
    ((pruningInstruction_mem s v b).mp hb.1))

private theorem pruning_step_start (w : List Bool) (t : ℕ)
    {c d : HolzerConfig 1 3 w.length} (hc : c.state = 0)
    (hs : HolzerStep (HolzerUniformExecution pruningMachine) w t c d) :
    d.state = 1 ∧ d.pos = c.pos ∧ HolzerObserve w d 0 = .letter false := by
  obtain ⟨a,ha⟩ := (Logspace.heads_uniform_step pruningMachine w t c d).mp hs
  have hchoice := (pruningInstruction_mem c.state (HolzerObserve w c) a).mp ha.1.1
  rw [hc] at hchoice
  have hread : HolzerObserve w c 0 = .letter false ∧ a = pruningAction 1 .stay := by
    cases h : HolzerObserve w c 0 with
    | left => simp [h,pruningChoice] at hchoice
    | right => simp [h,pruningChoice] at hchoice
    | letter b =>
      cases b with
      | false => exact ⟨rfl, by simpa [h,pruningChoice,eq_comm] using hchoice⟩
      | true => simp [h,pruningChoice] at hchoice
  obtain ⟨hv,rfl⟩ := hread
  have hp : d.pos = c.pos := by
    funext i
    apply Fin.ext
    have hi := ha.2.2 i
    change Int.ofNat (d.pos i).val = Int.ofNat (c.pos i).val + 0 at hi
    exact Int.ofNat.inj (hi.trans (Int.add_zero _))
  refine ⟨ha.2.1,hp,?_⟩
  unfold HolzerObserve at hv ⊢
  rw [hp]
  exact hv

private theorem pruning_step_blocked (w : List Bool) (t : ℕ)
    {c : HolzerConfig 1 3 w.length} (hc : c.state = 1)
    (hv : HolzerObserve w c 0 = .letter false) :
    HolzerBlocked (HolzerUniformExecution pruningMachine) w t c := by
  apply (Logspace.heads_uniform_blocked pruningMachine w t c).mpr
  rintro ⟨a,ha⟩
  have he := (pruningInstruction_mem c.state (HolzerObserve w c) a).mp ha.1
  simp [hc,hv,pruningChoice] at he

private theorem pruning_run_cases (w : List Bool) (t : ℕ) (c : HolzerConfig 1 3 w.length)
    (h : HolzerRun (HolzerUniformExecution pruningMachine) w t c) :
    (t = 0 ∧ c = HolzerInitial 0) ∨
    (t = 1 ∧ c.state = 1 ∧ c.pos = (HolzerInitial (0 : Fin 3) : HolzerConfig 1 3 w.length).pos ∧
      HolzerObserve w c 0 = .letter false) := by
  induction t generalizing c with
  | zero => exact Or.inl ⟨rfl,h⟩
  | succ t ih =>
    obtain ⟨d,hd,hs⟩ := h
    rcases ih d hd with ⟨rfl,rfl⟩ | ⟨_,hc,_,hv⟩
    · obtain ⟨hc,hp,hv⟩ := pruning_step_start w 0 rfl hs
      exact Or.inr ⟨rfl,hc,hp,hv⟩
    · exact False.elim (pruning_step_blocked w t hc hv c hs)

/-- All actual runs are stationary and block by time one. -/
theorem pruningMachine_run_position (w : List Bool) (t : ℕ) (c : HolzerConfig 1 3 w.length)
    (h : HolzerRun (HolzerUniformExecution pruningMachine) w t c) :
    t ≤ 1 ∧ ∀ i, HolzerPositions c i = 1 := by
  rcases pruning_run_cases w t c h with ⟨rfl,rfl⟩ | ⟨rfl,_,hp,_⟩
  · exact ⟨by decide,fun _ => rfl⟩
  · refine ⟨le_rfl,fun i => ?_⟩
    unfold HolzerPositions
    rw [hp]
    rfl

/-- This machine witnesses defined-time positional independence. -/
theorem pruningMachine_definedTime : HolzerP (HolzerUniformExecution pruningMachine) := by
  intro w v _ t c d hc hd
  funext i
  rw [(pruningMachine_run_position w t c hc).2 i,(pruningMachine_run_position v t d hd).2 i]

/-- The pruning-machine configuration with state `s` and head at position `p`. -/
def pruningConfig (n : ℕ) (s : Fin 3) (p : ℕ) (hp : p < n+2) :
    HolzerConfig 1 3 n := ⟨s,fun _ => ⟨p,hp⟩⟩

private theorem pruning_const_view (n : ℕ) (s : Fin 3) {p : ℕ} (hp : p < n+2)
    (h₁ : 0 < p) (h₂ : p ≤ n) (b : Bool) :
    adviceView (pruningConfig n s p hp).pos
      (adviceBit (fun _ => b) (pruningConfig n s p hp).pos) = fun _ => .letter b := by
  funext i
  simp [pruningConfig,adviceView,adviceBit,show p ≠ 0 by omega,
    show p ≠ n+1 by omega,show 0 < p ∧ p < n+1 by omega]

private theorem pruning_letter_stay (n : ℕ) (s r : Fin 3) {p : ℕ} (hp : p < n+2)
    (h₁ : 0 < p) (h₂ : p ≤ n) (b : Bool)
    (h : pruningChoice s (.letter b) = some (pruningAction r .stay)) :
    pruningGraphEdge pruningMachine (.inl (pruningConfig n s p hp))
      (.inl (pruningConfig n r p hp)) := by
  refine ⟨fun _ => b,pruningAction r .stay,?_,rfl,fun _ => ?_⟩
  · change HolzerEnabled pruningMachine.instruction s
      (adviceView (pruningConfig n s p hp).pos
        (adviceBit (fun _ => b) (pruningConfig n s p hp).pos)) _
    rw [pruning_const_view n s hp h₁ h₂ b]
    refine ⟨(pruningInstruction_mem s _ _).mpr h,?_⟩
    intro i
    constructor <;> intro he <;> cases he
  · change Int.ofNat p = Int.ofNat p + 0
    omega

private theorem pruning_right_edge (n p : ℕ) (hp : 0 < p) (hn : p ≤ n) :
    pruningGraphEdge pruningMachine (.inl (pruningConfig n 2 p (by omega)))
      (.inl (pruningConfig n 2 (p+1) (by omega))) := by
  refine ⟨fun _ => true,pruningAction 2 .right,?_,rfl,fun _ => ?_⟩
  · change HolzerEnabled pruningMachine.instruction 2
      (adviceView (pruningConfig n 2 p (by omega)).pos
        (adviceBit (fun _ => true) (pruningConfig n 2 p (by omega)).pos)) _
    rw [pruning_const_view n 2 (by omega) hp hn true]
    refine ⟨(pruningInstruction_mem 2 _ _).mpr (by decide),?_⟩
    intro i
    constructor <;> intro he <;> cases he
  · change ((p+1 : ℕ) : ℤ) = (p : ℤ) + 1
    exact Int.natCast_add p 1

private theorem pruning_right_path (n p r : ℕ) (hp : 0 < p) (hn : p+r ≤ n+1) :
    pruningPath (pruningGraphEdge pruningMachine) r
      (.inl (pruningConfig n 2 p (by omega)))
      (.inl (pruningConfig n 2 (p+r) (by omega))) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact ⟨.inl (pruningConfig n 2 (p+r) (by omega)),ih (by omega),
      pruning_right_edge n (p+r) (by omega) (by omega)⟩

private theorem pruning_latch_edge (n : ℕ) :
    pruningGraphEdge pruningMachine (.inl (pruningConfig n 2 (n+1) (by omega))) (.inr true) := by
  refine ⟨fun _ => false,?_,?_⟩
  swap
  · change true = decide ((2 : Fin 3) ∈ ({2} : Finset (Fin 3)))
    decide
  change ¬ ∃ a, HolzerEnabled pruningMachine.instruction 2
    (adviceView (pruningConfig n 2 (n+1) (by omega)).pos
      (adviceBit (fun _ => false) (pruningConfig n 2 (n+1) (by omega)).pos)) a
  have hv : adviceView (pruningConfig n 2 (n+1) (by omega)).pos
      (adviceBit (fun _ => false) (pruningConfig n 2 (n+1) (by omega)).pos) =
      fun _ => .right := by
    funext i
    simp [pruningConfig,adviceView]
  rw [hv]
  rintro ⟨a,ha⟩
  have h := (pruningInstruction_mem 2 _ a).mp ha.1
  simp [pruningChoice] at h

private theorem pruning_slot_reach (n p : ℕ) (hp : 0 < p) (hn : p ≤ n) :
    pruningPath (pruningGraphEdge pruningMachine) (n+1)
      (.inl (HolzerInitial pruningMachine.start)) (.inl (pruningConfig n 2 p (by omega))) := by
  have h₁ := pruning_letter_stay n 0 1 (p := 1) (by omega) (by omega) (by omega) false (by decide)
  have h₂ := pruning_letter_stay n 1 2 (p := 1) (by omega) (by omega) (by omega) true (by decide)
  have h₃ := pruning_letter_stay n 2 2 (p := 1) (by omega) (by omega) (by omega) false (by decide)
  have hhead := pruningPath_append (pruningPath_append (pruningPath_single h₁)
    (pruningPath_single h₂)) (pruningPath_loop h₃ (n-p))
  have htail := pruning_right_path n 1 (p-1) (by omega) (by omega)
  have he : 1+(p-1) = p := by omega
  -- Match the dependent endpoint by equality of numerical cell addresses.
  have hz : pruningConfig n 2 (1+(p-1)) (by omega) = pruningConfig n 2 p (by omega) := by
    congr 1
  rw [hz] at htail
  have h := pruningPath_append hhead htail
  have ht : 1+1+(n-p)+(p-1) = n+1 := by omega
  rw [ht] at h
  exact h

private theorem pruning_slot_coreach (n p : ℕ) (hp : 0 < p) (hn : p ≤ n) :
    pruningPath (pruningGraphEdge pruningMachine) (3*(n+2)-(n+1))
      (.inl (pruningConfig n 2 p (by omega))) (.inr true) := by
  have hright := pruning_right_path n p (n+1-p) hp (by omega)
  have he : p+(n+1-p) = n+1 := by omega
  have hz : pruningConfig n 2 (p+(n+1-p)) (by omega) = pruningConfig n 2 (n+1) (by omega) := by
    congr 1
  rw [hz] at hright
  have h := pruningPath_append hright (pruningPath_single (pruning_latch_edge n))
  have hloop : pruningGraphEdge pruningMachine (.inr true : PruningSlot 1 3 n) (.inr true) :=
    ⟨fun _ => false,rfl⟩
  have hz := pruningPath_append h (pruningPath_loop hloop (3*(n+2)-(n+1)-(n+1-p+1)))
  have ht : n+1-p+1+(3*(n+2)-(n+1)-(n+1-p+1)) = 3*(n+2)-(n+1) := by omega
  rw [ht] at hz
  exact hz

/-- At exact layer n+1, the graph left after both reachability and
co-reachability pruning contains at least n distinct live slots, all
with the same state and different coordinates. The co-reachability
paths end in the accepting latch at the configuration bound. -/
theorem pruningMachine_linear_graph_width (n : ℕ) :
    ∃ f : Fin n ↪ PruningSlot 1 3 n, ∀ j,
      pruningPath (pruningGraphEdge pruningMachine) (n+1)
        (.inl (HolzerInitial pruningMachine.start)) (f j) ∧
      pruningPath (pruningGraphEdge pruningMachine) (3*(n+2)-(n+1)) (f j) (.inr true) := by
  let f : Fin n → PruningSlot 1 3 n := fun j => .inl (pruningConfig n 2 (j.val+1) (by omega))
  have hf : Function.Injective f := by
    intro j l he
    have h₁ := j.isLt
    have h₂ := l.isLt
    change Sum.inl (pruningConfig n 2 (j.val+1) (by omega)) =
      Sum.inl (pruningConfig n 2 (l.val+1) (by omega)) at he
    have hz := Sum.inl.inj he
    have hv := congrArg (fun c : HolzerConfig 1 3 n => (c.pos 0).val) hz
    apply Fin.ext
    change j.val+1 = l.val+1 at hv
    omega
  refine ⟨⟨f,hf⟩,fun j => ?_⟩
  exact ⟨pruning_slot_reach n (j.val+1) (by omega) (by omega),
    pruning_slot_coreach n (j.val+1) (by omega) (by omega)⟩

/-- No fixed input realizes a path from the initial slot to a live
slot in the third state, at any layer. Thus the retained graph paths
cannot be consistent with a single assignment. -/
theorem pruningMachine_no_actual_third_state (w : List Bool) (t : ℕ)
    (c : HolzerConfig 1 3 w.length) (hc : c.state = 2) :
    ¬ pruningPath (pruningStep pruningMachine (HolzerBPInput w)) t
      (.inl (HolzerInitial pruningMachine.start)) (.inl c) := by
  intro h
  have hr := (pruningPath_live_iff pruningMachine w t c).mp h
  rcases pruning_run_cases w t c hr with ⟨_,rfl⟩ | ⟨_,he,_,_⟩
  · change (0 : Fin 3) = 2 at hc
    exact (by decide : (0 : Fin 3) ≠ 2) hc
  · exact (by decide : (1 : Fin 3) ≠ 2) (he.symm.trans hc)

end Agafonov.Closing.Holzer3
