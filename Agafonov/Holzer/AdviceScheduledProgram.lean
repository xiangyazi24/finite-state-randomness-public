import Agafonov.Holzer.AdviceScheduledSlots
import Agafonov.Holzer.HeadsTrackCore

/-!
# Scheduled uniform machines as constant-width programs

Holzer (2002), Theorem 26 (Petersen), upper inclusion.
The outcome of a blocked configuration is carried to the end of the
branching program. Merely entering an accepting state is insufficient.
The program is built on the entire word before specializing advice.
-/

namespace Agafonov.Holzer

noncomputable section

private def adviceAdvance {k q n : ℕ} (M : HolzerMachine Bool k q)
    (p : AdviceAddress k n) (s : AdviceStatus q)
    (v : AdviceBits k) : AdviceStatus q := by
  classical
  exact match s with
  | .inr b => .inr b
  | .inl r =>
      if h : ∃ a, HolzerEnabled M.instruction r (adviceView p v) a then
        .inl (Classical.choose h).1
      else .inr (decide (r ∈ M.final))

private theorem advice_advance_step {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction) (w : List Bool) (t : ℕ)
    (c d : HolzerConfig k q w.length)
    (hs : HolzerStep (HolzerUniformExecution M) w t c d) :
    adviceAdvance M c.pos (.inl c.state)
      (adviceBit (HolzerBPInput w) c.pos) = .inl d.state := by
  classical
  obtain ⟨a,ha⟩ := (Logspace.heads_uniform_step M w t c d).mp hs
  have he : HolzerEnabled M.instruction c.state
      (adviceView c.pos (adviceBit (HolzerBPInput w) c.pos)) a := by
    rw [advice_view_actual]
    exact ha.1
  have hex : ∃ u, HolzerEnabled M.instruction c.state
      (adviceView c.pos (adviceBit (HolzerBPInput w) c.pos)) u := ⟨a,he⟩
  have hchoose : Classical.choose hex = a :=
    hd _ _ _ _ (Classical.choose_spec hex) he
  simp only [adviceAdvance,dif_pos hex,hchoose,ha.2.1]

private theorem advice_advance_blocked {k q : ℕ}
    (M : HolzerMachine Bool k q) (w : List Bool) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (hb : HolzerBlocked (HolzerUniformExecution M) w t c) :
    adviceAdvance M c.pos (.inl c.state)
      (adviceBit (HolzerBPInput w) c.pos) =
        .inr (decide (c.state ∈ M.final)) := by
  classical
  have hn : ¬ ∃ a, HolzerEnabled M.instruction c.state
      (adviceView c.pos (adviceBit (HolzerBPInput w) c.pos)) a := by
    rw [advice_view_actual]
    exact (Logspace.heads_uniform_blocked M w t c).mp hb
  simp only [adviceAdvance,dif_neg hn]

private def adviceCommit {k q n : ℕ} (M : HolzerMachine Bool k q)
    (p : AdviceAddress k n) : AdviceLayer n (AdviceWork k q) :=
  fun z => .relay (adviceReady (adviceAdvance M p z.1 z.2))

private def adviceMacro {k q n : ℕ} (M : HolzerMachine Bool k q)
    (p : AdviceAddress k n) : List (AdviceLayer n (AdviceWork k q)) :=
  adviceReads p ++ [adviceCommit M p]

private theorem advice_macro_path {k q n : ℕ} (x : Fin n → Bool)
    (M : HolzerMachine Bool k q) (p : AdviceAddress k n)
    (s : AdviceStatus q) (v : AdviceBits k) (z : AdviceWork k q) :
    advicePath x (adviceMacro M p) (s,v) z ↔
      z = adviceReady (adviceAdvance M p s (adviceBit x p)) := by
  unfold adviceMacro
  rw [advice_path_append]
  constructor
  · rintro ⟨u,hu,he⟩
    have h := (advice_reads_path x p s v u).mp hu
    subst u
    exact (advice_path_one x _ _ _).mp he
  · intro h
    exact ⟨(s,adviceBit x p),(advice_reads_path x p s v _).mpr rfl,
      (advice_path_one x _ _ _).mpr h⟩

private theorem advice_macro_length {k q n : ℕ} (M : HolzerMachine Bool k q)
    (p : AdviceAddress k n) : (adviceMacro M p).length = k+1 := by
  simp only [adviceMacro,List.length_append,advice_reads_length,
    List.length_singleton]

private theorem advice_macro_det {k q n : ℕ} (M : HolzerMachine Bool k q)
    (p : AdviceAddress k n) :
    ∀ f ∈ adviceMacro M p, ∀ z, adviceDet (f z) := by
  intro f hf z
  rw [adviceMacro,List.mem_append] at hf
  rcases hf with h | h
  · exact advice_reads_det p f h z
  · have he := List.mem_singleton.mp h
    subst f
    trivial

private def adviceLayers {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n : ℕ) :
    ℕ → List (AdviceLayer n (AdviceWork k q))
  | 0 => []
  | t+1 => adviceLayers M hP n t ++
      adviceMacro M (adviceSchedule M hP n t)

private theorem advice_layers_length {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n t : ℕ) :
    (adviceLayers M hP n t).length = t*(k+1) := by
  induction t with
  | zero => simp [adviceLayers]
  | succ t ih =>
      rw [adviceLayers,List.length_append,ih,advice_macro_length,Nat.succ_mul]

private theorem advice_layers_det {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n t : ℕ) :
    ∀ f ∈ adviceLayers M hP n t, ∀ z, adviceDet (f z) := by
  induction t with
  | zero =>
      intro f hf
      have hn : f ∈ ([] : List (AdviceLayer n (AdviceWork k q))) := hf
      simp at hn
  | succ t ih =>
      intro f hf z
      rw [adviceLayers,List.mem_append] at hf
      exact hf.elim (fun h => ih f h z) (fun h => advice_macro_det _ _ f h z)

/-- Live states certify an actual prefix; a latched verdict certifies
an earlier blocked prefix with that verdict (Holzer, Theorem 26). -/
private def AdviceWitness {k q : ℕ} (M : HolzerMachine Bool k q)
    (w : List Bool) (t : ℕ) : AdviceStatus q → Prop
  | .inl r => ∃ c : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w t c ∧ c.state = r
  | .inr b => ∃ u < t, ∃ c : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w u c ∧
      HolzerBlocked (HolzerUniformExecution M) w u c ∧
      b = decide (c.state ∈ M.final)

private theorem advice_advance_sound {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M))
    (w : List Bool) (t : ℕ) (s : AdviceStatus q)
    (h : AdviceWitness M w t s) :
    AdviceWitness M w (t+1)
      (adviceAdvance M (adviceSchedule M hP w.length t) s
        (adviceBit (HolzerBPInput w) (adviceSchedule M hP w.length t))) := by
  classical
  cases s with
  | inr b =>
      change AdviceWitness M w (t+1) (.inr b)
      obtain ⟨u,hu,c,hc,hb,he⟩ := h
      exact ⟨u,by omega,c,hc,hb,he⟩
  | inl r =>
      obtain ⟨c,hc,hr⟩ := h
      rw [advice_schedule_actual M hP w t c hc,← hr]
      by_cases hb : HolzerBlocked (HolzerUniformExecution M) w t c
      · rw [advice_advance_blocked M w t c hb]
        exact ⟨t,Nat.lt_succ_self t,c,hc,hb,rfl⟩
      · have hex : ∃ d, HolzerStep (HolzerUniformExecution M) w t c d := by
          by_contra hn
          exact hb (fun d hs => hn ⟨d,hs⟩)
        obtain ⟨d,hs⟩ := hex
        rw [advice_advance_step M hd w t c d hs]
        exact ⟨d,⟨c,hc,hs⟩,rfl⟩

private theorem advice_prefix_sound {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M))
    (w : List Bool) (t : ℕ) (z : AdviceWork k q)
    (hz : advicePath (HolzerBPInput w) (adviceLayers M hP w.length t)
      (adviceReady (.inl M.start)) z) :
    AdviceWitness M w t z.1 := by
  induction t generalizing z with
  | zero =>
      change z = adviceReady (.inl M.start) at hz
      subst z
      exact ⟨HolzerInitial M.start,rfl,rfl⟩
  | succ t ih =>
      rw [adviceLayers,advice_path_append] at hz
      obtain ⟨u,hu,hm⟩ := hz
      have hw := ih u hu
      obtain ⟨s,v⟩ := u
      have he := (advice_macro_path (HolzerBPInput w) M
        (adviceSchedule M hP w.length t) s v z).mp hm
      subst z
      exact advice_advance_sound M hd hP w t s hw

private theorem advice_live_path {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M))
    (w : List Bool) (t : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    advicePath (HolzerBPInput w) (adviceLayers M hP w.length t)
      (adviceReady (.inl M.start)) (adviceReady (.inl c.state)) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial M.start at hc
      subst c
      rfl
  | succ t ih =>
      obtain ⟨u,hu,hs⟩ := hc
      rw [adviceLayers,advice_path_append]
      refine ⟨adviceReady (.inl u.state),ih u hu,?_⟩
      apply (advice_macro_path (HolzerBPInput w) M
        (adviceSchedule M hP w.length t) (.inl u.state)
        (adviceClear k) (adviceReady (.inl c.state))).mpr
      rw [advice_schedule_actual M hP w t u hu,
        advice_advance_step M hd w t u c hs]

private theorem advice_accept_prefix {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M)) (w : List Bool)
    (T : ℕ)
    (h : ∃ t < T, ∃ c : HolzerConfig k q w.length,
      HolzerRun (HolzerUniformExecution M) w t c ∧
      HolzerBlocked (HolzerUniformExecution M) w t c ∧ c.state ∈ M.final) :
    advicePath (HolzerBPInput w) (adviceLayers M hP w.length T)
      (adviceReady (.inl M.start)) (adviceReady (.inr true)) := by
  induction T with
  | zero =>
      obtain ⟨t,ht,_⟩ := h
      omega
  | succ T ih =>
      obtain ⟨t,ht,c,hc,hb,hf⟩ := h
      rw [adviceLayers,advice_path_append]
      by_cases hlt : t < T
      · refine ⟨adviceReady (.inr true),ih ⟨t,hlt,c,hc,hb,hf⟩,?_⟩
        exact (advice_macro_path (HolzerBPInput w) M
          (adviceSchedule M hP w.length T) (.inr true)
          (adviceClear k) (adviceReady (.inr true))).mpr rfl
      · have he : t = T := by omega
        subst t
        refine ⟨adviceReady (.inl c.state),advice_live_path M hd hP w T c hc,?_⟩
        apply (advice_macro_path (HolzerBPInput w) M
          (adviceSchedule M hP w.length T) (.inl c.state)
          (adviceClear k) (adviceReady (.inr true))).mpr
        rw [advice_schedule_actual M hP w T c hc,
          advice_advance_blocked M w T c hb]
        simp only [decide_eq_true hf]

/-- The bound is on the shortest accepting prefix, not on every
computation of the machine (Holzer, Theorem 26). -/
def adviceBudget (k q n : ℕ) : ℕ := q*(n+2)^k

/-- The whole-input scheduled branching program
(Holzer, Theorem 26). -/
def adviceScheduledProgram {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n : ℕ) :
    HolzerLayeredProgram n :=
  adviceNumberProgram (adviceLayers M hP n (adviceBudget k q n))
    (adviceReady (.inl M.start))
    (fun z => z.1 = .inr true)

/-- Its width is independent of input length (Holzer, Theorem 26). -/
theorem adviceScheduledProgram_width {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n : ℕ) :
    (adviceScheduledProgram M hP n).width = (q+2)*2^k :=
  adviceWork_card k q

/-- Each macro has k read layers and one update layer
(Holzer, Theorem 26). -/
theorem adviceScheduledProgram_depth {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n : ℕ) :
    (adviceScheduledProgram M hP n).depth = adviceBudget k q n*(k+1) :=
  advice_layers_length M hP n _

/-- All program nodes are deterministic (Holzer, Theorem 26). -/
theorem adviceScheduledProgram_det {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (n : ℕ) :
    HolzerBPDeterministic (adviceScheduledProgram M hP n) :=
  advice_number_det _ _ _ (advice_layers_det M hP n _)

/-- Exhaustion acceptance is exactly blocked-final acceptance of the
source. In particular an active accepting state does not set the
latch (Holzer, Theorem 26). -/
theorem adviceScheduledProgram_accepts {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M)) (w : List Bool) :
    HolzerBPAccepts (adviceScheduledProgram M hP w.length)
      (HolzerBPInput w) ↔ HolzerUniformAccepts M w := by
  rw [adviceScheduledProgram,advice_number_accepts]
  constructor
  · rintro ⟨z,hz,hf⟩
    have he := advice_prefix_sound M hd hP w _ z hz
    change z.1 = Sum.inr true at hf
    rw [hf] at he
    obtain ⟨u,_,c,hc,hb,htrue⟩ := he
    exact ⟨u,c,⟨hc,hb⟩,of_decide_eq_true htrue.symm⟩
  · intro h
    obtain ⟨t,ht,c,hc,hb,hf⟩ := Logspace.heads_accepts_short M w h
    refine ⟨adviceReady (.inr true),advice_accept_prefix M hd hP w _
      ⟨t,ht,c,hc,hb,hf⟩,rfl⟩

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.adviceScheduledProgram_width
#print axioms Agafonov.Holzer.adviceScheduledProgram_depth
#print axioms Agafonov.Holzer.adviceScheduledProgram_det
#print axioms Agafonov.Holzer.adviceScheduledProgram_accepts
