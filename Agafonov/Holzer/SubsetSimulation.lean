import Agafonov.Holzer.NonuniformSubset
import Mathlib.Data.Fintype.Sum

/-!
# Uniform subset simulation

Holzer (2002), Lemma 3 and Corollary 4. A stationary decision slot
detects accepting deadlocks before the movement slot. Real and
padded prefixes of the deterministic machine have source witnesses
at half the elapsed time.
-/

namespace Agafonov.Holzer

private instance : Fintype HolzerDir where
  elems := {.left, .stay, .right}
  complete := by
    intro m
    cases m <;> simp

private abbrev SubControl (k q : ℕ) :=
  Finset (Fin q) ⊕ ((Finset (Fin q) × (Fin k → HolzerDir)) ⊕ Bool)

private abbrev SubControlSize (k q : ℕ) := Fintype.card (SubControl k q)

private noncomputable def subControlCode (k q : ℕ) :
    SubControl k q ≃ Fin (SubControlSize k q) :=
  Fintype.equivFin _

private def subTerminal {k q : ℕ} (b : Bool) : SubControl k q :=
  .inr (.inr b)

private def subPending {k q : ℕ} (S : Finset (Fin q))
    (m : Fin k → HolzerDir) : SubControl k q :=
  .inr (.inl (S,m))

private def subAcceptHere {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k) : Prop :=
  ∃ s ∈ S, s ∈ M.final ∧ ¬ ∃ a, HolzerEnabled M.instruction s v a

private noncomputable def subDecision {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k) :
    SubControl k q := by
  classical
  exact if subAcceptHere M S v then subTerminal true
    else if h : ∃ m, HolzerSubsetMotion M.instruction S v m then
      subPending (holzerSubsetTargets M.instruction S v) (Classical.choose h)
    else subTerminal false

private theorem subDecision_accept {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k)
    (h : subAcceptHere M S v) : subDecision M S v = subTerminal true := by
  unfold subDecision
  rw [if_pos h]

private theorem subDecision_reject {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k)
    (ha : ¬ subAcceptHere M S v)
    (hm : ¬ ∃ m, HolzerSubsetMotion M.instruction S v m) :
    subDecision M S v = subTerminal false := by
  unfold subDecision
  rw [if_neg ha, dif_neg hm]

private theorem subDecision_pending {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k)
    (ha : ¬ subAcceptHere M S v) (m : Fin k → HolzerDir)
    (hm : HolzerSubsetMotion M.instruction S v m) :
    subDecision M S v = subPending (holzerSubsetTargets M.instruction S v) m := by
  have hex : ∃ u, HolzerSubsetMotion M.instruction S v u := ⟨m,hm⟩
  unfold subDecision
  rw [if_neg ha, dif_pos hex]
  exact congrArg (subPending (holzerSubsetTargets M.instruction S v))
    (holzerSubsetMotion_unique (Classical.choose_spec hex) hm)

private theorem subDecision_cases {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (S : Finset (Fin q)) (v : HolzerView α k) :
    (subAcceptHere M S v ∧ subDecision M S v = subTerminal true) ∨
    (∃ m, HolzerSubsetMotion M.instruction S v m ∧
      subDecision M S v = subPending (holzerSubsetTargets M.instruction S v) m) ∨
    ((¬ ∃ m, HolzerSubsetMotion M.instruction S v m) ∧
      subDecision M S v = subTerminal false) := by
  classical
  by_cases ha : subAcceptHere M S v
  · exact Or.inl ⟨ha,subDecision_accept M S v ha⟩
  · by_cases hm : ∃ m, HolzerSubsetMotion M.instruction S v m
    · obtain ⟨m,hm⟩ := hm
      exact Or.inr (Or.inl ⟨m,hm,subDecision_pending M S v ha m hm⟩)
    · exact Or.inr (Or.inr ⟨hm,subDecision_reject M S v ha hm⟩)

/-- Guard pending movements at every table entry, including entries
that are not reachable. -/
private def subAllowed {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (m : Fin k → HolzerDir) : Prop :=
  HolzerOneWay M.instruction → ∀ i, m i ≠ .left

private theorem subAllowed_of_motion {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) {S : Finset (Fin q)} {v : HolzerView α k}
    {m : Fin k → HolzerDir} (hm : HolzerSubsetMotion M.instruction S v m) :
    subAllowed M m := by
  intro h i
  obtain ⟨s,_,a,ha,he⟩ := hm.1
  rw [← he]
  exact h s v a ha i

private noncomputable def subPlan {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (s : SubControl k q) (v : HolzerView α k) :
    Option (SubControl k q × (Fin k → HolzerDir)) := by
  classical
  exact match s with
    | .inl S => some (subDecision M S v,fun _ => .stay)
    | .inr (.inl (S,m)) => if subAllowed M m then some (.inl S,m) else none
    | .inr (.inr _) => none

private noncomputable def subUniformInstruction {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerInstruction α k (SubControlSize k q) :=
  fun s v =>
    match subPlan M ((subControlCode k q).symm s) v with
    | some a => {((subControlCode k q) a.1,a.2)}
    | none => ∅

private theorem subUniform_enabled {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (s : Fin (SubControlSize k q))
    (v : HolzerView α k) (a : HolzerAction k (SubControlSize k q)) :
    HolzerEnabled (subUniformInstruction M) s v a ↔
      subPlan M ((subControlCode k q).symm s) v =
        some ((subControlCode k q).symm a.1,a.2) ∧ HolzerLegal v a.2 := by
  unfold HolzerEnabled subUniformInstruction
  generalize subPlan M ((subControlCode k q).symm s) v = z
  cases z with
  | none => simp
  | some p =>
      simp only [Finset.mem_singleton, Option.some.injEq]
      constructor
      · rintro ⟨ha,hl⟩
        subst a
        exact ⟨Prod.ext ((subControlCode k q).symm_apply_apply p.1).symm rfl,hl⟩
      · rintro ⟨hp,hl⟩
        have hs := congrArg (fun b : SubControl k q × (Fin k → HolzerDir) =>
          (subControlCode k q) b.1) hp
        rw [(subControlCode k q).apply_symm_apply] at hs
        exact ⟨Prod.ext hs.symm (congrArg Prod.snd hp).symm,hl⟩

private theorem subUniform_deterministic {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerDeterministic (subUniformInstruction M) := by
  intro s v a b ha hb
  have h := Option.some.inj (((subUniform_enabled M s v a).mp ha).1.symm.trans
    ((subUniform_enabled M s v b).mp hb).1)
  have hs : (subControlCode k q).symm a.1 = (subControlCode k q).symm b.1 :=
    congrArg (fun p : SubControl k q × (Fin k → HolzerDir) => p.1) h
  have hm : a.2 = b.2 :=
    congrArg (fun p : SubControl k q × (Fin k → HolzerDir) => p.2) h
  exact Prod.ext ((subControlCode k q).symm.injective hs) hm

private theorem subUniform_oneWay {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hw : HolzerOneWay M.instruction) :
    HolzerOneWay (subUniformInstruction M) := by
  classical
  intro s v a ha i
  have hp := ((subUniform_enabled M s v a).mp ha).1
  generalize hs : (subControlCode k q).symm s = z at hp
  cases z with
  | inl S =>
      change some (subDecision M S v,fun _ => HolzerDir.stay) =
        some ((subControlCode k q).symm a.1,a.2) at hp
      have hm : (fun _ : Fin k => HolzerDir.stay) = a.2 :=
        congrArg (fun p : SubControl k q × (Fin k → HolzerDir) => p.2)
          (Option.some.inj hp)
      have hstay : a.2 i = HolzerDir.stay := (congrFun hm i).symm
      rw [hstay]
      exact fun h => HolzerDir.noConfusion h
  | inr z =>
      cases z with
      | inl p =>
          obtain ⟨S,m⟩ := p
          change (if subAllowed M m then some (.inl S,m) else none) =
            some ((subControlCode k q).symm a.1,a.2) at hp
          by_cases h : subAllowed M m
          · rw [if_pos h] at hp
            have hm := congrArg Prod.snd (Option.some.inj hp)
            rw [← hm]
            exact h hw i
          · rw [if_neg h] at hp
            cases hp
      | inr b =>
          change none = some ((subControlCode k q).symm a.1,a.2) at hp
          cases hp

private noncomputable def subUniformMachine {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerMachine α k (SubControlSize k q) where
  start := (subControlCode k q) (.inl {M.start})
  final := by
    classical
    exact Finset.univ.filter (fun s =>
      (subControlCode k q).symm s = subTerminal true)
  instruction := subUniformInstruction M

private abbrev SubConfig (k q n : ℕ) := HolzerConfig k (SubControlSize k q) n

private noncomputable def subDecode {k q n : ℕ} (c : SubConfig k q n) : SubControl k q :=
  (subControlCode k q).symm c.state

private theorem subUniform_accept_state {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) {n : ℕ} (c : SubConfig k q n) :
    c.state ∈ (subUniformMachine M).final ↔ subDecode c = subTerminal true := by
  classical
  change c.state ∈ Finset.univ.filter (fun s =>
    (subControlCode k q).symm s = subTerminal true) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, subDecode]

private theorem subUniform_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : SubConfig k q w.length) :
    HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t c d ↔
      ∃ m, subPlan M (subDecode c) (HolzerObserve w c) = some (subDecode d,m) ∧
        HolzerLegal (HolzerObserve w c) m ∧
        ∀ i, Int.ofNat (d.pos i).val = Int.ofNat (c.pos i).val + HolzerOffset (m i) := by
  constructor
  · rintro ⟨a,δ,hδ,ha,hs,hm⟩
    change some (subUniformInstruction M) = some δ at hδ
    have he := Option.some.inj hδ
    subst δ
    obtain ⟨hp,hl⟩ := (subUniform_enabled M c.state _ a).mp ha
    refine ⟨a.2,?_,hl,hm⟩
    change subPlan M ((subControlCode k q).symm c.state) (HolzerObserve w c) =
      some ((subControlCode k q).symm d.state,a.2)
    rw [hs]
    exact hp
  · rintro ⟨m,hp,hl,hm⟩
    let a : HolzerAction k (SubControlSize k q) := (d.state,m)
    exact ⟨a,subUniformInstruction M,rfl,
      (subUniform_enabled M c.state _ a).mpr ⟨hp,hl⟩,rfl,hm⟩

private theorem subReady_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : SubConfig k q w.length) (S : Finset (Fin q))
    (hc : subDecode c = .inl S) :
    HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t c d ↔
      subDecode d = subDecision M S (HolzerObserve w c) ∧ d.pos = c.pos := by
  rw [subUniform_step]
  constructor
  · rintro ⟨m,hp,_,hm⟩
    rw [hc] at hp
    change some (subDecision M S (HolzerObserve w c),fun _ => HolzerDir.stay) =
      some (subDecode d,m) at hp
    have he := Option.some.inj hp
    have hv : (fun _ : Fin k => HolzerDir.stay) = m :=
      congrArg (fun p : SubControl k q × (Fin k → HolzerDir) => p.2) he
    refine ⟨(congrArg Prod.fst he).symm,?_⟩
    funext i
    apply Fin.ext
    have hi := hm i
    rw [← hv] at hi
    change Int.ofNat (d.pos i).val = Int.ofNat (c.pos i).val + 0 at hi
    simp only [Int.ofNat_eq_natCast] at hi
    omega
  · rintro ⟨hs,hp⟩
    refine ⟨fun _ => .stay,?_,?_,?_⟩
    · rw [hc]
      change some (subDecision M S (HolzerObserve w c),fun _ => HolzerDir.stay) =
        some (subDecode d,fun _ => HolzerDir.stay)
      rw [hs]
    · intro i
      exact ⟨fun _ h => HolzerDir.noConfusion h,fun _ h => HolzerDir.noConfusion h⟩
    · intro i
      rw [hp]
      simp [HolzerOffset]

private theorem subPending_step {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c d : SubConfig k q w.length) (S : Finset (Fin q)) (m : Fin k → HolzerDir)
    (hc : subDecode c = subPending S m) (ha : subAllowed M m) :
    HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t c d ↔
      subDecode d = .inl S ∧ HolzerLegal (HolzerObserve w c) m ∧
        ∀ i, Int.ofNat (d.pos i).val = Int.ofNat (c.pos i).val + HolzerOffset (m i) := by
  classical
  rw [subUniform_step]
  constructor
  · rintro ⟨u,hp,hl,hm⟩
    rw [hc] at hp
    change (if subAllowed M m then some (.inl S,m) else none) =
      some (subDecode d,u) at hp
    rw [if_pos ha] at hp
    have he := Option.some.inj hp
    have hv : m = u :=
      congrArg (fun p : SubControl k q × (Fin k → HolzerDir) => p.2) he
    rw [← hv] at hl hm
    exact ⟨(congrArg Prod.fst he).symm,hl,hm⟩
  · rintro ⟨hs,hl,hm⟩
    refine ⟨m,?_,hl,hm⟩
    rw [hc]
    change (if subAllowed M m then some (.inl S,m) else none) =
      some (subDecode d,m)
    rw [if_pos ha,hs]

private theorem subTerminal_blocked {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : SubConfig k q w.length) (b : Bool)
    (hc : subDecode c = subTerminal b) :
    HolzerBlocked (HolzerUniformExecution (subUniformMachine M)) w t c := by
  intro d hd
  obtain ⟨m,hm,_,_⟩ := (subUniform_step M w t c d).mp hd
  rw [hc] at hm
  change none = some (subDecode d,m) at hm
  cases hm

private theorem subReady_exists {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : SubConfig k q w.length) (S : Finset (Fin q)) (hc : subDecode c = .inl S) :
    ∃ d, HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t c d := by
  let d : SubConfig k q w.length :=
    ⟨(subControlCode k q) (subDecision M S (HolzerObserve w c)),c.pos⟩
  exact ⟨d,(subReady_step M w t c d S hc).mpr
    ⟨(subControlCode k q).symm_apply_apply _,rfl⟩⟩

private theorem subPending_exists {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (c : SubConfig k q w.length) (S : Finset (Fin q)) (m : Fin k → HolzerDir)
    (hc : subDecode c = subPending S m) (ha : subAllowed M m)
    (hl : HolzerLegal (HolzerObserve w c) m) :
    ∃ d, HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t c d := by
  classical
  let a : HolzerAction k (SubControlSize k q) := ((subControlCode k q) (.inl S),m)
  have hen : HolzerEnabled (subUniformInstruction M) c.state (HolzerObserve w c) a := by
    apply (subUniform_enabled M c.state _ a).mpr
    refine ⟨?_,hl⟩
    change subPlan M (subDecode c) (HolzerObserve w c) =
      some ((subControlCode k q).symm ((subControlCode k q) (.inl S)),m)
    rw [hc,(subControlCode k q).symm_apply_apply]
    change (if subAllowed M m then some ((Sum.inl S : SubControl k q),m) else none) =
      some ((Sum.inl S : SubControl k q),m)
    rw [if_pos ha]
  obtain ⟨d,hd⟩ := HolzerLocalStep_exists (subUniformInstruction M) w c a hen
  exact ⟨d,a,subUniformInstruction M,rfl,hd⟩

/-- Exact reachable subsets at even simulator times. -/
private theorem subRun_even {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (d : SubConfig k q w.length)
    (hd : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*t) d) :
    ∃ S, subDecode d = .inl S ∧
      HolzerSubsetRep (HolzerUniformExecution M) w t S d.pos := by
  induction t generalizing d with
  | zero =>
      change d = HolzerInitial (subUniformMachine M).start at hd
      subst d
      exact ⟨{M.start},(subControlCode k q).symm_apply_apply _,
        holzerSubsetRep_initial (HolzerUniformExecution M) w⟩
  | succ t ih =>
      have htime : 2*(t+1) = 2*t+1+1 := by omega
      rw [htime] at hd
      obtain ⟨b,hb,hstep⟩ := hd
      obtain ⟨c,hc,hdecision⟩ := hb
      obtain ⟨S,hS,hr⟩ := ih c hc
      obtain ⟨hbctl,hbpos⟩ := (subReady_step M w (2*t) c b S hS).mp hdecision
      rcases subDecision_cases M S (HolzerObserve w c) with
        ⟨_,ha⟩ | ⟨m,hm,hp⟩ | ⟨_,hf⟩
      · exact (subTerminal_blocked M w (2*t+1) b true (hbctl.trans ha) d hstep).elim
      · obtain ⟨hctl,_,hmove⟩ := (subPending_step M w (2*t+1) b d
          (holzerSubsetTargets M.instruction S (HolzerObserve w c)) m
          (hbctl.trans hp) (subAllowed_of_motion M hm)).mp hstep
        refine ⟨_,hctl,?_⟩
        rw [hbpos] at hmove
        exact holzerSubsetRep_step hr M.instruction rfl m hm hmove
      · exact (subTerminal_blocked M w (2*t+1) b false (hbctl.trans hf) d hstep).elim

private theorem subRun_odd {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (d : SubConfig k q w.length)
    (hd : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*t+1) d) :
    ∃ (c : SubConfig k q w.length) (S : Finset (Fin q)),
      HolzerSubsetRep (HolzerUniformExecution M) w t S c.pos ∧
      subDecode d = subDecision M S (HolzerObserve w c) ∧ d.pos = c.pos := by
  obtain ⟨c,hc,hs⟩ := hd
  obtain ⟨S,hS,hr⟩ := subRun_even M w t c hc
  exact ⟨c,S,hr,(subReady_step M w (2*t) c d S hS).mp hs⟩

private theorem subRun_source {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (d : SubConfig k q w.length)
    (hd : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w t d) :
    ∃ c, HolzerRun (HolzerUniformExecution M) w (t/2) c ∧
      HolzerPositions c = HolzerPositions d := by
  have ht : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  rcases ht with he | ho
  · have hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*(t/2)) d := by
      rw [← he]
      exact hd
    obtain ⟨S,_,hrep⟩ := subRun_even M w (t/2) d hr
    obtain ⟨c,hc⟩ := hrep.1
    exact ⟨c,hc,congrArg (fun p : Fin k → Fin (w.length+2) =>
      fun i => (p i).val) ((hrep.2 c).mp hc).2⟩
  · have hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*(t/2)+1) d := by
      rw [← ho]
      exact hd
    obtain ⟨e,S,hrep,_,hp⟩ := subRun_odd M w (t/2) d hr
    obtain ⟨c,hc⟩ := hrep.1
    exact ⟨c,hc,congrArg (fun p : Fin k → Fin (w.length+2) =>
      fun i => (p i).val) (((hrep.2 c).mp hc).2.trans hp.symm)⟩

/-- Every blocked simulator prefix ends at a decision slot and is
supported by a blocked source prefix. A successful endpoint has
a successful source witness. -/
private theorem subBlocked_source {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hP : HolzerP (HolzerUniformExecution M))
    (w : List α) (t : ℕ) (d : SubConfig k q w.length)
    (hd : HolzerMaximalFinite (HolzerUniformExecution (subUniformMachine M)) w t d) :
    ∃ c : HolzerConfig k q w.length,
      t = 2*(t/2)+1 ∧ HolzerMaximalFinite (HolzerUniformExecution M) w (t/2) c ∧
      HolzerPositions c = HolzerPositions d ∧
      (d.state ∈ (subUniformMachine M).final → c.state ∈ M.final) := by
  have ht : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  rcases ht with he | ho
  · have hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*(t/2)) d := by
      rw [← he]
      exact hd.1
    obtain ⟨S,hS,_⟩ := subRun_even M w (t/2) d hr
    obtain ⟨e,he'⟩ := subReady_exists M w t d S hS
    exact (hd.2 e he').elim
  · have hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*(t/2)+1) d := by
      rw [← ho]
      exact hd.1
    obtain ⟨e,S,hrep,hctl,hp⟩ := subRun_odd M w (t/2) d hr
    rcases subDecision_cases M S (HolzerObserve w e) with
      ⟨ha,_⟩ | ⟨m,hm,hpend⟩ | ⟨hn,hreject⟩
    · obtain ⟨s,hs,hf,hb⟩ := ha
      let c : HolzerConfig k q w.length := ⟨s,e.pos⟩
      have hc : HolzerRun (HolzerUniformExecution M) w (t/2) c :=
        holzerSubsetRep_run hrep hs
      have hblock : HolzerBlocked (HolzerUniformExecution M) w (t/2) c :=
        (holzerBlocked_iff_no_action c M.instruction rfl).mpr hb
      exact ⟨c,ho,⟨hc,hblock⟩,congrArg (fun p : Fin k → Fin (w.length+2) =>
        fun i => (p i).val) hp.symm,fun _ => hf⟩
    · have hl : HolzerLegal (HolzerObserve w d) m := by
        rw [holzerObserve_pos w d e hp]
        exact holzerSubsetMotion_legal hm
      obtain ⟨z,hz⟩ := subPending_exists M w t d
        (holzerSubsetTargets M.instruction S (HolzerObserve w e)) m
        (hctl.trans hpend) (subAllowed_of_motion M hm) hl
      exact (hd.2 z hz).elim
    · obtain ⟨c,hc⟩ := hrep.1
      obtain ⟨hs,hpos⟩ := (hrep.2 c).mp hc
      have hb : HolzerBlocked (HolzerUniformExecution M) w (t/2) c := by
        apply (holzerBlocked_iff_no_action c M.instruction rfl).mpr
        rintro ⟨a,ha⟩
        have hen : HolzerEnabled M.instruction c.state (HolzerObserve w e) a := by
          rw [← holzerObserve_pos w c e hpos]
          exact ha
        exact hn ⟨a.2,holzerSubsetRep_motion hrep hP M.instruction rfl c.state hs a hen⟩
      refine ⟨c,ho,⟨hc,hb⟩,congrArg (fun p : Fin k → Fin (w.length+2) =>
        fun i => (p i).val) (hpos.trans hp.symm),?_⟩
      intro hf
      have heq := (hctl.trans hreject).symm.trans
        ((subUniform_accept_state M d).mp hf)
      change (Sum.inr (Sum.inr false) : SubControl k q) = Sum.inr (Sum.inr true) at heq
      cases heq

private theorem subUniform_P {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hP : HolzerP (HolzerUniformExecution M)) :
    HolzerP (HolzerUniformExecution (subUniformMachine M)) := by
  intro w v hlen t d e hd he
  obtain ⟨c,hc,hp⟩ := subRun_source M w t d hd
  obtain ⟨b,hb,hq⟩ := subRun_source M v t e he
  exact hp.symm.trans ((hP w v hlen (t/2) c b hc hb).trans hq)

private theorem subPadded_source {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hP : HolzerP (HolzerUniformExecution M))
    (w : List α) (t : ℕ) (d : SubConfig k q w.length)
    (hd : HolzerPaddedReach (HolzerUniformExecution (subUniformMachine M)) w t d) :
    ∃ c, HolzerPaddedReach (HolzerUniformExecution M) w (t/2) c ∧
      HolzerPositions c = HolzerPositions d := by
  rcases hd with hr | ⟨s,hst,hs⟩
  · obtain ⟨c,hc,hp⟩ := subRun_source M w t d hr
    exact ⟨c,Or.inl hc,hp⟩
  · obtain ⟨c,_,hc,hp,_⟩ := subBlocked_source M hP w s d hs
    exact ⟨c,Or.inr ⟨s/2,by omega,hc⟩,hp⟩

private theorem subUniform_F {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hF : HolzerF (HolzerUniformExecution M)) :
    HolzerF (HolzerUniformExecution (subUniformMachine M)) := by
  intro w v hlen t d e hd he
  have hP := HolzerF_implies_P hF
  obtain ⟨c,hc,hp⟩ := subPadded_source M hP w t d hd
  obtain ⟨b,hb,hq⟩ := subPadded_source M hP v t e he
  exact hp.symm.trans ((hF w v hlen (t/2) c b hc hb).trans hq)

private theorem subUniform_U {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hU : HolzerU (HolzerUniformExecution M)) :
    HolzerU (HolzerUniformExecution (subUniformMachine M)) := by
  refine ⟨subUniform_P M hU.1,?_⟩
  intro n
  obtain ⟨T,hT⟩ := hU.2 n
  refine ⟨2*T+1,?_⟩
  intro w hw
  have hbound (t : ℕ) (d : SubConfig k q w.length)
      (hd : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w t d) :
      t ≤ 2*T+1 := by
    obtain ⟨c,hc,_⟩ := subRun_source M w t d hd
    have hle := ((hT w hw).2 (t/2) c hc).1
    omega
  have hblockTime (t : ℕ) (d : SubConfig k q w.length)
      (hd : HolzerMaximalFinite (HolzerUniformExecution (subUniformMachine M)) w t d) :
      t = 2*T+1 := by
    obtain ⟨c,ht,hc,_,_⟩ := subBlocked_source M hU.1 w t d hd
    have he := ((hT w hw).2 (t/2) c hc.1).2.mp hc.2
    omega
  constructor
  · obtain ⟨d,hd⟩ := HolzerPaddedReach_exists
      (HolzerUniformExecution (subUniformMachine M)) w (2*T+1)
    rcases hd with hr | ⟨s,_,hs⟩
    · exact ⟨d,hr⟩
    · have he := hblockTime s d hs
      exact ⟨d,he ▸ hs.1⟩
  · intro t d hd
    refine ⟨hbound t d hd,?_⟩
    constructor
    · intro hb
      exact hblockTime t d ⟨hd,hb⟩
    · intro ht e hs
      have hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (t+1) e :=
        ⟨d,hd,hs⟩
      have hle := hbound (t+1) e hr
      omega

private theorem subAccept_ready {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) (t : ℕ)
    (d : SubConfig k q w.length) (S : Finset (Fin q))
    (hr : HolzerRun (HolzerUniformExecution (subUniformMachine M)) w t d)
    (hs : subDecode d = .inl S) (ha : subAcceptHere M S (HolzerObserve w d)) :
    HolzerUniformAccepts (subUniformMachine M) w := by
  let e : SubConfig k q w.length := ⟨(subControlCode k q) (subTerminal true),d.pos⟩
  have he : subDecode e = subTerminal true := (subControlCode k q).symm_apply_apply _
  have hstep : HolzerStep (HolzerUniformExecution (subUniformMachine M)) w t d e :=
    (subReady_step M w t d e S hs).mpr
      ⟨he.trans (subDecision_accept M S (HolzerObserve w d) ha).symm,rfl⟩
  exact ⟨t+1,e,⟨⟨d,hr,hstep⟩,subTerminal_blocked M w (t+1) e true he⟩,
    (subUniform_accept_state M e).mpr he⟩

/-- A source prefix is either reached at the corresponding even
time or a successful simulator endpoint already exists. -/
private theorem subRun_lift_or_accept {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hP : HolzerP (HolzerUniformExecution M))
    (w : List α) (t : ℕ) (c : HolzerConfig k q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    HolzerUniformAccepts (subUniformMachine M) w ∨
      ∃ d, HolzerRun (HolzerUniformExecution (subUniformMachine M)) w (2*t) d := by
  classical
  induction t generalizing c with
  | zero => exact Or.inr ⟨HolzerInitial (subUniformMachine M).start,rfl⟩
  | succ t ih =>
      obtain ⟨c₀,hc₀,a,δ,hδ,ha,_,hm⟩ := hc
      change some M.instruction = some δ at hδ
      have he := Option.some.inj hδ
      subst δ
      rcases ih c₀ hc₀ with hacc | ⟨d,hd⟩
      · exact Or.inl hacc
      · obtain ⟨S,hS,hrep⟩ := subRun_even M w t d hd
        by_cases hacc : subAcceptHere M S (HolzerObserve w d)
        · exact Or.inl (subAccept_ready M w (2*t) d S hd hS hacc)
        · obtain ⟨hmem,hpos⟩ := (hrep.2 c₀).mp hc₀
          have hen : HolzerEnabled M.instruction c₀.state (HolzerObserve w d) a := by
            rw [← holzerObserve_pos w c₀ d hpos]
            exact ha
          have hmotion := holzerSubsetRep_motion hrep hP M.instruction rfl c₀.state hmem a hen
          let S' := holzerSubsetTargets M.instruction S (HolzerObserve w d)
          let e : SubConfig k q w.length := ⟨(subControlCode k q) (subPending S' a.2),d.pos⟩
          let f : SubConfig k q w.length := ⟨(subControlCode k q) (.inl S'),c.pos⟩
          have he : subDecode e = subPending S' a.2 := (subControlCode k q).symm_apply_apply _
          have hf : subDecode f = .inl S' := (subControlCode k q).symm_apply_apply _
          have hstep : HolzerStep (HolzerUniformExecution (subUniformMachine M)) w (2*t) d e :=
            (subReady_step M w (2*t) d e S hS).mpr
              ⟨he.trans (subDecision_pending M S (HolzerObserve w d) hacc a.2 hmotion).symm,rfl⟩
          have hlegal : HolzerLegal (HolzerObserve w e) a.2 := holzerSubsetMotion_legal hmotion
          have hmove : HolzerStep (HolzerUniformExecution (subUniformMachine M)) w (2*t+1) e f := by
            apply (subPending_step M w (2*t+1) e f S' a.2 he
              (subAllowed_of_motion M hmotion)).mpr
            refine ⟨hf,hlegal,?_⟩
            intro i
            change Int.ofNat (c.pos i).val = Int.ofNat (d.pos i).val + HolzerOffset (a.2 i)
            rw [← hpos]
            exact hm i
          right
          refine ⟨f,?_⟩
          have ht : 2*(t+1) = 2*t+1+1 := by omega
          rw [ht]
          exact ⟨e,⟨d,hd,hstep⟩,hmove⟩

private theorem subUniform_accepts {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (hP : HolzerP (HolzerUniformExecution M))
    (w : List α) :
    HolzerUniformAccepts (subUniformMachine M) w ↔ HolzerUniformAccepts M w := by
  constructor
  · rintro ⟨t,d,hd,hf⟩
    obtain ⟨c,_,hc,_,hacc⟩ := subBlocked_source M hP w t d hd
    exact ⟨t/2,c,hc,hacc hf⟩
  · rintro ⟨t,c,hc,hf⟩
    rcases subRun_lift_or_accept M hP w t c hc.1 with hacc | ⟨d,hd⟩
    · exact hacc
    · obtain ⟨S,hS,hrep⟩ := subRun_even M w t d hd
      obtain ⟨hs,hpos⟩ := (hrep.2 c).mp hc.1
      have hb := (holzerBlocked_iff_no_action c M.instruction rfl).mp hc.2
      have hhere : subAcceptHere M S (HolzerObserve w d) := by
        refine ⟨c.state,hs,hf,?_⟩
        rw [← holzerObserve_pos w c d hpos]
        exact hb
      exact subAccept_ready M w (2*t) d S hd hS hhere

/-- Lemma 3 for uniform machines, with blocked-terminal acceptance
and the specified positional convention. -/
theorem holzerUniformSubsetClaim_holds {α : Type} {k q : ℕ}
    (mode : HolzerTrajectory) (M : HolzerMachine α k q) :
    HolzerUniformSubsetClaim mode M := by
  intro h
  have hp : HolzerP (HolzerUniformExecution M) := by
    cases mode with
    | definedTime => exact h
    | full => exact HolzerF_implies_P h
    | synchronized => exact h.1
  refine ⟨SubControlSize k q,subUniformMachine M,subUniform_deterministic M,
    ?_,subUniform_oneWay M,?_⟩
  · cases mode with
    | definedTime => exact subUniform_P M hp
    | full => exact subUniform_F M h
    | synchronized => exact subUniform_U M h
  · apply Set.ext
    intro w
    exact subUniform_accepts M hp w

/-- Holzer's Lemma 3 in both execution conventions. -/
theorem HolzerLemmaThreeStatement_holds : HolzerLemmaThreeStatement := by
  intro α _hfin _hne k _hk mode q
  exact ⟨fun M => holzerUniformSubsetClaim_holds mode M,
    fun M => holzerNuSubsetClaim_holds mode M⟩

/-- Uniform deterministic and nondeterministic data-independent
classes coincide for each of the chosen movement restrictions. -/
theorem holzerUniformDiClass_eq (α : Type) (k : ℕ)
    (mode : HolzerTrajectory) (oneWay : Bool) :
    HolzerUniformDiClass α k true oneWay mode =
      HolzerUniformDiClass α k false oneWay mode := by
  apply Set.Subset.antisymm (HolzerUniformDi_det_subset α k oneWay mode)
  intro L hL
  obtain ⟨hf,hn,hk,q,M,_,hw,hi,hl⟩ := hL
  obtain ⟨r,D,hd,hdi,how,he⟩ := holzerUniformSubsetClaim_holds mode M hi
  exact ⟨hf,hn,hk,r,D,fun _ => hd,fun hw' => how (hw hw'),hdi,he.trans hl⟩

/-- Holzer's Corollary 4, including the one-way restrictions. -/
theorem HolzerCorollaryFourStatement_holds : HolzerCorollaryFourStatement := by
  intro α _hfin _hne k _hk mode oneWay
  exact ⟨holzerUniformDiClass_eq α k mode oneWay,holzerNuDiClass_eq α k mode oneWay⟩

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerUniformSubsetClaim_holds
#print axioms Agafonov.Holzer.HolzerLemmaThreeStatement_holds
#print axioms Agafonov.Holzer.holzerUniformDiClass_eq
#print axioms Agafonov.Holzer.HolzerCorollaryFourStatement_holds
