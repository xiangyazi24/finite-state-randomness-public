import Agafonov.Holzer.LemmaTwelveSchedule

/-!
# A single source-slot operation for a layered branching program

Holzer (2002), Lemma 12. A pending slot is tested non-destructively.
The selected branch reads its queried variable with an existing head;
the chosen successor is written as a finite-control block and bounded
head coordinates. A completed slot is inert for the rest of its layer.
-/

namespace Agafonov.Holzer

abbrev BpPhase := Fin 5
abbrev BpControl (C k : ℕ) := BpProbeState (Fin C × BpPhase) k

def bpStatus (k : ℕ) {C : ℕ} (c : Fin C) (ph : BpPhase) : BpControl C k :=
  ((c,ph),bpClear k)

def bpAt {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (ph : BpPhase) (s : Fin b) : BpConfiguration (BpControl C k) k n :=
  (bpStatus k (e s).1 ph,(e s).2)

noncomputable def bpSelect {k C n : ℕ} (u : ProgramSlot k C n) (ph : BpPhase) :
    List (BpTable (BpControl C k) k) :=
  bpProbe u.2 (fun s hit =>
    if s.2 = 0 ∧ s.1 = u.1 ∧ hit = true then (s.1,ph) else s)

theorem bpSelect_correct {k C b : ℕ} (w : List Bool)
    (e : Fin b ↪ ProgramSlot k C w.length) (u s : Fin b) (ph next : BpPhase)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpSelect (e u) next) (bpAt e ph s) d ↔
      d = bpAt e (if ph = 0 ∧ s = u then next else ph) s := by
  classical
  unfold bpSelect bpAt bpStatus
  rw [bpProbe_correct]
  by_cases hp : ph = 0
  · by_cases he : s = u
    · subst u
      simp [hp]
    · by_cases hb : (e s).1 = (e u).1
      · have hpos : (e s).2 ≠ (e u).2 := by
          intro h
          exact he (e.injective (Prod.ext hb h))
        simp [hp, he, hpos]
      · simp [hp, he, hb]
  · simp [hp]

def bpTarget {n b : ℕ} (v : HolzerBranchNode n b) (side : Bool) : Fin b :=
  match v with
  | .query _ l r => if side then r else l
  | .split l r => if side then r else l
  | .relay r => r

def bpQueryPosition {k n b : ℕ} (head : Fin k) (p : BpPositions k n)
    (v : HolzerBranchNode n b) : BpPositions k n :=
  match v with
  | .query i _ _ => fun j =>
      if j = head then ⟨i.val+1, by have hi := i.isLt; omega⟩ else p j
  | _ => p

def bpSides {n b : ℕ} (v : HolzerBranchNode n b) (a : HolzerTapeSym Bool) : List Bool :=
  match v with
  | .query _ _ _ => match a with
    | .letter x => [x]
    | _ => [false]
  | .split _ _ => [false,true]
  | .relay _ => [false]

def BpNoSplit {n b : ℕ} (v : HolzerBranchNode n b) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

theorem bpSides_unique {n b : ℕ} (v : HolzerBranchNode n b)
    (h : BpNoSplit v) (a : HolzerTapeSym Bool) (s r : Bool)
    (hs : s ∈ bpSides v a) (hr : r ∈ bpSides v a) : s = r := by
  cases v with
  | query i l r =>
      cases a <;> exact (List.mem_singleton.mp hs).trans (List.mem_singleton.mp hr).symm
  | split l r => exact False.elim h
  | relay r => exact (List.mem_singleton.mp hs).trans (List.mem_singleton.mp hr).symm

private theorem bp_query_read {k b : ℕ} (w : List Bool) (head : Fin k)
    (p : BpPositions k w.length) (i : Fin w.length) (l r : Fin b) :
    HolzerRead w (bpQueryPosition head p (.query i l r) head) =
      .letter (HolzerBPInput w i) := by
  have hi := i.isLt
  have hne : i.val ≠ w.length := by omega
  simp [bpQueryPosition, HolzerRead, HolzerBPInput, hne]

theorem bpSides_correct {k b : ℕ} (w : List Bool) (head : Fin k)
    (p : BpPositions k w.length) (v : HolzerBranchNode w.length b) (r : Fin b) :
    HolzerBranchStep (HolzerBPInput w) v r ↔
      ∃ side, side ∈ bpSides v (HolzerRead w (bpQueryPosition head p v head)) ∧
        r = bpTarget v side := by
  cases v with
  | query i l s =>
      rw [bp_query_read]
      constructor
      · intro h
        exact ⟨HolzerBPInput w i, List.mem_singleton.mpr rfl, h⟩
      · rintro ⟨side, hs, he⟩
        have hside : side = HolzerBPInput w i := List.mem_singleton.mp hs
        subst side
        exact he
  | split l s =>
      constructor
      · intro h
        rcases h with h | h
        · exact ⟨false, by simp [bpSides], h⟩
        · exact ⟨true, by simp [bpSides], h⟩
      · rintro ⟨side, _, he⟩
        cases side
        · exact Or.inl he
        · exact Or.inr he
  | relay s =>
      constructor
      · intro h
        exact ⟨false, List.mem_singleton.mpr rfl, h⟩
      · rintro ⟨side, _, he⟩
        exact he

def bpSidePhase (side : Bool) : BpPhase := if side then 3 else 2

def bpChoose {k C n b : ℕ} (head : Fin k) (v : HolzerBranchNode n b) :
    BpTable (BpControl C k) k :=
  bpStationary (fun s obs =>
    if s.1.2 = 1 then
      (bpSides v (obs head)).map (fun side => ((s.1.1,bpSidePhase side),s.2))
    else [s])

theorem bpChoose_functional {k C n b : ℕ} (head : Fin k)
    (v : HolzerBranchNode n b) (h : BpNoSplit v) :
    BpFunctional (bpChoose (C := C) head v) := by
  unfold bpChoose
  apply bpStationary_functional
  intro s obs a z ha hz
  by_cases hp : s.1.2 = 1
  · rw [if_pos hp] at ha hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rw [bpSides_unique v h (obs head) x y hx hy]
  · rw [if_neg hp] at ha hz
    exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hz).symm

theorem bpChoose_inactive {k C b : ℕ} (w : List Bool) (head : Fin k)
    (v : HolzerBranchNode w.length b) (c d : BpConfiguration (BpControl C k) k w.length)
    (h : c.1.1.2 ≠ 1) :
    BpExec w [bpChoose head v] c d ↔ d = c := by
  rw [bpExec_single, bpChoose, bpStationary_step, if_neg h]
  constructor
  · rintro ⟨hs,hp⟩
    exact Prod.ext (List.mem_singleton.mp hs) hp
  · rintro rfl
    exact ⟨List.mem_singleton.mpr rfl,rfl⟩

theorem bpChoose_active {k C b : ℕ} (w : List Bool) (head : Fin k)
    (v : HolzerBranchNode w.length b) (c : Fin C) (p : BpPositions k w.length)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w [bpChoose head v] (bpStatus k c 1,p) d ↔
      ∃ side, side ∈ bpSides v (HolzerRead w (p head)) ∧
        d = (bpStatus k c (bpSidePhase side),p) := by
  rw [bpExec_single, bpChoose, bpStationary_step]
  change (d.1 ∈ (bpSides v (HolzerRead w (p head))).map
    (fun side => bpStatus k c (bpSidePhase side)) ∧ d.2 = p) ↔ _
  constructor
  · rintro ⟨hs,hp⟩
    obtain ⟨side,hside,he⟩ := List.mem_map.mp hs
    exact ⟨side,hside,Prod.ext he.symm hp⟩
  · rintro ⟨side,hside,rfl⟩
    exact ⟨List.mem_map.mpr ⟨side,hside,rfl⟩,rfl⟩

def bpQueryWalk {k C n b : ℕ} (head : Fin k) (u : ProgramSlot k C n)
    (v : HolzerBranchNode n b) :
    BpControl C k → Option (BpPositions k n × BpPositions k n) :=
  fun s => if s.1.2 = 1 then some (u.2,bpQueryPosition head u.2 v) else none

def bpTargetWalk {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerBranchNode n b) :
    BpControl C k → Option (BpPositions k n × BpPositions k n) :=
  fun s =>
    if s.1.2 = 2 then some (bpQueryPosition head (e u).2 v,(e (bpTarget v false)).2)
    else if s.1.2 = 3 then some (bpQueryPosition head (e u).2 v,(e (bpTarget v true)).2)
    else none

def bpCommitSlot {k C n b : ℕ} (e : Fin b ↪ ProgramSlot k C n)
    (v : HolzerBranchNode n b) : BpControl C k → BpControl C k :=
  fun s =>
    if s.1.2 = 2 then bpStatus k (e (bpTarget v false)).1 4
    else if s.1.2 = 3 then bpStatus k (e (bpTarget v true)).1 4
    else s

noncomputable def bpSource {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerBranchNode n b) : List (BpTable (BpControl C k) k) :=
  bpSelect (e u) 1 ++ (bpWalk (bpQueryWalk head (e u) v) ++
    ([bpChoose head v] ++ (bpWalk (bpTargetWalk head e u v) ++ [bpUpdate (bpCommitSlot e v)])))

theorem bpSource_length {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerBranchNode n b) :
    (bpSource head e u v).length = 4*(n+1)+3 := by
  simp [bpSource, bpSelect, bpProbe_length, bpWalk_length]
  omega

theorem bpSource_functional {k C n b : ℕ} (head : Fin k) (e : Fin b ↪ ProgramSlot k C n)
    (u : Fin b) (v : HolzerBranchNode n b) (h : BpNoSplit v) :
    ∀ δ ∈ bpSource head e u v, BpFunctional δ := by
  intro δ hd
  simp only [bpSource, List.mem_append, List.mem_singleton] at hd
  rcases hd with hp | hw | hc | ht | hu
  · exact bpProbe_functional _ _ δ hp
  · exact bpWalk_functional _ δ hw
  · subst δ
    exact bpChoose_functional head v h
  · exact bpWalk_functional _ δ ht
  · subst δ
    exact bpUpdate_functional _

/-- A pending nonmatching source and a completed source are unchanged by
the current source operation. Both use exactly the same instruction list. -/
theorem bpSource_inactive {k C b : ℕ} (w : List Bool) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u s : Fin b)
    (v : HolzerBranchNode w.length b) (ph : BpPhase)
    (hp : ph = 0 ∨ ph = 4) (hne : ¬ (ph = 0 ∧ s = u))
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpSource head e u v) (bpAt e ph s) d ↔ d = bpAt e ph s := by
  let c := bpAt e ph s
  have hsel (r : BpConfiguration (BpControl C k) k w.length) :
      BpExec w (bpSelect (e u) 1) c r ↔ r = c := by
    change BpExec w (bpSelect (e u) 1) (bpAt e ph s) r ↔ _
    rw [bpSelect_correct, if_neg hne]
  have hquery : bpQueryWalk head (e u) v c.1 = none := by
    change bpQueryWalk head (e u) v (bpStatus k (e s).1 ph) = none
    rcases hp with h | h <;> rw [h] <;> rfl
  have hnot : c.1.1.2 ≠ 1 := by
    change ph ≠ 1
    rcases hp with h | h <;> rw [h] <;> decide
  have htarget : bpTargetWalk head e u v c.1 = none := by
    change bpTargetWalk head e u v (bpStatus k (e s).1 ph) = none
    rcases hp with h | h <;> rw [h] <;> rfl
  have hcommit : bpCommitSlot e v c.1 = c.1 := by
    change bpCommitSlot e v (bpStatus k (e s).1 ph) = bpStatus k (e s).1 ph
    rcases hp with h | h <;> rw [h] <;> rfl
  change BpExec w (bpSource head e u v) c d ↔ d = c
  unfold bpSource
  rw [bpExec_prefix_eq w _ _ _ _ _ hsel]
  rw [bpExec_prefix_eq w _ _ _ _ _ (fun r => bpWalk_none w _ c.1 c.2 hquery r)]
  rw [bpExec_prefix_eq w _ _ _ _ _ (fun r => bpChoose_inactive w head v c r hnot)]
  rw [bpExec_prefix_eq w _ _ _ _ _ (fun r => bpWalk_none w _ c.1 c.2 htarget r)]
  rw [bpUpdate_correct, hcommit]

private theorem bpSource_tail {k C b : ℕ} (w : List Bool) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u : Fin b) (v : HolzerBranchNode w.length b)
    (side : Bool) (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpWalk (bpTargetWalk head e u v) ++ [bpUpdate (bpCommitSlot e v)])
      (bpStatus k (e u).1 (bpSidePhase side),bpQueryPosition head (e u).2 v) d ↔
      d = bpAt e 4 (bpTarget v side) := by
  have hw (r : BpConfiguration (BpControl C k) k w.length) :=
    bpWalk_some w (bpTargetWalk head e u v)
      (bpStatus k (e u).1 (bpSidePhase side)) (bpQueryPosition head (e u).2 v)
      (e (bpTarget v side)).2 (by cases side <;> rfl) r
  rw [bpExec_prefix_eq w _ _ _ _ _ hw, bpUpdate_correct]
  cases side <;> rfl

/-- Exact single-source simulation, including a relay on the empty input.
The selected node can reach precisely its branching-program successors. -/
theorem bpSource_active {k C b : ℕ} (w : List Bool) (head : Fin k)
    (e : Fin b ↪ ProgramSlot k C w.length) (u : Fin b) (v : HolzerBranchNode w.length b)
    (d : BpConfiguration (BpControl C k) k w.length) :
    BpExec w (bpSource head e u v) (bpAt e 0 u) d ↔
      ∃ r, HolzerBranchStep (HolzerBPInput w) v r ∧ d = bpAt e 4 r := by
  have hsel (r : BpConfiguration (BpControl C k) k w.length) :
      BpExec w (bpSelect (e u) 1) (bpAt e 0 u) r ↔ r = bpAt e 1 u := by
    rw [bpSelect_correct]
    simp
  have hwalk (r : BpConfiguration (BpControl C k) k w.length) :=
    bpWalk_some w (bpQueryWalk head (e u) v) (bpStatus k (e u).1 1) (e u).2
      (bpQueryPosition head (e u).2 v) rfl r
  unfold bpSource
  rw [bpExec_prefix_eq w _ _ _ _ _ hsel]
  change BpExec w (bpWalk (bpQueryWalk head (e u) v) ++ _)
    (bpStatus k (e u).1 1,(e u).2) d ↔ _
  rw [bpExec_prefix_eq w _ _ _ _ _ hwalk, bpExec_append]
  constructor
  · rintro ⟨c,hc,hd⟩
    obtain ⟨side,hs,rfl⟩ := (bpChoose_active w head v _ _ c).mp hc
    have he := (bpSource_tail w head e u v side d).mp hd
    exact ⟨bpTarget v side,
      (bpSides_correct w head (e u).2 v _).mpr ⟨side,hs,rfl⟩,he⟩
  · rintro ⟨r,hr,hd⟩
    obtain ⟨side,hs,he⟩ := (bpSides_correct w head (e u).2 v r).mp hr
    subst r
    refine ⟨_,(bpChoose_active w head v _ _ _).mpr ⟨side,hs,rfl⟩,?_⟩
    exact (bpSource_tail w head e u v side d).mpr hd

end Agafonov.Holzer

#print axioms Agafonov.Holzer.bpSelect_correct
#print axioms Agafonov.Holzer.bpSides_unique
#print axioms Agafonov.Holzer.bpSides_correct
#print axioms Agafonov.Holzer.bpChoose_functional
#print axioms Agafonov.Holzer.bpChoose_inactive
#print axioms Agafonov.Holzer.bpChoose_active
#print axioms Agafonov.Holzer.bpSource_length
#print axioms Agafonov.Holzer.bpSource_functional
#print axioms Agafonov.Holzer.bpSource_inactive
#print axioms Agafonov.Holzer.bpSource_active
