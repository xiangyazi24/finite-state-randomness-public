import Agafonov.Holzer.SubsetKernel
import Mathlib.Logic.Relation

/-!
# A graph for a one-head computation

Holzer (2002), Theorem 5(1). A marked tape generates local edges
at each cell. A special initial vertex enters the first data cell,
and a special accepting vertex can be reached only from a blocked
accepting state. Edges on shorter tape segments may end at the
adjacent cell; this permits composition of segment relations.
-/

namespace Agafonov.Holzer

open Relation

abbrev OneHeadVertex (q : ℕ) := Bool ⊕ (ℕ × Fin q)

def oneHeadRoot {q : ℕ} : OneHeadVertex q := .inl false

def oneHeadSink {q : ℕ} : OneHeadVertex q := .inl true

def oneHeadCell {q : ℕ} (p : ℕ) (s : Fin q) : OneHeadVertex q := .inr (p,s)

def oneHeadView {α : Type} (a : HolzerTapeSym α) : HolzerView α 1 :=
  fun _ => a

def oneHeadMove {q : ℕ} (s : Fin q) (m : HolzerDir) : HolzerAction 1 q :=
  (s,fun _ => m)

/-- The edges supplied by one observed cell, including the local
blocked-final acceptance test. -/
def OneHeadLocal {α : Type} {q : ℕ} (M : HolzerMachine α 1 q)
    (p : ℕ) (a : HolzerTapeSym α) (u v : OneHeadVertex q) : Prop :=
  ∃ s, u = oneHeadCell p s ∧
    ((∃ r s' m, v = oneHeadCell r s' ∧
      HolzerEnabled M.instruction s (oneHeadView a) (oneHeadMove s' m) ∧
      Int.ofNat r = Int.ofNat p + HolzerOffset m) ∨
      (v = oneHeadSink ∧ s ∈ M.final ∧
        ¬ ∃ b, HolzerEnabled M.instruction s (oneHeadView a) b))

/-- The root enters cell one even in a tape segment that has not
yet supplied the symbol at that cell. -/
def OneHeadEdges {α : Type} {q : ℕ} (M : HolzerMachine α 1 q)
    (xs : List (HolzerTapeSym α)) (u v : OneHeadVertex q) : Prop :=
  (u = oneHeadRoot ∧ v = oneHeadCell 1 M.start) ∨
    ∃ p a, xs[p]? = some a ∧ OneHeadLocal M p a u v

def oneHeadMarked {α : Type} (w : List α) : List (HolzerTapeSym α) :=
  .left :: (w.map HolzerTapeSym.letter ++ [.right])

/-- Lookup on the actual marked word agrees with the bounded
tape observation of the automaton. -/
theorem oneHeadMarked_read {α : Type} (w : List α) (p : Fin (w.length+2)) :
    (oneHeadMarked w)[p.val]? = some (HolzerRead w p) := by
  by_cases hl : p.val = 0
  · have he : p = ⟨0,by omega⟩ := Fin.ext hl
    have hread : HolzerRead w p = .left :=
      (congrArg (HolzerRead w) he).trans (HolzerRead_left w)
    calc
      (oneHeadMarked w)[p.val]? = (oneHeadMarked w)[0]? :=
        congrArg (fun i : ℕ => (oneHeadMarked w)[i]?) hl
      _ = some .left := rfl
      _ = some (HolzerRead w p) := congrArg some hread.symm
  · by_cases hr : p.val = w.length+1
    · have he : p = ⟨w.length+1,by omega⟩ := Fin.ext hr
      rw [he,HolzerRead_right]
      change (w.map HolzerTapeSym.letter ++ [.right])[w.length]? = some .right
      rw [List.getElem?_append_right (by simp)]
      simp
    · let t := p.val-1
      have hp := p.isLt
      have ht : t < w.length := by
        dsimp [t]
        omega
      have he : p = ⟨t+1,by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [he]
      have hread : HolzerRead w ⟨t+1,by omega⟩ = .letter w[t] := by
        have hne : t ≠ w.length := Nat.ne_of_lt ht
        simp [HolzerRead,hne]
      rw [hread]
      change (w.map HolzerTapeSym.letter ++ [.right])[t]? = some (.letter w[t])
      rw [List.getElem?_append_left (by simpa using ht),List.getElem?_map,
        getElem?_pos w t ht]
      rfl

private theorem oneHead_observe {α : Type} {q : ℕ}
    (w : List α) (c : HolzerConfig 1 q w.length) :
    HolzerObserve w c = oneHeadView (HolzerRead w (c.pos 0)) := by
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

private theorem oneHead_action {q : ℕ} (a : HolzerAction 1 q) :
    oneHeadMove a.1 (a.2 0) = a := by
  apply Prod.ext
  · rfl
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl

private def oneHeadEmbed {q n : ℕ} (c : HolzerConfig 1 q n) : OneHeadVertex q :=
  oneHeadCell (c.pos 0).val c.state

private theorem oneHead_step_edge {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (w : List α) (t : ℕ)
    (c d : HolzerConfig 1 q w.length)
    (hs : HolzerStep (HolzerUniformExecution M) w t c d) :
    OneHeadEdges M (oneHeadMarked w) (oneHeadEmbed c) (oneHeadEmbed d) := by
  obtain ⟨a,δ,hδ,ha,hstate,hmove⟩ := hs
  change some M.instruction = some δ at hδ
  have he := Option.some.inj hδ
  subst δ
  have hen : HolzerEnabled M.instruction c.state
      (oneHeadView (HolzerRead w (c.pos 0))) (oneHeadMove d.state (a.2 0)) := by
    rw [← oneHead_observe w c,hstate,oneHead_action]
    exact ha
  exact Or.inr ⟨(c.pos 0).val,HolzerRead w (c.pos 0),oneHeadMarked_read w _,
    c.state,rfl,Or.inl ⟨(d.pos 0).val,d.state,a.2 0,rfl,hen,hmove 0⟩⟩

private theorem oneHead_run_path {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (w : List α) (t : ℕ)
    (c : HolzerConfig 1 q w.length)
    (hc : HolzerRun (HolzerUniformExecution M) w t c) :
    ReflTransGen (OneHeadEdges M (oneHeadMarked w)) oneHeadRoot (oneHeadEmbed c) := by
  induction t generalizing c with
  | zero =>
      change c = HolzerInitial M.start at hc
      subst c
      exact ReflTransGen.single (Or.inl ⟨rfl,rfl⟩)
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := hc
      exact (ih d hd).tail (oneHead_step_edge M w t d c hs)

private theorem oneHead_cell_successor {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (w : List α) (t : ℕ)
    (c : HolzerConfig 1 q w.length) (v : OneHeadVertex q)
    (h : OneHeadEdges M (oneHeadMarked w) (oneHeadEmbed c) v) :
    (∃ d, HolzerStep (HolzerUniformExecution M) w t c d ∧ v = oneHeadEmbed d) ∨
    (v = oneHeadSink ∧ HolzerBlocked (HolzerUniformExecution M) w t c ∧ c.state ∈ M.final) := by
  rcases h with ⟨he,_⟩ | ⟨p,a,ha,s,hs,hv⟩
  · change (Sum.inr ((c.pos 0).val,c.state) : OneHeadVertex q) = Sum.inl false at he
    cases he
  · have hpair : ((c.pos 0).val,c.state) = (p,s) := Sum.inr.inj hs
    have hp : (c.pos 0).val = p := congrArg Prod.fst hpair
    have hstate : c.state = s := congrArg Prod.snd hpair
    subst p
    subst s
    have he : a = HolzerRead w (c.pos 0) :=
      Option.some.inj (ha.symm.trans (oneHeadMarked_read w (c.pos 0)))
    subst a
    rcases hv with ⟨r,s',m,hv,hen,hmove⟩ | ⟨hv,hf,hb⟩
    · have hen' : HolzerEnabled M.instruction c.state (HolzerObserve w c)
          (oneHeadMove s' m) := by
        rw [oneHead_observe w c]
        exact hen
      obtain ⟨d,hd⟩ := HolzerLocalStep_exists M.instruction w c (oneHeadMove s' m) hen'
      have hpos : r = (d.pos 0).val := by
        have hm := hd.2.2 0
        change Int.ofNat (d.pos 0).val = Int.ofNat (c.pos 0).val + HolzerOffset m at hm
        exact Int.ofNat.inj (hmove.trans hm.symm)
      have hs' : d.state = s' := hd.2.1
      refine Or.inl ⟨d,⟨oneHeadMove s' m,M.instruction,rfl,hd⟩,?_⟩
      change v = oneHeadCell (d.pos 0).val d.state
      rw [hv,hpos,hs']
    · refine Or.inr ⟨hv,?_,hf⟩
      apply (holzerBlocked_iff_no_action c M.instruction rfl).mpr
      rw [oneHead_observe w c]
      exact hb

private theorem oneHead_root_edge {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (xs : List (HolzerTapeSym α))
    (v : OneHeadVertex q) (h : OneHeadEdges M xs oneHeadRoot v) :
    v = oneHeadCell 1 M.start := by
  rcases h with ⟨_,hv⟩ | ⟨p,a,_,s,hs,_⟩
  · exact hv
  · change (Sum.inl false : OneHeadVertex q) = Sum.inr (p,s) at hs
    cases hs

private theorem oneHead_sink_blocked {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (xs : List (HolzerTapeSym α))
    (v : OneHeadVertex q) : ¬ OneHeadEdges M xs oneHeadSink v := by
  rintro (⟨h,_⟩ | ⟨p,a,_,s,hs,_⟩)
  · change (Sum.inl true : OneHeadVertex q) = Sum.inl false at h
    cases h
  · change (Sum.inl true : OneHeadVertex q) = Sum.inr (p,s) at hs
    cases hs

/-- On the actual marked tape, finite graph reachability from root
to sink is exactly uniform blocked-final acceptance. -/
theorem oneHead_graph_accepts {α : Type} {q : ℕ}
    (M : HolzerMachine α 1 q) (w : List α) :
    HolzerUniformAccepts M w ↔
      ReflTransGen (OneHeadEdges M (oneHeadMarked w)) oneHeadRoot oneHeadSink := by
  constructor
  · rintro ⟨t,c,hc,hf⟩
    have hp := oneHead_run_path M w t c hc.1
    have hb := (holzerBlocked_iff_no_action c M.instruction rfl).mp hc.2
    rw [oneHead_observe w c] at hb
    exact hp.tail (Or.inr ⟨(c.pos 0).val,HolzerRead w (c.pos 0),
      oneHeadMarked_read w _,c.state,rfl,Or.inr ⟨rfl,hf,hb⟩⟩)
  · intro h
    have hsound (v : OneHeadVertex q)
        (hv : ReflTransGen (OneHeadEdges M (oneHeadMarked w)) oneHeadRoot v) :
        v = oneHeadRoot ∨
          (∃ t c, HolzerRun (HolzerUniformExecution M) w t c ∧ v = oneHeadEmbed c) ∨
          (v = oneHeadSink ∧ HolzerUniformAccepts M w) := by
      induction hv with
      | refl => exact Or.inl rfl
      | @tail b d _ hs ih =>
          rcases ih with rfl | ⟨t,c,hc,rfl⟩ | ⟨rfl,_⟩
          · have he := oneHead_root_edge M (oneHeadMarked w) d hs
            exact Or.inr (Or.inl ⟨0,HolzerInitial M.start,rfl,he⟩)
          · rcases oneHead_cell_successor M w t c d hs with
              ⟨e,he,hpos⟩ | ⟨he,hb,hf⟩
            · exact Or.inr (Or.inl ⟨t+1,e,⟨c,hc,he⟩,hpos⟩)
            · exact Or.inr (Or.inr ⟨he,⟨t,c,⟨hc,hb⟩,hf⟩⟩)
          · exact (oneHead_sink_blocked M (oneHeadMarked w) d hs).elim
    rcases hsound oneHeadSink h with he | ⟨t,c,hc,he⟩ | ⟨_,ha⟩
    · change (Sum.inl true : OneHeadVertex q) = Sum.inl false at he
      cases he
    · change (Sum.inl true : OneHeadVertex q) = Sum.inr ((c.pos 0).val,c.state) at he
      cases he
    · exact ha

end Agafonov.Holzer

#print axioms Agafonov.Holzer.oneHeadMarked_read
#print axioms Agafonov.Holzer.oneHead_graph_accepts
