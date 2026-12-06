module
public import Agafonov.Algthermo.Heads.CausalPairCylinders
public import Agafonov.Algthermo.SelectorFreeCycles
@[expose] public section

/-!
# Independent retained, discarded and corridor streams

The prescribed adaptive worlds in *Selection-based multi-head
Kamae–Weiss* (§3.14.9–12) can draw retained leader bits by
parity, discarded bits from a separate stream, and new trailer
bits on advances. Private dummy bits on holds complete the
uniform sequence of free edge labels.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped ENNReal

/-- Retained parity streams, a discarded stream, the corridor,
and a private stream for dummy labels on hold rounds. -/
abbrev SelectorFreeRoots := ((ℕ × ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)

/-- The selector vertex and the numbers of consumed letters
from its three nondummy stream kinds. -/
structure SelectorFreeReadState (Q : Type) where
  /-- Control and cached trailer letter. -/
  vertex : Q × Fin 2
  /-- Number of retained leader letters. -/
  kept : ℕ
  /-- Number of discarded leader letters. -/
  discarded : ℕ
  /-- Number of new corridor letters. -/
  moved : ℕ

def freeReadUpdate {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorFreeReadState (Fin q)) (a : Fin 2 × Fin 2) : SelectorFreeReadState (Fin q) :=
  let accept := R.accepts s.vertex.1
  let move := (R.step s.vertex.1 (fun _ => s.vertex.2,a.1)).2 0
  ⟨freeSelectorStep R s.vertex a,s.kept+accept.toNat,s.discarded+(!accept).toNat,s.moved+move.toNat⟩

/-- The counters of a prescribed free history from the initial
vertex. The initial retained parity fixes the even and odd roles. -/
def selectorFreeReadState {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) : SelectorFreeReadState (Fin q) :=
  w.foldl (freeReadUpdate R) ⟨s,parity.toNat,0,0⟩

/-- A single observed free label updates the physical control and
its three counters at the same read-before round. -/
theorem selectorFreeReadState_snoc {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (w : List (Fin 2 × Fin 2)) (a : Fin 2 × Fin 2) :
    let z := selectorFreeReadState R s p w
    selectorFreeReadState R s p (w++[a]) =
      ⟨freeSelectorStep R z.vertex a,z.kept+(R.accepts z.vertex.1).toNat,
        z.discarded+(!(R.accepts z.vertex.1)).toNat,
        z.moved+((R.step z.vertex.1 (fun _ => z.vertex.2,a.1)).2 0).toNat⟩ := by
  intro z
  unfold selectorFreeReadState
  rw [List.foldl_append]
  rfl

/-- The reader's retained counter follows the physical selection
count, and its cached vertex follows the physical free graph. -/
theorem selectorFreeReadState_vertex_count {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (parity : Bool) (w : List (Fin 2 × Fin 2)) :
    let z := selectorFreeReadState R s parity w
    z.vertex = w.foldl (freeSelectorStep R) s ∧
      z.kept = parity.toNat+selectorFreeCount R s w := by
  intro z
  change (selectorFreeReadState R s parity w).vertex = w.foldl (freeSelectorStep R) s ∧
    (selectorFreeReadState R s parity w).kept = parity.toNat+selectorFreeCount R s w
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton w a ih =>
      let p := selectorFreeReadState R s parity w
      have hvertex : p.vertex = w.foldl (freeSelectorStep R) s := ih.1
      have hcount : p.kept = parity.toNat+selectorFreeCount R s w := ih.2
      have hz : selectorFreeReadState R s parity (w++[a]) = freeReadUpdate R p a := by
        unfold selectorFreeReadState
        rw [List.foldl_append]
        rfl
      change (selectorFreeReadState R s parity (w++[a])).vertex = _ ∧
        (selectorFreeReadState R s parity (w++[a])).kept = _
      rw [hz,List.foldl_append,selectorFreeCount_append,← hvertex]
      have hc : selectorFreeCount R p.vertex [a] = (R.accepts p.vertex.1).toNat := by
        change (if R.accepts p.vertex.1 then [a] else []).length = _
        cases h : R.accepts p.vertex.1 <;> rfl
      refine ⟨rfl,?_⟩
      change p.kept+(R.accepts p.vertex.1).toNat = _
      rw [hcount,hc,Nat.add_assoc]

/-- The leader query uses the pre-read selection flag. -/
def selectorFreeLeaderRoot {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) : SelectorFreeRoots :=
  let z := selectorFreeReadState R s parity w
  .inl (if R.accepts z.vertex.1 then .inl (z.kept%2,z.kept/2) else .inr z.discarded)

/-- The fresh trailer query on an advance and the dummy query
on a hold are chosen after the leader letter is revealed. -/
def selectorFreeTrailerRoot {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) (a : Fin 2) : SelectorFreeRoots :=
  let z := selectorFreeReadState R s parity w
  .inr (if (R.step z.vertex.1 (fun _ => z.vertex.2,a)).2 0 then .inl z.moved else .inr w.length)

private def freeReadOffset {Q : Type} (z : SelectorFreeReadState Q) (k d p : ℕ) : SelectorFreeReadState Q :=
  ⟨z.vertex,z.kept+k,z.discarded+d,z.moved+p⟩

private theorem freeReadUpdate_offset {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : SelectorFreeReadState (Fin q)) (k d p : ℕ) (a : Fin 2 × Fin 2) :
    freeReadUpdate R (freeReadOffset z k d p) a = freeReadOffset (freeReadUpdate R z a) k d p := by
  cases z
  simp [freeReadUpdate,freeReadOffset,Nat.add_assoc,Nat.add_comm]

private theorem freeReadFold_offset {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : SelectorFreeReadState (Fin q)) (k d p : ℕ) (w : List (Fin 2 × Fin 2)) :
    w.foldl (freeReadUpdate R) (freeReadOffset z k d p) =
      freeReadOffset (w.foldl (freeReadUpdate R) z) k d p := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons,freeReadUpdate_offset]
    exact ih (freeReadUpdate R z a)

/-- At a synchronized designated-rank boundary, restarting the
selector's private streams shifts their counters separately. -/
theorem selectorFreeReadState_restart {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (parity : Bool) (u v : List (Fin 2 × Fin 2)) (r : ℕ)
    (hkept : (selectorFreeReadState R s parity u).kept = parity.toNat+2*r) :
    let b := selectorFreeReadState R s parity u
    let c := selectorFreeReadState R b.vertex parity v
    let t := selectorFreeReadState R s parity (u++v)
    t.vertex = c.vertex ∧ t.kept = c.kept+2*r ∧
      t.discarded = c.discarded+b.discarded ∧ t.moved = c.moved+b.moved := by
  intro b c t
  change b.kept = parity.toNat+2*r at hkept
  have hb : b = freeReadOffset ⟨b.vertex,parity.toNat,0,0⟩ (2*r) b.discarded b.moved := by
    cases H : b with
    | mk v k d m =>
        have hk : k = parity.toNat+2*r := by simpa only [H] using hkept
        simp [freeReadOffset,hk]
  have ht : t = freeReadOffset c (2*r) b.discarded b.moved := by
    change (u++v).foldl (freeReadUpdate R) ⟨s,parity.toNat,0,0⟩ = _
    rw [List.foldl_append]
    change v.foldl (freeReadUpdate R) b = _
    conv_lhs => rw [hb]
    exact freeReadFold_offset R ⟨b.vertex,parity.toNat,0,0⟩ (2*r) b.discarded b.moved v
  rw [ht]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- A restarted retained rank, discarded counter, corridor counter and
dummy round each have their own fixed prefix-coordinate offset. -/
def selectorFreeRootOffset (r d p t : ℕ) : SelectorFreeRoots → SelectorFreeRoots
  | .inl (.inl (e,i)) => .inl (.inl (e,i+r))
  | .inl (.inr i) => .inl (.inr (i+d))
  | .inr (.inl i) => .inr (.inl (i+p))
  | .inr (.inr i) => .inr (.inr (i+t))

/-- Restarted leader-root addresses coincide with the corresponding
shifted original-stream addresses. -/
theorem selectorFreeLeaderRoot_restart {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (parity : Bool) (u v : List (Fin 2 × Fin 2)) (r : ℕ)
    (hkept : (selectorFreeReadState R s parity u).kept = parity.toNat+2*r) :
    let b := selectorFreeReadState R s parity u
    selectorFreeLeaderRoot R s parity (u++v) =
      selectorFreeRootOffset r b.discarded b.moved u.length (selectorFreeLeaderRoot R b.vertex parity v) := by
  intro b
  obtain ⟨hv,hk,hd,hm⟩ := selectorFreeReadState_restart R s parity u v r hkept
  dsimp only [selectorFreeLeaderRoot]
  rw [hv,hk,hd]
  dsimp [b] at *
  by_cases h : R.accepts (selectorFreeReadState R (selectorFreeReadState R s parity u).vertex parity v).vertex.1 = true
  · rw [ite_eq_left h,ite_eq_left h,selectorFreeRootOffset]
    congr 3 <;> omega
  · rw [ite_eq_right h,ite_eq_right h]
    rfl

/-- Restarted corridor and dummy addresses have the shifted counters
even on a hold, where the dummy does not alter the selector vertex. -/
theorem selectorFreeTrailerRoot_restart {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (parity : Bool) (u v : List (Fin 2 × Fin 2)) (r : ℕ)
    (hkept : (selectorFreeReadState R s parity u).kept = parity.toNat+2*r) (a : Fin 2) :
    let b := selectorFreeReadState R s parity u
    selectorFreeTrailerRoot R s parity (u++v) a =
      selectorFreeRootOffset r b.discarded b.moved u.length (selectorFreeTrailerRoot R b.vertex parity v a) := by
  intro b
  obtain ⟨hv,_,_,hm⟩ := selectorFreeReadState_restart R s parity u v r hkept
  dsimp only [selectorFreeTrailerRoot]
  rw [hv,hm,List.length_append]
  cases h : (R.step (selectorFreeReadState R b.vertex parity v).vertex.1
    (fun _ => (selectorFreeReadState R b.vertex parity v).vertex.2,a)).2 0
  · simp only [Bool.false_eq_true,ite_false,selectorFreeRootOffset,Nat.add_comm]
  · simp only [ite_true,selectorFreeRootOffset]
    rfl

private theorem freeRead_counters_mono {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (z : SelectorFreeReadState (Fin q)) (w : List (Fin 2 × Fin 2)) :
    z.kept ≤ (w.foldl (freeReadUpdate R) z).kept ∧
    z.discarded ≤ (w.foldl (freeReadUpdate R) z).discarded ∧
    z.moved ≤ (w.foldl (freeReadUpdate R) z).moved := by
  induction w generalizing z with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons a w ih =>
      have H := ih (freeReadUpdate R z a)
      exact ⟨(Nat.le_add_right _ _).trans H.1,(Nat.le_add_right _ _).trans H.2.1,
        (Nat.le_add_right _ _).trans H.2.2⟩

private theorem freeRead_counters_take {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) (i j : ℕ) (hi : i < w.length) (hij : i < j) :
    let z := selectorFreeReadState R s parity (w.take i)
    let v := selectorFreeReadState R s parity (w.take j)
    z.kept+(R.accepts z.vertex.1).toNat ≤ v.kept ∧
    z.discarded+(!(R.accepts z.vertex.1)).toNat ≤ v.discarded ∧
    z.moved+((R.step z.vertex.1 (fun _ => z.vertex.2,w[i].1)).2 0).toNat ≤ v.moved := by
  intro z v
  have htake : w.take (i+1) ++ (w.take j).drop (i+1) = w.take j := by
    have H := List.take_append_drop (i+1) (w.take j)
    rwa [List.take_take,Nat.min_eq_left hij] at H
  have he : v = ((w.take j).drop (i+1)).foldl (freeReadUpdate R) (freeReadUpdate R z w[i]) := by
    change (w.take j).foldl _ _ = _
    conv_lhs => rw [← htake,List.foldl_append,List.take_succ_eq_append_getElem hi,List.foldl_append]
    rfl
  rw [he]
  exact freeRead_counters_mono R (freeReadUpdate R z w[i]) ((w.take j).drop (i+1))

private theorem freeRead_leader_ordered {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) (i j : Fin w.length) (hij : i.val < j.val) :
    selectorFreeLeaderRoot R s parity (w.take i.val) ≠ selectorFreeLeaderRoot R s parity (w.take j.val) := by
  let z := selectorFreeReadState R s parity (w.take i.val)
  let v := selectorFreeReadState R s parity (w.take j.val)
  have H := freeRead_counters_take R s parity w i.val j.val i.isLt hij
  change z.kept+(R.accepts z.vertex.1).toNat ≤ v.kept ∧
    z.discarded+(!(R.accepts z.vertex.1)).toNat ≤ v.discarded ∧ _ at H
  unfold selectorFreeLeaderRoot
  change Sum.inl (if R.accepts z.vertex.1 then Sum.inl (z.kept%2,z.kept/2) else Sum.inr z.discarded) ≠
    Sum.inl (if R.accepts v.vertex.1 then Sum.inl (v.kept%2,v.kept/2) else Sum.inr v.discarded)
  intro he
  have he' := Sum.inl.inj he
  cases hz : R.accepts z.vertex.1 <;> cases hv : R.accepts v.vertex.1
  · simp only [hz,hv,Bool.false_eq_true,ite_false,Sum.inr.injEq] at he'
    simp only [hz,Bool.not_false,Bool.toNat_true] at H
    omega
  · simp only [hz,hv,Bool.false_eq_true,ite_true,ite_false,Sum.inr_ne_inl] at he'
  · simp only [hz,hv,Bool.false_eq_true,ite_true,ite_false,Sum.inl_ne_inr] at he'
  · simp only [hz,hv,ite_true,Sum.inl.injEq,Prod.mk.injEq] at he'
    simp only [hz,Bool.toNat_true] at H
    omega

private theorem freeRead_trailer_ordered {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) (i j : Fin w.length) (hij : i.val < j.val) :
    selectorFreeTrailerRoot R s parity (w.take i.val) w[i.val].1 ≠
      selectorFreeTrailerRoot R s parity (w.take j.val) w[j.val].1 := by
  let z := selectorFreeReadState R s parity (w.take i.val)
  let v := selectorFreeReadState R s parity (w.take j.val)
  let b := (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0
  let c := (R.step v.vertex.1 (fun _ => v.vertex.2,w[j.val].1)).2 0
  have H := (freeRead_counters_take R s parity w i.val j.val i.isLt hij).2.2
  change z.moved+b.toNat ≤ v.moved at H
  unfold selectorFreeTrailerRoot
  change Sum.inr (if b then Sum.inl z.moved else Sum.inr (w.take i.val).length) ≠
    Sum.inr (if c then Sum.inl v.moved else Sum.inr (w.take j.val).length)
  intro he
  have he' := Sum.inr.inj he
  cases hb : b <;> cases hc : c
  · simp only [hb,hc,Bool.false_eq_true,ite_false,Sum.inr.injEq,List.length_take,
      Nat.min_eq_left i.isLt.le,Nat.min_eq_left j.isLt.le] at he'
    omega
  · simp only [hb,hc,Bool.false_eq_true,ite_true,ite_false,Sum.inr_ne_inl] at he'
  · simp only [hb,hc,Bool.false_eq_true,ite_true,ite_false,Sum.inl_ne_inr] at he'
  · simp only [hb,hc,ite_true,Sum.inl.injEq] at he'
    simp only [hb,Bool.toNat_true] at H
    omega

/-- The free reader never queries a physical leader, corridor or
auxiliary coordinate twice in any prescribed complete history. -/
theorem selectorFreeQueries_injective {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) :
    Function.Injective (causalPairQueries (selectorFreeLeaderRoot R s parity)
      (selectorFreeTrailerRoot R s parity) w) := by
  rintro (i|i) (j|j) he
  · congr 1
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (freeRead_leader_ordered R s parity w i j h he).elim
    · exact h
    · exact (freeRead_leader_ordered R s parity w j i h he.symm).elim
  · change selectorFreeLeaderRoot _ _ _ _ = selectorFreeTrailerRoot _ _ _ _ _ at he
    simp [selectorFreeLeaderRoot,selectorFreeTrailerRoot] at he
  · change selectorFreeTrailerRoot _ _ _ _ _ = selectorFreeLeaderRoot _ _ _ _ at he
    simp [selectorFreeLeaderRoot,selectorFreeTrailerRoot] at he
  · congr 1
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (freeRead_trailer_ordered R s parity w i j h he).elim
    · exact h
    · exact (freeRead_trailer_ordered R s parity w j i h he.symm).elim

/-- The parity-split free reader gives a prescribed physical
history the uniform mass of its complete leader and trailer labels. -/
theorem selectorFreeWord_uniform {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (parity : Bool) (w : List (Fin 2 × Fin 2)) :
    fairRootLaw SelectorFreeRoots {x | causalPairWord (selectorFreeLeaderRoot R s parity)
      (selectorFreeTrailerRoot R s parity) x w.length = w} = ((2 : ℝ≥0∞)⁻¹)^(2*w.length) :=
  causalPairWord_uniform (selectorFreeLeaderRoot R s parity) (selectorFreeTrailerRoot R s parity) w
    (selectorFreeQueries_injective R s parity w)

end Agafonov.Algthermo.Heads
