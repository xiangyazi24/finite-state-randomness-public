import Agafonov.Holzer.ComplexityStatement
import Agafonov.Holzer.GenPackLayers
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Linear-width programs for monotone graph accessibility

Holzer, Multi-head finite automata: data-independent versus
data-dependent computations, TCS 286 (2002), 97–116, Lemma 14.

A sweep offers every possible edge once. The vertex register only
increases. For a functional graph, taking an enabled edge preserves
accessibility of the target; for a general graph one may skip an
edge and choose a successor on a path to the target. A preliminary
pair-of-entries test enforces functionality in the deterministic
case. The program uses a vertex, one bit, and a rejecting sink.
-/

namespace Agafonov.Holzer

open Relation

noncomputable section

private abbrev GapPair (m : ℕ) := Fin m × Fin m
private abbrev GapTriple (m : ℕ) := Fin m × Fin m × Fin m
private abbrev GapRelation (m : ℕ) := Fin m → Fin m → Prop

def gapFunctional {m : ℕ} (E : GapRelation m) : Prop :=
  ∀ i j k, E i j → E i k → j = k

private def gapAdvance {m : ℕ} (det : Bool) (E : GapRelation m)
    (p : GapPair m) (v r : Fin m) : Prop :=
  (r = v ∧ (det = false ∨ ¬ (v = p.1 ∧ E p.1 p.2))) ∨
    (r = p.2 ∧ v = p.1 ∧ E p.1 p.2)

private def gapWalk {m : ℕ} (det : Bool) (E : GapRelation m) :
    List (GapPair m) → Fin m → Fin m → Prop
  | [], v, r => r = v
  | p :: ps, v, r =>
    ∃ u, gapAdvance det E p v u ∧ gapWalk det E ps u r

private theorem gapWalk_append {m : ℕ} (det : Bool) (E : GapRelation m)
    (ps qs : List (GapPair m)) (v r : Fin m) :
    gapWalk det E (ps ++ qs) v r ↔
      ∃ u, gapWalk det E ps v u ∧ gapWalk det E qs u r := by
  induction ps generalizing v with
  | nil =>
      constructor
      · intro h
        exact ⟨v, rfl, h⟩
      · rintro ⟨u, hu, hr⟩
        change u = v at hu
        subst u
        exact hr
  | cons p ps ih =>
      constructor
      · rintro ⟨a, ha, h⟩
        obtain ⟨u, hu, hr⟩ := (ih a).mp h
        exact ⟨u, ⟨a, ha, hu⟩, hr⟩
      · rintro ⟨u, ⟨a, ha, hu⟩, hr⟩
        exact ⟨a, ha, (ih a).mpr ⟨u, hu, hr⟩⟩

private theorem gapAdvance_sound {m : ℕ} {det : Bool} {E : GapRelation m}
    (hm : ∀ i j, E i j → i.val < j.val)
    {p : GapPair m} {v r : Fin m} (h : gapAdvance det E p v r) :
    v.val ≤ r.val ∧ ReflTransGen E v r := by
  rcases h with ⟨hr, _⟩ | ⟨hr, hv, he⟩
  · subst r
    exact ⟨le_rfl, ReflTransGen.refl⟩
  · subst r
    rw [hv]
    exact ⟨(hm _ _ he).le, ReflTransGen.single he⟩

private theorem gapWalk_sound {m : ℕ} {det : Bool} {E : GapRelation m}
    (hm : ∀ i j, E i j → i.val < j.val)
    {ps : List (GapPair m)} {v r : Fin m} (h : gapWalk det E ps v r) :
    v.val ≤ r.val ∧ ReflTransGen E v r := by
  induction ps generalizing v with
  | nil =>
      change r = v at h
      subst r
      exact ⟨le_rfl, ReflTransGen.refl⟩
  | cons p ps ih =>
      obtain ⟨u, hu, hr⟩ := h
      have ha := gapAdvance_sound hm hu
      have hb := ih hr
      exact ⟨ha.1.trans hb.1, ha.2.trans hb.2⟩

/-- One sweep can maintain a path to the destination. If any offered
edge out of the starting vertex has a continuation to the destination,
the chosen sweep makes strict progress. For a functional graph this
choice is consistent with the deterministic transition rule. -/
private theorem gapWalk_progress {m : ℕ} (det : Bool) (E : GapRelation m)
    (hm : ∀ i j, E i j → i.val < j.val)
    (hd : det = true → gapFunctional E) (goal : Fin m)
    (hg : ∀ j, ¬ E goal j) (ps : List (GapPair m)) (v : Fin m)
    (hv : ReflTransGen E v goal) :
    ∃ r, gapWalk det E ps v r ∧ ReflTransGen E r goal ∧
      ∀ j, E v j → (v, j) ∈ ps → ReflTransGen E j goal →
        v.val < r.val := by
  induction ps generalizing v with
  | nil =>
      refine ⟨v, rfl, hv, ?_⟩
      intro j _ hj _
      exact (List.not_mem_nil hj).elim
  | cons p ps ih =>
      by_cases ha : v = p.1 ∧ E p.1 p.2 ∧ ReflTransGen E p.2 goal
      · obtain ⟨r, hr, ht, _⟩ := ih p.2 ha.2.2
        refine ⟨r, ⟨p.2, Or.inr ⟨rfl, ha.1, ha.2.1⟩, hr⟩, ht, ?_⟩
        intro _ _ _ _
        have hb := (gapWalk_sound hm hr).1
        rw [ha.1]
        exact lt_of_lt_of_le (hm _ _ ha.2.1) hb
      · have hs : det = false ∨ ¬ (v = p.1 ∧ E p.1 p.2) := by
          cases hdet : det with
          | false => exact Or.inl rfl
          | true =>
              refine Or.inr ?_
              rintro ⟨heq, he⟩
              have he' : E v p.2 := by
                rw [heq]
                exact he
              rcases hv.cases_head with hvg | ⟨j, hj, hjg⟩
              · exact hg p.2 (hvg ▸ he')
              · have heq' := hd hdet v p.2 j he' hj
                have hp : ReflTransGen E p.2 goal := by
                  rw [heq']
                  exact hjg
                exact ha ⟨heq, he, hp⟩
        obtain ⟨r, hr, ht, hp⟩ := ih v hv
        refine ⟨r, ⟨v, Or.inl ⟨rfl, hs⟩, hr⟩, ht, ?_⟩
        intro j hj hmem hjg
        rcases List.mem_cons.mp hmem with he | he
        · have hfst : v = p.1 := congrArg Prod.fst he
          have hsnd : j = p.2 := congrArg Prod.snd he
          have hedge : E p.1 p.2 := by
            rw [← hfst, ← hsnd]
            exact hj
          have hpath : ReflTransGen E p.2 goal := by
            rw [← hsnd]
            exact hjg
          exact (ha ⟨hfst, hedge, hpath⟩).elim
        · exact hp j hj he hjg

private def gapRepeat {m : ℕ} (ps : List (GapPair m)) :
    ℕ → List (GapPair m)
  | 0 => []
  | t + 1 => ps ++ gapRepeat ps t

private theorem gapRepeat_length {m : ℕ} (ps : List (GapPair m)) (t : ℕ) :
    (gapRepeat ps t).length = t * ps.length := by
  induction t with
  | zero => simp [gapRepeat]
  | succ t ih =>
      rw [gapRepeat, List.length_append, ih, Nat.succ_mul]
      exact Nat.add_comm _ _

private theorem gapRepeat_complete {m : ℕ} (det : Bool) (E : GapRelation m)
    (hm : ∀ i j, E i j → i.val < j.val)
    (hd : det = true → gapFunctional E)
    (ps : List (GapPair m)) (hc : ∀ i j, (i, j) ∈ ps)
    (goal : Fin m) (hg : goal.val = m - 1)
    (t : ℕ) (v : Fin m) (hv : ReflTransGen E v goal)
    (hb : goal.val ≤ v.val + t) :
    gapWalk det E (gapRepeat ps t) v goal := by
  induction t generalizing v with
  | zero =>
      change goal = v
      apply Fin.ext
      have hlt := v.isLt
      omega
  | succ t ih =>
      have ht : ∀ j, ¬ E goal j := by
        intro j hj
        have hh := hm goal j hj
        have hlt := j.isLt
        omega
      obtain ⟨r, hr, hrg, hp⟩ :=
        gapWalk_progress det E hm hd goal ht ps v hv
      have hvr := (gapWalk_sound hm hr).1
      have hbudget : goal.val ≤ r.val + t := by
        rcases hv.cases_head with he | ⟨j, hj, hjg⟩
        · have hval := congrArg Fin.val he
          omega
        · have hlt := hp j hj (hc v j) hjg
          omega
      change gapWalk det E (ps ++ gapRepeat ps t) v goal
      exact (gapWalk_append det E ps (gapRepeat ps t) v goal).mpr
        ⟨r, hr, ih r hrg hbudget⟩

private def gapPairs (m : ℕ) : List (GapPair m) :=
  List.ofFn (Fintype.equivFin (GapPair m)).symm

private def gapTriples (m : ℕ) : List (GapTriple m) :=
  List.ofFn (Fintype.equivFin (GapTriple m)).symm

private theorem gapPairs_mem {m : ℕ} (i j : Fin m) :
    (i, j) ∈ gapPairs m :=
  List.mem_ofFn.mpr ⟨Fintype.equivFin (GapPair m) (i, j),
    Equiv.symm_apply_apply _ _⟩

private theorem gapTriples_mem {m : ℕ} (p : GapTriple m) :
    p ∈ gapTriples m :=
  List.mem_ofFn.mpr ⟨Fintype.equivFin (GapTriple m) p,
    Equiv.symm_apply_apply _ _⟩

private theorem gapPairs_length (m : ℕ) : (gapPairs m).length = m * m := by
  simp [gapPairs, GapPair]

private theorem gapTriples_length (m : ℕ) :
    (gapTriples m).length = m * (m * m) := by
  simp [gapTriples, GapTriple]

def gapOrigin {m : ℕ} (hm : 0 < m) : Fin m := ⟨0, hm⟩

def gapTarget {m : ℕ} (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

private def gapCell {n m : ℕ} (h : n = m * m) (i j : Fin m) : Fin n :=
  ⟨i.val * m + j.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hj := j.isLt
    have hh := Nat.mul_le_mul_right m hi
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega⟩

def gapBitEdge {n m : ℕ} (h : n = m * m) (x : Fin n → Bool)
    (i j : Fin m) : Prop :=
  i.val < j.val ∧ x (gapCell h i j) = true

private theorem gapBitEdge_increases {n m : ℕ} (h : n = m * m)
    (x : Fin n → Bool) (i j : Fin m) (he : gapBitEdge h x i j) :
    i.val < j.val := he.1

private theorem gapBitEdge_word (w : List Bool) {m : ℕ}
    (h : w.length = m * m) (i j : Fin m) :
    gapBitEdge h (HolzerBPInput w) i j ↔ HolzerGapEdge w m i.val j.val := by
  have hi := (gapCell h i j).isLt
  change i.val * m + j.val < w.length at hi
  have hread : HolzerBPInput w (gapCell h i j) =
      w.getD (i.val * m + j.val) false := by
    change w[i.val * m + j.val]'hi = w.getD (i.val * m + j.val) false
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp
  constructor
  · intro he
    exact ⟨he.1, j.isLt, hread.symm.trans he.2⟩
  · intro he
    exact ⟨he.1, hread.trans he.2.2⟩

theorem gapFunctional_word (w : List Bool) {m : ℕ}
    (h : w.length = m * m) :
    gapFunctional (gapBitEdge h (HolzerBPInput w)) ↔
      ∀ i j k, HolzerGapEdge w m i j → HolzerGapEdge w m i k → j = k := by
  constructor
  · intro hd i j k hj hk
    let a : Fin m := ⟨i, lt_trans hj.1 hj.2.1⟩
    let b : Fin m := ⟨j, hj.2.1⟩
    let c : Fin m := ⟨k, hk.2.1⟩
    exact congrArg Fin.val
      (hd a b c ((gapBitEdge_word w h a b).mpr hj)
        ((gapBitEdge_word w h a c).mpr hk))
  · intro hd i j k hj hk
    apply Fin.ext
    exact hd i.val j.val k.val
      ((gapBitEdge_word w h i j).mp hj) ((gapBitEdge_word w h i k).mp hk)

private theorem gapReach_nat (w : List Bool) {m : ℕ} (h : w.length = m * m)
    {a b : Fin m}
    (hr : ReflTransGen (gapBitEdge h (HolzerBPInput w)) a b) :
    ReflTransGen (HolzerGapEdge w m) a.val b.val := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ he ih => exact ih.tail ((gapBitEdge_word w h _ _).mp he)

private theorem gapReach_lift (w : List Bool) {m : ℕ} (h : w.length = m * m)
    (a : Fin m) {j : ℕ} (hr : ReflTransGen (HolzerGapEdge w m) a.val j) :
    ∃ b : Fin m, b.val = j ∧ ReflTransGen (gapBitEdge h (HolzerBPInput w)) a b := by
  induction hr with
  | refl => exact ⟨a, rfl, ReflTransGen.refl⟩
  | @tail u v _ he ih =>
      obtain ⟨b, hb, hp⟩ := ih
      let c : Fin m := ⟨v, he.2.1⟩
      have hc : HolzerGapEdge w m b.val c.val := by
        change HolzerGapEdge w m b.val v
        rw [hb]
        exact he
      exact ⟨c, rfl, hp.tail ((gapBitEdge_word w h b c).mpr hc)⟩

theorem gapReach_word (w : List Bool) {m : ℕ} (h : w.length = m * m)
    (a b : Fin m) :
    ReflTransGen (gapBitEdge h (HolzerBPInput w)) a b ↔
      ReflTransGen (HolzerGapEdge w m) a.val b.val := by
  constructor
  · exact gapReach_nat w h
  · intro hr
    obtain ⟨c, hc, hp⟩ := gapReach_lift w h a hr
    have he : c = b := Fin.ext hc
    subst c
    exact hp

/-! The two-layer macros use the shared list-of-layers semantics. -/

private abbrev GapState (m : ℕ) := Option (Fin m × Bool)
private abbrev GapLayer (n m : ℕ) := HolzerPackLayer Bool n (GapState m)

private def gapClean {m : ℕ} (v : Fin m) : GapState m := some (v, false)

private theorem gapPath_two {n : ℕ} {S : Type} (x : Fin n → Bool)
    (f g : HolzerPackLayer Bool n S) (s r : S) :
    holzerPackPath x [f, g] s r ↔
      ∃ u, holzerPackLayerStep x (f s) u ∧ holzerPackLayerStep x (g u) r := by
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    change r = v at he
    subst v
    exact ⟨u, hu, hv⟩
  · rintro ⟨u, hu, hr⟩
    exact ⟨u, hu, r, hr, rfl⟩

private def gapChooseLayer {n m : ℕ} (det : Bool) : GapLayer n m
  | none => .relay none
  | some (v, _) =>
      if det then .relay (some (v, true))
      else .split (gapClean v) (some (v, true))

private def gapQueryLayer {n m : ℕ} (h : n = m * m) (p : GapPair m) :
    GapLayer n m
  | none => .relay none
  | some (v, false) => .relay (gapClean v)
  | some (v, true) => .query (gapCell h p.1 p.2) (fun b =>
      if v = p.1 ∧ p.1.val < p.2.val ∧ b = true
      then gapClean p.2 else gapClean v)

private def gapMoveMacro {n m : ℕ} (det : Bool) (h : n = m * m)
    (p : GapPair m) : List (GapLayer n m) :=
  [gapChooseLayer det, gapQueryLayer h p]

private theorem gapChoose_step {n m : ℕ} (x : Fin n → Bool) (det : Bool)
    (v : Fin m) (s : GapState m) :
    holzerPackLayerStep x (gapChooseLayer det (gapClean v)) s ↔
      s = some (v, true) ∨ (det = false ∧ s = gapClean v) := by
  cases det with
  | false =>
      change (s = gapClean v ∨ s = some (v, true)) ↔
        s = some (v, true) ∨ (false = false ∧ s = gapClean v)
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inl h
      · rintro (h | ⟨_, h⟩)
        · exact Or.inr h
        · exact Or.inl h
  | true =>
      change s = some (v, true) ↔
        s = some (v, true) ∨ (true = false ∧ s = gapClean v)
      simp

private theorem gapQuery_step {n m : ℕ} (h : n = m * m) (x : Fin n → Bool)
    (p : GapPair m) (v : Fin m) (s : GapState m) :
    holzerPackLayerStep x (gapQueryLayer h p (some (v, true))) s ↔
      (s = gapClean v ∧ ¬ (v = p.1 ∧ gapBitEdge h x p.1 p.2)) ∨
      (s = gapClean p.2 ∧ v = p.1 ∧ gapBitEdge h x p.1 p.2) := by
  change (s = (if v = p.1 ∧ p.1.val < p.2.val ∧
    x (gapCell h p.1 p.2) = true then gapClean p.2 else gapClean v)) ↔ _
  by_cases ha : v = p.1 ∧ p.1.val < p.2.val ∧ x (gapCell h p.1 p.2) = true
  · rw [if_pos ha]
    change s = gapClean p.2 ↔
      (s = gapClean v ∧ ¬ (v = p.1 ∧ p.1.val < p.2.val ∧
        x (gapCell h p.1 p.2) = true)) ∨
      (s = gapClean p.2 ∧ v = p.1 ∧ p.1.val < p.2.val ∧
        x (gapCell h p.1 p.2) = true)
    constructor
    · intro hs
      exact Or.inr ⟨hs, ha.1, ha.2.1, ha.2.2⟩
    · rintro (⟨_, hn⟩ | ⟨hs, _⟩)
      · exact (hn ha).elim
      · exact hs
  · rw [if_neg ha]
    change s = gapClean v ↔
      (s = gapClean v ∧ ¬ (v = p.1 ∧ p.1.val < p.2.val ∧
        x (gapCell h p.1 p.2) = true)) ∨
      (s = gapClean p.2 ∧ v = p.1 ∧ p.1.val < p.2.val ∧
        x (gapCell h p.1 p.2) = true)
    constructor
    · intro hs
      exact Or.inl ⟨hs, ha⟩
    · rintro (⟨hs, _⟩ | ⟨_, h1, h2, h3⟩)
      · exact hs
      · exact (ha ⟨h1, h2, h3⟩).elim

private theorem gapMove_path {n m : ℕ} (det : Bool) (h : n = m * m)
    (x : Fin n → Bool) (p : GapPair m) (v : Fin m) (s : GapState m) :
    holzerPackPath x (gapMoveMacro det h p) (gapClean v) s ↔
      ∃ r, gapAdvance det (gapBitEdge h x) p v r ∧ s = gapClean r := by
  unfold gapMoveMacro
  rw [gapPath_two]
  constructor
  · rintro ⟨u, hu, hs⟩
    rcases (gapChoose_step x det v u).mp hu with he | ⟨hd, he⟩
    · subst u
      rcases (gapQuery_step h x p v s).mp hs with ⟨hs, hn⟩ | ⟨hs, hv, hp⟩
      · exact ⟨v, Or.inl ⟨rfl, Or.inr hn⟩, hs⟩
      · exact ⟨p.2, Or.inr ⟨rfl, hv, hp⟩, hs⟩
    · subst u
      change s = gapClean v at hs
      exact ⟨v, Or.inl ⟨rfl, Or.inl hd⟩, hs⟩
  · rintro ⟨r, hr, hs⟩
    rcases hr with ⟨he, hd | hn⟩ | ⟨he, hv, hp⟩
    · subst r
      exact ⟨gapClean v, (gapChoose_step x det v _).mpr (Or.inr ⟨hd, rfl⟩), hs⟩
    · subst r
      exact ⟨some (v, true), (gapChoose_step x det v _).mpr (Or.inl rfl),
        (gapQuery_step h x p v s).mpr (Or.inl ⟨hs, hn⟩)⟩
    · subst r
      exact ⟨some (v, true), (gapChoose_step x det v _).mpr (Or.inl rfl),
        (gapQuery_step h x p v s).mpr (Or.inr ⟨hs, hv, hp⟩)⟩

private def gapWalkLayers {n m : ℕ} (det : Bool) (h : n = m * m)
    (ps : List (GapPair m)) : List (GapLayer n m) :=
  ps.flatMap (gapMoveMacro det h)

private theorem gapWalkLayers_path {n m : ℕ} (det : Bool) (h : n = m * m)
    (x : Fin n → Bool) (ps : List (GapPair m)) (v : Fin m) (s : GapState m) :
    holzerPackPath x (gapWalkLayers det h ps) (gapClean v) s ↔
      ∃ r, gapWalk det (gapBitEdge h x) ps v r ∧ s = gapClean r := by
  induction ps generalizing v s with
  | nil =>
      change s = gapClean v ↔ ∃ r : Fin m, r = v ∧ s = gapClean r
      constructor
      · intro hs
        exact ⟨v, rfl, hs⟩
      · rintro ⟨r, rfl, hs⟩
        exact hs
  | cons p ps ih =>
      change holzerPackPath x (gapMoveMacro det h p ++ gapWalkLayers det h ps)
        (gapClean v) s ↔ _
      rw [holzerPackPath_append]
      constructor
      · rintro ⟨u, hu, hs⟩
        obtain ⟨a, ha, he⟩ := (gapMove_path det h x p v u).mp hu
        subst u
        obtain ⟨r, hr, hs⟩ := (ih a s).mp hs
        exact ⟨r, ⟨a, ha, hr⟩, hs⟩
      · rintro ⟨r, ⟨a, ha, hr⟩, hs⟩
        exact ⟨gapClean a, (gapMove_path det h x p v _).mpr ⟨a, ha, rfl⟩,
          (ih a s).mpr ⟨r, hr, hs⟩⟩

private theorem gapWalkLayers_none {n m : ℕ} (det : Bool) (h : n = m * m)
    (x : Fin n → Bool) (ps : List (GapPair m)) (s : GapState m) :
    holzerPackPath x (gapWalkLayers det h ps) none s ↔ s = none := by
  apply holzerPackPath_relay
  intro f hf
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
  simp only [gapMoveMacro, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

private def gapBadBits {m : ℕ} (p : GapTriple m) (a b : Bool) : Prop :=
  p.2.1 ≠ p.2.2 ∧ (p.1.val < p.2.1.val ∧ a = true) ∧
    (p.1.val < p.2.2.val ∧ b = true)

private def gapBad {n m : ℕ} (h : n = m * m) (x : Fin n → Bool)
    (p : GapTriple m) : Prop :=
  gapBadBits p (x (gapCell h p.1 p.2.1)) (x (gapCell h p.1 p.2.2))

private def gapCheckRead {n m : ℕ} (h : n = m * m) (p : GapTriple m) :
    GapLayer n m
  | none => .relay none
  | some (v, _) => .query (gapCell h p.1 p.2.1) (fun b => some (v, b))

private def gapCheckTest {n m : ℕ} (h : n = m * m) (p : GapTriple m) :
    GapLayer n m := by
  classical
  exact fun
    | none => .relay none
    | some (v, a) => .query (gapCell h p.1 p.2.2) (fun b =>
        if gapBadBits p a b then none else gapClean v)

private def gapCheckMacro {n m : ℕ} (h : n = m * m) (p : GapTriple m) :
    List (GapLayer n m) :=
  [gapCheckRead h p, gapCheckTest h p]

private theorem gapCheck_path {n m : ℕ} (h : n = m * m) (x : Fin n → Bool)
    (p : GapTriple m) (v : Fin m) (s : GapState m) :
    holzerPackPath x (gapCheckMacro h p) (gapClean v) s ↔
      (s = none ∧ gapBad h x p) ∨ (s = gapClean v ∧ ¬ gapBad h x p) := by
  classical
  unfold gapCheckMacro
  rw [gapPath_two]
  constructor
  · rintro ⟨u, hu, hs⟩
    change u = some (v, x (gapCell h p.1 p.2.1)) at hu
    subst u
    change s = (if gapBad h x p then none else gapClean v) at hs
    by_cases hb : gapBad h x p
    · rw [if_pos hb] at hs
      exact Or.inl ⟨hs, hb⟩
    · rw [if_neg hb] at hs
      exact Or.inr ⟨hs, hb⟩
  · intro hs
    refine ⟨some (v, x (gapCell h p.1 p.2.1)), rfl, ?_⟩
    change s = (if gapBad h x p then none else gapClean v)
    rcases hs with ⟨he, hb⟩ | ⟨he, hb⟩
    · rw [if_pos hb]
      exact he
    · rw [if_neg hb]
      exact he

private def gapCheckLayers {n m : ℕ} (h : n = m * m)
    (ps : List (GapTriple m)) : List (GapLayer n m) :=
  ps.flatMap (gapCheckMacro h)

private theorem gapCheckLayers_none {n m : ℕ} (h : n = m * m)
    (x : Fin n → Bool) (ps : List (GapTriple m)) (s : GapState m) :
    holzerPackPath x (gapCheckLayers h ps) none s ↔ s = none := by
  apply holzerPackPath_relay
  intro f hf
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
  simp only [gapCheckMacro, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

private theorem gapCheckLayers_sound {n m : ℕ} (h : n = m * m)
    (x : Fin n → Bool) (ps : List (GapTriple m)) (v : Fin m) (s : GapState m)
    (hr : holzerPackPath x (gapCheckLayers h ps) (gapClean v) s) :
    s = none ∨ (s = gapClean v ∧ ∀ p ∈ ps, ¬ gapBad h x p) := by
  induction ps with
  | nil =>
      change s = gapClean v at hr
      exact Or.inr ⟨hr, fun p hp => (List.not_mem_nil hp).elim⟩
  | cons p ps ih =>
      change holzerPackPath x (gapCheckMacro h p ++ gapCheckLayers h ps)
        (gapClean v) s at hr
      obtain ⟨u, hu, hs⟩ := (holzerPackPath_append x _ _ _ _).mp hr
      rcases (gapCheck_path h x p v u).mp hu with ⟨he, _⟩ | ⟨he, hb⟩
      · subst u
        exact Or.inl ((gapCheckLayers_none h x ps s).mp hs)
      · subst u
        rcases ih hs with he | ⟨he, ht⟩
        · exact Or.inl he
        · refine Or.inr ⟨he, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with hq | hq
          · subst q
            exact hb
          · exact ht q hq

private theorem gapCheckLayers_complete {n m : ℕ} (h : n = m * m)
    (x : Fin n → Bool) (ps : List (GapTriple m)) (v : Fin m)
    (hg : ∀ p ∈ ps, ¬ gapBad h x p) :
    holzerPackPath x (gapCheckLayers h ps) (gapClean v) (gapClean v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change holzerPackPath x (gapCheckMacro h p ++ gapCheckLayers h ps)
        (gapClean v) (gapClean v)
      apply (holzerPackPath_append x _ _ _ _).mpr
      exact ⟨gapClean v,
        (gapCheck_path h x p v _).mpr (Or.inr ⟨rfl, hg p (List.mem_cons_self ..)⟩),
        ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))⟩

private theorem gapChecks_functional {n m : ℕ} (h : n = m * m)
    (x : Fin n → Bool) :
    (∀ p ∈ gapTriples m, ¬ gapBad h x p) ↔ gapFunctional (gapBitEdge h x) := by
  constructor
  · intro hg i j k hj hk
    by_contra hne
    exact hg (i, j, k) (gapTriples_mem (i, j, k)) ⟨hne, hj, hk⟩
  · intro hg p _ hb
    exact hb.1 (hg p.1 p.2.1 p.2.2 hb.2.1 hb.2.2)

private def gapValidation {n m : ℕ} (det : Bool) (h : n = m * m) :
    List (GapLayer n m) :=
  if det then gapCheckLayers h (gapTriples m) else []

private theorem gapValidation_sound {n m : ℕ} (det : Bool) (h : n = m * m)
    (x : Fin n → Bool) (v : Fin m) (s : GapState m)
    (hr : holzerPackPath x (gapValidation det h) (gapClean v) s) :
    s = none ∨ (s = gapClean v ∧ (det = true → gapFunctional (gapBitEdge h x))) := by
  cases det with
  | false =>
      change s = gapClean v at hr
      exact Or.inr ⟨hr, fun he => by cases he⟩
  | true =>
      have hp := gapCheckLayers_sound h x (gapTriples m) v s hr
      rcases hp with he | ⟨he, hg⟩
      · exact Or.inl he
      · exact Or.inr ⟨he, fun _ => (gapChecks_functional h x).mp hg⟩

private theorem gapValidation_complete {n m : ℕ} (det : Bool) (h : n = m * m)
    (x : Fin n → Bool) (v : Fin m)
    (hd : det = true → gapFunctional (gapBitEdge h x)) :
    holzerPackPath x (gapValidation det h) (gapClean v) (gapClean v) := by
  cases det with
  | false => rfl
  | true =>
      exact gapCheckLayers_complete h x (gapTriples m) v
        ((gapChecks_functional h x).mpr (hd rfl))

private def gapLayers {n m : ℕ} (det : Bool) (h : n = m * m) :
    List (GapLayer n m) :=
  gapValidation det h ++ gapWalkLayers det h (gapRepeat (gapPairs m) m)

private theorem gapLayers_accepts {n m : ℕ} (det : Bool) (h : n = m * m)
    (hm : 0 < m) (x : Fin n → Bool) :
    holzerPackPath x (gapLayers det h) (gapClean (gapOrigin hm))
        (gapClean (gapTarget hm)) ↔
      (det = true → gapFunctional (gapBitEdge h x)) ∧
        ReflTransGen (gapBitEdge h x) (gapOrigin hm) (gapTarget hm) := by
  unfold gapLayers
  rw [holzerPackPath_append]
  constructor
  · rintro ⟨u, hu, hr⟩
    rcases gapValidation_sound det h x _ u hu with he | ⟨he, hd⟩
    · subst u
      have hh := (gapWalkLayers_none det h x _ _).mp hr
      cases hh
    · subst u
      obtain ⟨r, hp, heq⟩ := (gapWalkLayers_path det h x _ _ _).mp hr
      have he' : gapTarget hm = r := congrArg Prod.fst (Option.some.inj heq)
      subst r
      exact ⟨hd, (gapWalk_sound (gapBitEdge_increases h x) hp).2⟩
  · rintro ⟨hd, hp⟩
    refine ⟨gapClean (gapOrigin hm), gapValidation_complete det h x _ hd, ?_⟩
    apply (gapWalkLayers_path det h x _ _ _).mpr
    refine ⟨gapTarget hm, ?_, rfl⟩
    apply gapRepeat_complete det (gapBitEdge h x) (gapBitEdge_increases h x)
      hd (gapPairs m) (fun i j => gapPairs_mem i j) (gapTarget hm) rfl m
      (gapOrigin hm) hp
    change m - 1 ≤ 0 + m
    omega

private theorem gapFlat_length {A B : Type} (f : A → List B)
    (hf : ∀ a, (f a).length = 2) (xs : List A) :
    (xs.flatMap f).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, hf a, ih, List.length_cons]
      omega

private theorem gapLayers_length {n m : ℕ} (det : Bool) (h : n = m * m) :
    (gapLayers det h).length ≤ 4 * (m * (m * m)) := by
  have hc : (gapCheckLayers h (gapTriples m)).length = 2 * (m * (m * m)) := by
    change ((gapTriples m).flatMap (gapCheckMacro h)).length = _
    rw [gapFlat_length _ (fun _ => rfl), gapTriples_length]
  have hw : (gapWalkLayers det h (gapRepeat (gapPairs m) m)).length =
      2 * (m * (m * m)) := by
    change ((gapRepeat (gapPairs m) m).flatMap (gapMoveMacro det h)).length = _
    rw [gapFlat_length _ (fun _ => rfl), gapRepeat_length, gapPairs_length]
  cases det with
  | false =>
      change (gapWalkLayers false h (gapRepeat (gapPairs m) m)).length ≤ _
      rw [hw]
      omega
  | true =>
      change (gapCheckLayers h (gapTriples m) ++
        gapWalkLayers true h (gapRepeat (gapPairs m) m)).length ≤ _
      rw [List.length_append, hc, hw]
      omega

private theorem gapCheckLayers_det {n m : ℕ} (h : n = m * m)
    (ps : List (GapTriple m)) (f : GapLayer n m)
    (hf : f ∈ gapCheckLayers h ps) (s : GapState m) : holzerPackLayerDet (f s) := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
  simp only [gapCheckMacro, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · cases s with
    | none => trivial
    | some a => cases a; trivial
  · cases s with
    | none => trivial
    | some a => cases a; trivial

private theorem gapWalkLayers_det {n m : ℕ} (h : n = m * m)
    (ps : List (GapPair m)) (f : GapLayer n m)
    (hf : f ∈ gapWalkLayers true h ps) (s : GapState m) : holzerPackLayerDet (f s) := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
  simp only [gapMoveMacro, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · cases s with
    | none => trivial
    | some a => cases a; trivial
  · cases s with
    | none => trivial
    | some a =>
        obtain ⟨v, b⟩ := a
        cases b <;> trivial

private theorem gapLayers_det {n m : ℕ} (h : n = m * m)
    (f : GapLayer n m) (hf : f ∈ gapLayers true h) (s : GapState m) :
    holzerPackLayerDet (f s) := by
  change f ∈ gapCheckLayers h (gapTriples m) ++
    gapWalkLayers true h (gapRepeat (gapPairs m) m) at hf
  rcases List.mem_append.mp hf with hc | hw
  · exact gapCheckLayers_det h _ f hc s
  · exact gapWalkLayers_det h _ f hw s

/-! Specialize the shared arbitrary-alphabet numbering to binary nodes. -/

private def gapBinaryNode {n b : ℕ} : HolzerGenNode Bool n b → HolzerBranchNode n b
  | .query i f => .query i (f false) (f true)
  | .split l r => .split l r
  | .relay r => .relay r

private def gapBinaryProgram {n : ℕ} (B : HolzerGenProgram Bool n) :
    HolzerLayeredProgram n :=
  ⟨B.width, B.depth, B.start, B.final, fun t s => gapBinaryNode (B.nodes t s)⟩

private theorem gapBinary_step {n b : ℕ} (x : Fin n → Bool)
    (v : HolzerGenNode Bool n b) (r : Fin b) :
    HolzerBranchStep x (gapBinaryNode v) r ↔ HolzerGenBranchStep x v r := by
  cases v with
  | query i f =>
      change (r = (if x i then f true else f false)) ↔ r = f (x i)
      cases x i <;> rfl
  | split l r => rfl
  | relay r => rfl

private theorem gapBinary_reach {n : ℕ} (B : HolzerGenProgram Bool n)
    (x : Fin n → Bool) (t : ℕ) (s : Fin B.width) :
    HolzerBPReach (gapBinaryProgram B) x t s ↔ HolzerGenBPReach B x t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
      constructor
      · rintro ⟨ht, r, hr, he⟩
        exact ⟨ht, r, (ih r).mp hr, (gapBinary_step x _ s).mp he⟩
      · rintro ⟨ht, r, hr, he⟩
        exact ⟨ht, r, (ih r).mpr hr, (gapBinary_step x _ s).mpr he⟩

private theorem gapBinary_accepts {n : ℕ} (B : HolzerGenProgram Bool n)
    (x : Fin n → Bool) :
    HolzerBPAccepts (gapBinaryProgram B) x ↔ HolzerGenBPAccepts B x := by
  constructor
  · rintro ⟨s, hs, ha⟩
    exact ⟨s, (gapBinary_reach B x B.depth s).mp hs, ha⟩
  · rintro ⟨s, hs, ha⟩
    exact ⟨s, (gapBinary_reach B x B.depth s).mpr hs, ha⟩

private theorem gapBinary_det {n : ℕ} (B : HolzerGenProgram Bool n)
    (hd : HolzerGenBPDeterministic B) : HolzerBPDeterministic (gapBinaryProgram B) := by
  intro t s
  have hs := hd t s
  have hn : (gapBinaryProgram B).nodes t s = gapBinaryNode (B.nodes t s) := rfl
  rw [hn]
  generalize B.nodes t s = v at hs ⊢
  cases v <;> exact hs

def gapSquareProgram {n m : ℕ} (det : Bool) (h : n = m * m)
    (hm : 0 < m) : HolzerLayeredProgram n :=
  gapBinaryProgram (holzerPackNumberProgram (gapLayers det h)
    (gapClean (gapOrigin hm)) (fun s => s = gapClean (gapTarget hm)))

theorem gapSquare_accepts {n m : ℕ} (det : Bool) (h : n = m * m)
    (hm : 0 < m) (x : Fin n → Bool) :
    HolzerBPAccepts (gapSquareProgram det h hm) x ↔
      (det = true → gapFunctional (gapBitEdge h x)) ∧
      ReflTransGen (gapBitEdge h x) (gapOrigin hm) (gapTarget hm) := by
  unfold gapSquareProgram
  rw [gapBinary_accepts, holzerPackNumberProgram_accepts]
  constructor
  · rintro ⟨s, hs, he⟩
    subst s
    exact (gapLayers_accepts det h hm x).mp hs
  · intro hs
    exact ⟨gapClean (gapTarget hm), (gapLayers_accepts det h hm x).mpr hs, rfl⟩

theorem gapSquare_width {n m : ℕ} (det : Bool) (h : n = m * m)
    (hm : 0 < m) : (gapSquareProgram det h hm).width ≤ 3 * (n + 2) ^ 1 := by
  change Fintype.card (GapState m) ≤ _
  have hc : Fintype.card (GapState m) = m * 2 + 1 := by simp [GapState]
  have hmn := Nat.le_mul_self m
  rw [hc, pow_one]
  omega

theorem gapSquare_depth {n m : ℕ} (det : Bool) (h : n = m * m)
    (hm : 0 < m) : (gapSquareProgram det h hm).depth ≤ 4 * (n + 1) ^ 2 := by
  change (gapLayers det h).length ≤ _
  have ha := gapLayers_length det h
  have hmn := Nat.le_mul_self m
  have hh : m * (m * m) ≤ (n + 1) * (n + 1) := by
    rw [← h]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two]
  exact ha.trans (Nat.mul_le_mul_left 4 hh)

theorem gapSquare_det {n m : ℕ} (h : n = m * m) (hm : 0 < m) :
    HolzerBPDeterministic (gapSquareProgram true h hm) := by
  unfold gapSquareProgram
  apply gapBinary_det
  exact holzerPackNumberProgram_det _ _ _ (gapLayers_det h)

end

end Agafonov.Holzer
