module
public import Agafonov.Algthermo.Heads.SelectorPairedRoots
public import Agafonov.Algthermo.Heads.SelectorMarkedParity
public import Agafonov.Algthermo.Heads.MarkedMacroStop
@[expose] public section

/-!
# Shared indices and marked physical words of the free selector

The source and front clocks of *Selection-based multi-head Kamae–Weiss*
(§3.14.10–12) use opposite absolute retained parities. Starting
immediately before the designated retention makes the next common
root index exactly the number of previous marked reads.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The free physical selector with cached trailer state and paired fresh labels. -/
abbrev selectorFreeControl {q : ℕ} (R : SelectionRule 2 1 (Fin q)) :
    Selector (Fin 2 × Fin 2) (Fin q × Fin 2) :=
  ⟨freeSelectorStep R,fun s => R.accepts s.1,(R.start,0)⟩

/-- The ordered common letter word of a prescribed free history,
with the initial parity chosen to be the designated parity. -/
def selectorSharedWord {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (w : List (Fin 2 × Fin 2)) : List (Fin 2) :=
  markedTagWord (selectorMarkedParity (selectorFreeControl R) p).step
    (selectorMarkedParity (selectorFreeControl R) p).keep Prod.fst (s,p) w

/-- The common word contains the even-indexed subsequence of the
retentions since the prescribed entering parity. -/
theorem selectorSharedWord_length {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (w : List (Fin 2 × Fin 2)) :
    (selectorSharedWord R s p w).length = (selectorFreeCount R s w+1)/2 := by
  unfold selectorSharedWord
  rw [selectorMarkedParity_tags]
  simp only [ite_true,selectorParitySplit_lengths,List.length_map]
  rfl

/-- A leader query is a common root exactly when it is retained at
the designated parity, and its index is the previous common count. -/
theorem selectorPairedLeader_shared_iff {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (i : ℕ) :
    selectorPairedRoot p (selectorFreeLeaderRoot R s p w) = .inl i ↔
      R.accepts (selectorFreeReadState R s p w).vertex.1 = true ∧
      (selectorFreeReadState R s p w).kept%2 = p.toNat ∧
      (selectorSharedWord R s p w).length = i := by
  let z := selectorFreeReadState R s p w
  have hcount : z.kept = p.toNat+selectorFreeCount R s w := (selectorFreeReadState_vertex_count R s p w).2
  unfold selectorFreeLeaderRoot
  change selectorPairedRoot p (.inl (if R.accepts z.vertex.1 then .inl (z.kept%2,z.kept/2)
    else .inr z.discarded)) = .inl i ↔ R.accepts z.vertex.1 = true ∧
      z.kept%2 = p.toNat ∧ (selectorSharedWord R s p w).length = i
  by_cases h : R.accepts z.vertex.1 = true
  · rw [ite_eq_left h,selectorPairedRoot]
    by_cases hp : z.kept%2 = p.toNat
    · rw [ite_eq_left hp]
      have hi : z.kept/2 = (selectorSharedWord R s p w).length := by
        rw [selectorSharedWord_length,hcount]
        rw [hcount] at hp
        cases hpar : p <;> simp only [hpar,Bool.toNat_false,Bool.toNat_true] at hp ⊢ <;> omega
      simp only [Sum.inl.injEq,h,hp,true_and,hi]
    · rw [ite_eq_right hp]
      simp only [Sum.inr_ne_inl,h,hp,true_and,false_and]
  · rw [ite_eq_right h,selectorPairedRoot]
    simp [h]

/-- A prescribed pre-read designated-rank boundary has consumed an
exact number of complete even/odd retention pairs. -/
theorem selectorSharedStop_iff {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (n : ℕ) (w : List (Fin 2 × Fin 2)) :
    markedClockStop (selectorMarkedParity (selectorFreeControl R) p).step
      (selectorMarkedParity (selectorFreeControl R) p).keep Prod.fst (s,p) n w ↔
    R.accepts (selectorFreeReadState R s p w).vertex.1 = true ∧
      (selectorFreeReadState R s p w).kept = p.toNat+2*n := by
  let M := selectorParityLift (selectorFreeControl R)
  let z := selectorFreeReadState R s p w
  have hp := selectorFreeReadState_vertex_count R s p w
  have hfold (t : (Fin q × Fin 2) × Bool) (u : List (Fin 2 × Fin 2)) :
      u.foldl M.step t = M.run t u := by
    induction u generalizing t with
    | nil => rfl
    | cons a u ih => exact ih (M.step t a)
  have hbase (t : Fin q × Fin 2) (u : List (Fin 2 × Fin 2)) :
      u.foldl (freeSelectorStep R) t = (selectorFreeControl R).run t u := by
    induction u generalizing t with
    | nil => rfl
    | cons a u ih => exact ih (freeSelectorStep R t a)
  have h₁ : (M.run (s,p) w).1 = z.vertex := by
    rw [show M = selectorParityLift (selectorFreeControl R) from rfl,selectorParityLift_run_fst]
    exact (hbase s w).symm.trans hp.1.symm
  have h₂ : (M.run (s,p) w).2 =
      if selectorFreeCount R s w%2 = 0 then p else !p :=
    selectorParityLift_run_snd (selectorFreeControl R) (s,p) w
  unfold markedClockStop
  change (selectorMarkedParity (selectorFreeControl R) p).keep (w.foldl M.step (s,p)) = true ∧
    (selectorSharedWord R s p w).length = n ↔ _
  rw [hfold,selectorSharedWord_length]
  change (R.accepts (M.run (s,p) w).1.1 && ((M.run (s,p) w).2 == p)) = true ∧ _ ↔ _
  change (R.accepts (M.run (s,p) w).1.1 && ((M.run (s,p) w).2 == p)) = true ∧
    (selectorFreeCount R s w+1)/2 = n ↔ R.accepts z.vertex.1 = true ∧ z.kept = p.toNat+2*n
  have hcount : z.kept = p.toNat+selectorFreeCount R s w := hp.2
  rw [h₁,h₂,hcount]
  by_cases hc : selectorFreeCount R s w%2 = 0
  · simp only [hc,ite_true,beq_self_eq_true,Bool.and_true]
    apply and_congr_right
    intro _
    omega
  · have hn : ((!p) == p) = false := by cases p <;> rfl
    rw [ite_eq_right hc,hn]
    simp only [Bool.and_false,Bool.false_eq_true,false_and]
    constructor
    · simp
    · rintro ⟨_,H⟩
      omega

/-- A marked pre-read cut reaches the physical control and restores
the entering designated parity. -/
theorem selectorSharedStop_exit {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (n : ℕ) (w : List (Fin 2 × Fin 2))
    (h : markedClockStop (selectorMarkedParity (selectorFreeControl R) p).step
      (selectorMarkedParity (selectorFreeControl R) p).keep Prod.fst (s,p) n w) :
    w.foldl (selectorMarkedParity (selectorFreeControl R) p).step (s,p) =
      ((selectorFreeReadState R s p w).vertex,p) := by
  let M := selectorParityLift (selectorFreeControl R)
  have hfold (t : (Fin q × Fin 2) × Bool) (u : List (Fin 2 × Fin 2)) :
      u.foldl M.step t = M.run t u := by
    induction u generalizing t with
    | nil => rfl
    | cons a u ih => exact ih (M.step t a)
  have hbase (t : Fin q × Fin 2) (u : List (Fin 2 × Fin 2)) :
      (selectorFreeControl R).run t u = u.foldl (freeSelectorStep R) t := by
    induction u generalizing t with
    | nil => rfl
    | cons a u ih => exact ih (freeSelectorStep R t a)
  have hp := selectorFreeReadState_vertex_count R s p w
  change w.foldl M.step (s,p) = _
  rw [hfold]
  apply Prod.ext
  · change ((selectorParityLift (selectorFreeControl R)).run (s,p) w).1 = _
    rw [selectorParityLift_run_fst,hbase]
    exact hp.1.symm
  · have hcount := ((selectorSharedStop_iff R s p n w).mp h).2
    have hpar : selectorFreeCount R s w % 2 = 0 := by omega
    change ((selectorParityLift (selectorFreeControl R)).run (s,p) w).2 = p
    rw [selectorParityLift_run_snd]
    change (if selectorFreeCount R s w%2 = 0 then p else !p) = p
    rw [ite_eq_left hpar]

/-- A shared query in the physical history prescribes exactly the
corresponding letter of its common tag word. -/
theorem selectorSharedQuery_value {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (i : Fin w.length) (j : ℕ)
    (hj : selectorPairedRoot p (selectorFreeLeaderRoot R s p (w.take i.val)) = .inl j) :
    (selectorSharedWord R s p w)[j]? = some w[i.val].1 := by
  let u := w.take i.val
  let trail := w.drop (i.val+1)
  let z := selectorFreeReadState R s p u
  obtain ⟨hkeep,hpar,hlen⟩ := (selectorPairedLeader_shared_iff R s p u j).mp hj
  have hc : z.kept = p.toNat+selectorFreeCount R s u := (selectorFreeReadState_vertex_count R s p u).2
  have hcnt : z.kept = p.toNat+2*j := by
    rw [selectorSharedWord_length] at hlen
    change z.kept%2 = p.toNat at hpar
    cases hp : p <;> simp only [hp,Bool.toNat_false,Bool.toNat_true] at hc hpar ⊢ <;> omega
  have hstop := (selectorSharedStop_iff R s p j u).2 ⟨hkeep,hcnt⟩
  let M := selectorMarkedParity (selectorFreeControl R) p
  have hmark : M.keep (u.foldl M.step (s,p)) = true := hstop.1
  have hw : w = u++(w[i.val]::trail) := by
    have H := List.take_append_drop (i.val+1) w
    rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc] at H
    exact H.symm
  unfold selectorSharedWord
  have htag : markedTagWord M.step M.keep Prod.fst (s,p) w =
      markedTagWord M.step M.keep Prod.fst (s,p) u ++
        (w[i.val].1 :: markedTagWord M.step M.keep Prod.fst
          (M.step (u.foldl M.step (s,p)) w[i.val]) trail) := by
    conv_lhs => rw [hw,markedTagWord_append,markedTagWord,ite_eq_left hmark]
  change (markedTagWord M.step M.keep Prod.fst (s,p) w)[j]? = _
  change (markedTagWord M.step M.keep Prod.fst (s,p) u).length = j at hlen
  rw [htag,List.getElem?_append_right hlen.le,hlen,Nat.sub_self]
  rfl

end Agafonov.Algthermo.Heads
