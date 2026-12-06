module
public import Agafonov.Algthermo.Heads.SelectorPairedRestart
@[expose] public section

/-!
# Jointly unused coordinates at a paired pre-read rank cut

For the physical-time increment estimate in *Selection-based
multi-head Kamae–Weiss* (§3.14.10), earlier completion times
may differ but both histories consumed the same common ranks.
A restarted private query is fresh by concatenating histories;
a restarted common query has index beyond every earlier tag.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped ENNReal Classical

private def priorReadIndex (u v : List (Fin 2 × Fin 2)) :
    (Fin u.length ⊕ Fin u.length) → (Fin (u++v).length ⊕ Fin (u++v).length) :=
  Sum.map (fun i => ⟨i.val,by simp only [List.length_append]; omega⟩)
    (fun i => ⟨i.val,by simp only [List.length_append]; omega⟩)

private def nextReadIndex (u v : List (Fin 2 × Fin 2)) :
    (Fin v.length ⊕ Fin v.length) → (Fin (u++v).length ⊕ Fin (u++v).length) :=
  Sum.map (fun i => ⟨u.length+i.val,by simp only [List.length_append]; omega⟩)
    (fun i => ⟨u.length+i.val,by simp only [List.length_append]; omega⟩)

private theorem priorReadIndex_ne_next (u v : List (Fin 2 × Fin 2))
    (i : Fin u.length ⊕ Fin u.length) (j : Fin v.length ⊕ Fin v.length) :
    priorReadIndex u v i ≠ nextReadIndex u v j := by
  intro h
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          have he := congrArg Fin.val (Sum.inl.inj h)
          change i.val = u.length+j.val at he
          have hi := i.isLt
          omega
      | inr j => contradiction
  | inr i =>
      cases j with
      | inl j => contradiction
      | inr j =>
          have he := congrArg Fin.val (Sum.inr.inj h)
          change i.val = u.length+j.val at he
          have hi := i.isLt
          omega

private theorem selectorPairedQuery_prior {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (u v : List (Fin 2 × Fin 2)) (i : Fin u.length ⊕ Fin u.length) :
    selectorPairedHistoryQueries R s p (u++v) (priorReadIndex u v i) =
      selectorPairedHistoryQueries R s p u i := by
  cases i with
  | inl i =>
      change selectorPairedRoot p (selectorFreeLeaderRoot R s p ((u++v).take i.val)) = _
      rw [List.take_append_of_le_length i.isLt.le]
      rfl
  | inr i =>
      change selectorPairedRoot p (selectorFreeTrailerRoot R s p ((u++v).take i.val) ((u++v)[i.val]).1) = _
      rw [List.take_append_of_le_length i.isLt.le,List.getElem_append_left i.isLt]
      rfl

private theorem selectorPairedQuery_next {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (u v : List (Fin 2 × Fin 2)) (B : ℕ)
    (hkept : (selectorFreeReadState R s p u).kept = p.toNat+2*B)
    (offset : Bool → ℕ × ℕ × ℕ)
    (hoffset : offset p = ((selectorFreeReadState R s p u).discarded,
      (selectorFreeReadState R s p u).moved,u.length))
    (i : Fin v.length ⊕ Fin v.length) :
    selectorPairedHistoryQueries R s p (u++v) (nextReadIndex u v i) =
      selectorPairedOffset B offset (selectorPairedHistoryQueries R (selectorFreeReadState R s p u).vertex p v i) := by
  have htake (j : ℕ) : (u++v).take (u.length+j) = u++v.take j := by
    rw [List.take_append,Nat.add_sub_cancel_left,
      List.take_of_length_le (l := u) (Nat.le_add_right _ _)]
  cases i with
  | inl i =>
      change selectorPairedRoot p (selectorFreeLeaderRoot R s p ((u++v).take (u.length+i.val))) = _
      rw [htake,selectorFreeLeaderRoot_restart R s p u (v.take i.val) B hkept]
      rw [show selectorPairedOffset B offset (selectorPairedHistoryQueries R (selectorFreeReadState R s p u).vertex p v (.inl i)) =
        selectorPairedOffset B offset (selectorPairedRoot p (selectorFreeLeaderRoot R (selectorFreeReadState R s p u).vertex p (v.take i.val))) from rfl,
        selectorPairedOffset_side,hoffset]
  | inr i =>
      change selectorPairedRoot p (selectorFreeTrailerRoot R s p ((u++v).take (u.length+i.val))
          ((u++v)[u.length+i.val]).1) = _
      rw [htake,List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [selectorFreeTrailerRoot_restart R s p u (v.take i.val) B hkept]
      rw [show selectorPairedOffset B offset (selectorPairedHistoryQueries R (selectorFreeReadState R s p u).vertex p v (.inr i)) =
        selectorPairedOffset B offset (selectorPairedRoot p (selectorFreeTrailerRoot R (selectorFreeReadState R s p u).vertex p (v.take i.val) v[i.val].1)) from rfl,
        selectorPairedOffset_side,hoffset]

/-- All queries of a restarted prescribed history are fresh with
respect to the earlier physical history on the same side. -/
theorem selectorPairedRestart_sameSide_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (u v : List (Fin 2 × Fin 2)) (B : ℕ)
    (hkept : (selectorFreeReadState R s p u).kept = p.toNat+2*B)
    (offset : Bool → ℕ × ℕ × ℕ)
    (hoffset : offset p = ((selectorFreeReadState R s p u).discarded,
      (selectorFreeReadState R s p u).moved,u.length))
    (i : Fin u.length ⊕ Fin u.length) (j : Fin v.length ⊕ Fin v.length) :
    selectorPairedHistoryQueries R s p u i ≠
      selectorPairedOffset B offset (selectorPairedHistoryQueries R (selectorFreeReadState R s p u).vertex p v j) := by
  rw [← selectorPairedQuery_prior R s p u v i,← selectorPairedQuery_next R s p u v B hkept offset hoffset j]
  intro h
  exact priorReadIndex_ne_next u v i j (selectorPairedHistory_injective R s p (u++v) h)

private theorem selectorPairedRoot_privateSide (p : Bool) (a : SelectorFreeRoots)
    (r : Bool × SelectorFreeRoots) (h : selectorPairedRoot p a = .inr r) : r.1 = p := by
  rcases a with ((⟨i,j⟩|a)|(a|a))
  · by_cases h' : i = p.toNat
    · simp [selectorPairedRoot,h'] at h
    · simp only [selectorPairedRoot,h',ite_false,Sum.inr.injEq] at h
      exact (congrArg Prod.fst h).symm
  · exact (congrArg Prod.fst (Sum.inr.inj h)).symm
  · exact (congrArg Prod.fst (Sum.inr.inj h)).symm
  · exact (congrArg Prod.fst (Sum.inr.inj h)).symm

/-- Every old shared occurrence lies strictly below the consumed
common count. Thus a restarted query on the other side is fresh
as well, regardless of that side's private cursor offsets. -/
theorem selectorPairedRestart_crossSide_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p p' : Bool) (hp : p ≠ p') (u : List (Fin 2 × Fin 2)) (B : ℕ)
    (htags : (selectorSharedWord R s p u).length = B) (offset : Bool → ℕ × ℕ × ℕ)
    (i : Fin u.length ⊕ Fin u.length) (a : SelectorFreeRoots) :
    selectorPairedHistoryQueries R s p u i ≠ selectorPairedOffset B offset (selectorPairedRoot p' a) := by
  intro h
  cases he : selectorPairedRoot p' a with
  | inl j =>
      rw [he,selectorPairedOffset] at h
      have H := selectorPairedHistory_shared_value R s p u i (j+B) h
      have hj := (List.getElem?_eq_some_iff.mp H).choose
      omega
  | inr r =>
      have hr := selectorPairedRoot_privateSide p' a r he
      rw [he,selectorPairedOffset] at h
      have hp' := selectorPairedRoot_privateSide p
        (causalPairQueries (selectorFreeLeaderRoot R s p) (selectorFreeTrailerRoot R s p) u i) _ h
      exact hp (hp'.symm.trans hr)

end Agafonov.Algthermo.Heads
