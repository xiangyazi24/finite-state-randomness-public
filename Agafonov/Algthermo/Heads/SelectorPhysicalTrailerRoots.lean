module
public import Agafonov.Algthermo.Heads.SelectorPhysicalLeaderRoots
@[expose] public section

/-!
# Raw corridor and dummy addresses of the paired histories

The quiet corridor in *Selection-based multi-head Kamae–Weiss*
(§3.14.12) lies before both leader intervals. The source's new
trailer reads end at or before the front entrance. The front's
new reads are strictly beyond that entrance, and the two dummy
streams use distinct extrapolated raw coordinates.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The raw coordinate of a given paired word's new trailer letter
or its private unused dummy bit. -/
def selectorPhysicalTrailerAddress {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (base H : ℕ) (i : Fin w.length) : ℕ :=
  let z := selectorFreeReadState R s p (w.take i.val)
  if (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0 then base+z.moved+1
  else H+2*i.val+p.toNat

/-- The free query and physical address have the same corridor
counter on an advance and the same private round on a hold. -/
theorem selectorPhysicalTrailerAddress_cases {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (base H : ℕ) (i : Fin w.length) :
    let z := selectorFreeReadState R s p (w.take i.val)
    (selectorPhysicalTrailerAddress R s p w base H i = base+z.moved+1 ∧
      selectorPairedHistoryQueries R s p w (.inr i) = .inr (p,.inr (.inl z.moved))) ∨
    (selectorPhysicalTrailerAddress R s p w base H i = H+2*i.val+p.toNat ∧
      selectorPairedHistoryQueries R s p w (.inr i) = .inr (p,.inr (.inr i.val))) := by
  intro z
  let move := (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0
  change ((if move then base+z.moved+1 else H+2*i.val+p.toNat) = _ ∧
    selectorPairedRoot p (.inr (if move then .inl z.moved else .inr (w.take i.val).length)) = _) ∨ _
  cases hm : move
  · right
    change (if move then base+z.moved+1 else H+2*i.val+p.toNat) = _ ∧
      selectorPairedRoot p (.inr (if move then .inl z.moved else .inr (w.take i.val).length)) = _
    simp only [hm,Bool.false_eq_true,ite_false,selectorPairedRoot,List.length_take,min_eq_left i.isLt.le,true_and]
  · left
    simp only [ite_true,selectorPairedRoot,true_and]

/-- Inside a single clock, equal raw trailer addresses imply equal
free queries. The corridor and dummy ranges are disjoint. -/
theorem selectorPhysicalTrailerAddress_sep {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (base H : ℕ)
    (hc : ∀ i : Fin w.length, selectorPairedHistoryQueries R s p w (.inr i) =
      .inr (p,.inr (.inl (selectorFreeReadState R s p (w.take i.val)).moved)) →
      base+(selectorFreeReadState R s p (w.take i.val)).moved+1 < H)
    (i j : Fin w.length) (h : selectorPhysicalTrailerAddress R s p w base H i =
      selectorPhysicalTrailerAddress R s p w base H j) :
    selectorPairedHistoryQueries R s p w (.inr i) = selectorPairedHistoryQueries R s p w (.inr j) := by
  rcases selectorPhysicalTrailerAddress_cases R s p w base H i with ⟨hi,qi⟩|⟨hi,qi⟩ <;>
    rcases selectorPhysicalTrailerAddress_cases R s p w base H j with ⟨hj,qj⟩|⟨hj,qj⟩
  · rw [hi,hj] at h
    rw [qi,qj]
    have he : (selectorFreeReadState R s p (w.take i.val)).moved =
        (selectorFreeReadState R s p (w.take j.val)).moved := by omega
    rw [he]
  · rw [hi,hj] at h
    have H := hc i qi
    omega
  · rw [hi,hj] at h
    have H := hc j qj
    omega
  · rw [hi,hj] at h
    have he : i = j := Fin.ext (by omega)
    rw [he]

/-- Cross-side trailer addresses are disjoint when the source's new
corridor queries end at the front's entering trailer position. -/
theorem selectorPhysicalTrailerAddress_cross_ne {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (l m H : ℕ)
    (hsource : ∀ i : Fin u.length, selectorPairedHistoryQueries R s false u (.inr i) =
      .inr (false,.inr (.inl (selectorFreeReadState R s false (u.take i.val)).moved)) →
      l+(selectorFreeReadState R s false (u.take i.val)).moved+1 ≤ m)
    (hfront : ∀ i : Fin v.length, selectorPairedHistoryQueries R t true v (.inr i) =
      .inr (true,.inr (.inl (selectorFreeReadState R t true (v.take i.val)).moved)) →
      m+(selectorFreeReadState R t true (v.take i.val)).moved+1 < H)
    (hm : m < H) (i : Fin u.length) (j : Fin v.length) :
    selectorPhysicalTrailerAddress R s false u l H i ≠ selectorPhysicalTrailerAddress R t true v m H j := by
  intro h
  rcases selectorPhysicalTrailerAddress_cases R s false u l H i with ⟨hi,qi⟩|⟨hi,_⟩ <;>
    rcases selectorPhysicalTrailerAddress_cases R t true v m H j with ⟨hj,qj⟩|⟨hj,_⟩
  · rw [hi,hj] at h
    have hs := hsource i qi
    omega
  · rw [hi,hj] at h
    have hs := hsource i qi
    omega
  · rw [hi,hj] at h
    have hf := hfront j qj
    omega
  · rw [hi,hj] at h
    simp only [Bool.toNat_false,Bool.toNat_true] at h
    omega

/-- A trailer or dummy address lies outside the full leader span
once the new corridor positions all precede its left endpoint. -/
theorem selectorPhysicalTrailerAddress_region {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (base a H : ℕ)
    (hc : ∀ i : Fin w.length, selectorPairedHistoryQueries R s p w (.inr i) =
      .inr (p,.inr (.inl (selectorFreeReadState R s p (w.take i.val)).moved)) →
      base+(selectorFreeReadState R s p (w.take i.val)).moved+1 < a)
    (i : Fin w.length) : selectorPhysicalTrailerAddress R s p w base H i < a ∨
      H ≤ selectorPhysicalTrailerAddress R s p w base H i := by
  rcases selectorPhysicalTrailerAddress_cases R s p w base H i with ⟨h,hq⟩|⟨h,_⟩
  · exact Or.inl (h.symm ▸ hc i hq)
  · exact Or.inr (by rw [h]; omega)

/-- The actual trailer position is monotone because each motion
increments it by zero or one. -/
theorem selectorPhysicalPosition_monotone {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) :
    Monotone (fun n => (R.run x n).2 0) :=
  monotone_nat_of_le_succ (fun n => by rw [selectorPhysicalMove_position]; exact Nat.le_add_right _ _)

/-- On a matched physical history the free advance address is the
actual newly read trailer position, and the dummy address is the
fixed private raw coordinate. -/
theorem selectorPhysicalTrailerAddress_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (a n H : ℕ) (p : Bool) (s : Fin q × Fin 2)
    (l : ℕ) (w : List (Fin 2 × Fin 2)) (hs : s = selectorFreeState R x a) (hl : l = (R.run x a).2 0)
    (hw : w = selectorPhysicalHistory R x (fun j => raw (H+2*(j-a)+p.toNat)) a n)
    (i : Fin w.length) :
    let Q := selectorPairedHistoryQueries R s p w (.inr i)
    let k := (selectorFreeReadState R s p (w.take i.val)).moved
    (Q = .inr (p,.inr (.inl k)) →
      selectorPhysicalTrailerAddress R s p w l H i = (R.run x (a+i.val+1)).2 0 ∧
      w[i.val].2 = x ((R.run x (a+i.val+1)).2 0)) ∧
    (Q = .inr (p,.inr (.inr i.val)) →
      selectorPhysicalTrailerAddress R s p w l H i = H+2*i.val+p.toNat ∧
      w[i.val].2 = raw (H+2*i.val+p.toNat)) := by
  subst s l w
  let dummy (j : ℕ) := raw (H+2*(j-a)+p.toNat)
  have hi : i.val < n := i.isLt.trans_le
      (le_of_eq (selectorPhysicalHistory_length R x dummy a n))
  have ht := selectorPhysicalHistory_take R x dummy a n i.val hi.le
  have hs := selectorPhysicalHistory_state R x dummy a i.val p
  let w := selectorPhysicalHistory R x dummy a n
  let z := selectorFreeReadState R (selectorFreeState R x a) p (w.take i.val)
  have hv : z.vertex = selectorFreeState R x (a+i.val) := by
    change (selectorFreeReadState R (selectorFreeState R x a) p (w.take i.val)).vertex = _
    rw [show w.take i.val = selectorPhysicalHistory R x dummy a i.val from ht]
    exact hs.1
  have hmoved : z.moved+(R.run x a).2 0 = (R.run x (a+i.val)).2 0 := by
    change (selectorFreeReadState R (selectorFreeState R x a) p (w.take i.val)).moved+_ = _
    rw [show w.take i.val = selectorPhysicalHistory R x dummy a i.val from ht]
    exact hs.2.2
  have hlabel : w[i.val] = selectorPhysicalLabel R x dummy (a+i.val) := by
    simp only [w,selectorPhysicalHistory,prefixList,List.getElem_ofFn]
  have hmove : (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0 = selectorPhysicalMove R x (a+i.val) := by
    rw [hv,hlabel]
    rfl
  intro Q k
  change (Q = .inr (p,.inr (.inl z.moved)) → _) ∧ (Q = .inr (p,.inr (.inr i.val)) → _)
  have hQ : Q = selectorPairedRoot p (.inr (if selectorPhysicalMove R x (a+i.val) then .inl z.moved else .inr (w.take i.val).length)) := by
    change selectorPairedRoot p (.inr (if (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0 then
      .inl z.moved else .inr (w.take i.val).length)) = _
    rw [hmove]
  constructor
  · intro h
    have hmv : selectorPhysicalMove R x (a+i.val) = true := by
      cases hm : selectorPhysicalMove R x (a+i.val)
      · rw [hQ,hm] at h
        simp [selectorPairedRoot] at h
      · rfl
    change (if (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0 then _ else _) = _ ∧ _
    constructor
    · rw [hmove,hmv,ite_eq_left (show true = true from rfl),selectorPhysicalMove_position,hmv,Bool.toNat_true]
      change (R.run x a).2 0+z.moved+1 = (R.run x (a+i.val)).2 0+1
      omega
    · rw [hlabel]
      simp only [selectorPhysicalLabel,hmv,ite_true]
  · intro h
    have hmv : selectorPhysicalMove R x (a+i.val) = false := by
      cases hm : selectorPhysicalMove R x (a+i.val)
      · rfl
      · rw [hQ,hm] at h
        simp [selectorPairedRoot] at h
    change (if (R.step z.vertex.1 (fun _ => z.vertex.2,w[i.val].1)).2 0 then _ else _) = _ ∧ _
    rw [hmove,hmv,hlabel]
    simp only [Bool.false_eq_true,ite_false,selectorPhysicalLabel,hmv,dummy,Nat.add_sub_cancel_left,true_and]

end Agafonov.Algthermo.Heads
