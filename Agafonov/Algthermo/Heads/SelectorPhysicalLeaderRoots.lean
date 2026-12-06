module
public import Agafonov.Algthermo.Heads.SelectorPhysicalHistory
@[expose] public section

/-!
# Physical representatives of the retained shared roots

For a continuously copied interval in *Selection-based multi-head
Kamae–Weiss* (§3.14.12), each front odd read uses the source even
position represented by the same free common root. All other leader
coordinates remain in their respective physical intervals.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- Given complete physical words, the front leader query has a
source representative exactly when its prescribed root matches one
of the source leader queries. -/
def selectorFrontRootAddress {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b : ℕ) (i : Fin v.length) : ℕ :=
  if h : ∃ j : Fin u.length,
      selectorPairedHistoryQueries R s false u (.inl j) = selectorPairedHistoryQueries R t true v (.inl i) then
    a+(Classical.choose h).val else b+i.val

/-- A front leader either has its matched source representative or
its own physical coordinate. -/
theorem selectorFrontRootAddress_cases {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b : ℕ) (i : Fin v.length) :
    (∃ j : Fin u.length, selectorFrontRootAddress R s t u v a b i = a+j.val ∧
      selectorPairedHistoryQueries R s false u (.inl j) = selectorPairedHistoryQueries R t true v (.inl i)) ∨
    (selectorFrontRootAddress R s t u v a b i = b+i.val ∧
      ∀ j : Fin u.length, selectorPairedHistoryQueries R s false u (.inl j) ≠ selectorPairedHistoryQueries R t true v (.inl i)) := by
  unfold selectorFrontRootAddress
  split
  next h => exact Or.inl ⟨Classical.choose h,rfl,Classical.choose_spec h⟩
  next h => exact Or.inr ⟨rfl,fun j hj => h ⟨j,hj⟩⟩

/-- Absolute raw coordinates representing the two leader query lists. -/
def selectorPhysicalLeaderAddress {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b : ℕ) : Fin u.length ⊕ Fin v.length → ℕ
  | .inl i => a+i.val
  | .inr i => selectorFrontRootAddress R s t u v a b i

/-- The leader representatives occupy only the two disjoint leader intervals. -/
theorem selectorPhysicalLeaderAddress_range {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b H : ℕ)
    (hab : a+u.length ≤ b) (hb : b+v.length ≤ H) (i : Fin u.length ⊕ Fin v.length) :
    a ≤ selectorPhysicalLeaderAddress R s t u v a b i ∧ selectorPhysicalLeaderAddress R s t u v a b i < H := by
  cases i with
  | inl i =>
      change a ≤ a+i.val ∧ a+i.val < H
      have hi := i.isLt
      omega
  | inr i =>
      change a ≤ selectorFrontRootAddress R s t u v a b i ∧ selectorFrontRootAddress R s t u v a b i < H
      rcases selectorFrontRootAddress_cases R s t u v a b i with ⟨j,hj,_⟩|⟨hi,_⟩
      · rw [hj]
        have hj' := j.isLt
        omega
      · rw [hi]
        have hi' := i.isLt
        omega

/-- Equal physical leader representatives can only identify equal
prescribed free roots, including the actual shared source copies. -/
theorem selectorPhysicalLeaderAddress_sep {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b : ℕ) (hab : a+u.length ≤ b) :
    let Q := Sum.elim (fun i : Fin u.length => selectorPairedHistoryQueries R s false u (.inl i))
      (fun i : Fin v.length => selectorPairedHistoryQueries R t true v (.inl i))
    ∀ i j, selectorPhysicalLeaderAddress R s t u v a b i = selectorPhysicalLeaderAddress R s t u v a b j → Q i = Q j := by
  intro Q
  have cross (i : Fin u.length) (j : Fin v.length) (h : a+i.val = selectorFrontRootAddress R s t u v a b j) :
      Q (.inl i) = Q (.inr j) := by
    rcases selectorFrontRootAddress_cases R s t u v a b j with ⟨k,hk,hq⟩|⟨hj,_⟩
    · rw [hk] at h
      have he : i = k := Fin.ext (by omega)
      subst k
      exact hq
    · rw [hj] at h
      have hi := i.isLt
      omega
  rintro (i|i) (j|j) h
  · have he : i = j := Fin.ext (by change a+i.val = a+j.val at h; omega)
    rw [he]
  · exact cross i j h
  · exact (cross j i h.symm).symm
  · change selectorFrontRootAddress R s t u v a b i = selectorFrontRootAddress R s t u v a b j at h
    rcases selectorFrontRootAddress_cases R s t u v a b i with ⟨k,hk,hqk⟩|⟨hi,_⟩ <;>
      rcases selectorFrontRootAddress_cases R s t u v a b j with ⟨l,hl,hql⟩|⟨hj,_⟩
    · rw [hk,hl] at h
      have he : k = l := Fin.ext (by omega)
      subst l
      exact hqk.symm.trans hql
    · rw [hk,hj] at h
      have hk' := k.isLt
      omega
    · rw [hi,hl] at h
      have hl' := l.isLt
      omega
    · rw [hi,hj] at h
      have he : i = j := Fin.ext (by omega)
      rw [he]

/-- A marked front leader of a completed synchronized pair always
has a source representative among the complete source reads. -/
theorem selectorFrontRootAddress_hasSource {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (B : ℕ)
    (hu : selectorClockBoundary R s false B u) (hv : selectorClockBoundary R t true B v)
    (i : Fin v.length) (k : ℕ) (hi : selectorPairedHistoryQueries R t true v (.inl i) = .inl k) :
    ∃ j : Fin u.length, selectorPairedHistoryQueries R s false u (.inl j) = selectorPairedHistoryQueries R t true v (.inl i) := by
  have H := selectorPairedHistory_shared_value R t true v (.inl i) k hi
  have hk := (List.getElem?_eq_some_iff.mp H).choose
  have hlen : (selectorSharedWord R t true v).length = B := hv.2
  rw [hlen] at hk
  obtain ⟨j,hj⟩ := selectorClockBoundary_shared_exists R s false B u hu k hk
  exact ⟨j,hj.trans hi.symm⟩

/-- Matching a guessed physical leader word gives both the actual
leader values and the corresponding designated rank of each common root. -/
theorem selectorPhysicalLeader_actual {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n : ℕ) (p : Bool) (s : Fin q × Fin 2)
    (w : List (Fin 2 × Fin 2)) (hs : s = selectorFreeState R x a)
    (hw : w = selectorPhysicalHistory R x dummy a n) (i : Fin w.length) :
    w[i.val].1 = x (a+i.val) ∧ ∀ k : ℕ,
      selectorPairedHistoryQueries R s p w (.inl i) = .inl k ↔
      adaptiveFlag R x (a+i.val) ∧ retained (adaptiveFlag R x) (a+i.val) = retained (adaptiveFlag R x) a+2*k := by
  subst s w
  refine ⟨?_,?_⟩
  · simp only [selectorPhysicalHistory,prefixList,List.getElem_ofFn,selectorPhysicalLabel]
  · intro k
    have hi : i.val < n := i.isLt.trans_le
      (le_of_eq (selectorPhysicalHistory_length R x dummy a n))
    change selectorPairedRoot p (selectorFreeLeaderRoot R (selectorFreeState R x a) p
      ((selectorPhysicalHistory R x dummy a n).take i.val)) = .inl k ↔ _
    rw [selectorPhysicalHistory_take R x dummy a n i.val hi.le]
    exact selectorPhysicalHistory_shared R x dummy a i.val k p

end
end Agafonov.Algthermo.Heads
