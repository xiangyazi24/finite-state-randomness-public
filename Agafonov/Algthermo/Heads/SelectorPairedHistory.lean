module
public import Agafonov.Algthermo.Heads.SelectorSharedClock
@[expose] public section

/-!
# Realizing two compatible free histories on the same shared roots

The finite paired clock of *Selection-based multi-head Kamae–Weiss*
(§3.14.10) chooses two rejoining marker histories from each
entrance. They prescribe the same common retained word, so all
of their complete read labels admit a joint root assignment.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The complete root queries of one side of a prescribed paired history. -/
def selectorPairedHistoryQueries {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) :
    Fin w.length ⊕ Fin w.length → SelectorPairedRoots :=
  selectorPairedRoot p ∘ causalPairQueries (selectorFreeLeaderRoot R s p)
    (selectorFreeTrailerRoot R s p) w

/-- The prescribed paired history fixes exactly its root queries. -/
theorem selectorPairedHistory_iff {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) (x : SelectorPairedRoots → Fin 2) :
    selectorPairedWord R s p x w.length = w ↔
      ∀ i, x (selectorPairedHistoryQueries R s p w i) = causalPairQueryValues w i := by
  unfold selectorPairedWord
  rw [causalPairWord_eq_queries]
  constructor <;> intro h i <;> cases i with
  | inl j => exact h (.inl j)
  | inr j => exact h (.inr j)

/-- The complete history from one entrance has distinct roots
within that side, including its designated common reads. -/
theorem selectorPairedHistory_injective {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2)) :
    Function.Injective (selectorPairedHistoryQueries R s p w) :=
  (selectorPairedRoot_injective p).comp (selectorFreeQueries_injective R s p w)

/-- A common root query prescribes the corresponding shared word letter. -/
theorem selectorPairedHistory_shared_value {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (w : List (Fin 2 × Fin 2))
    (i : Fin w.length ⊕ Fin w.length) (j : ℕ)
    (h : selectorPairedHistoryQueries R s p w i = .inl j) :
    (selectorSharedWord R s p w)[j]? = some (causalPairQueryValues w i) := by
  cases i with
  | inl i => exact selectorSharedQuery_value R s p w i j h
  | inr i =>
      change selectorPairedRoot p (selectorFreeTrailerRoot R s p (w.take i.val) w[i.val].1) = .inl j at h
      unfold selectorFreeTrailerRoot at h
      rw [selectorPairedRoot] at h
      contradiction

/-- If the complete source and front words use the same retained
shared word, all cross-side occurrences of a root prescribe the
same bit. Private source and front arrays remain disjoint. -/
theorem selectorPairedHistory_consistent {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (hword : selectorSharedWord R s false u = selectorSharedWord R t true v) :
    let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
    let W := Sum.elim (causalPairQueryValues u) (causalPairQueryValues v)
    ∀ i j, Q i = Q j → W i = W j := by
  intro Q W
  have cross (i : Fin u.length ⊕ Fin u.length) (j : Fin v.length ⊕ Fin v.length)
      (he : selectorPairedHistoryQueries R s false u i = selectorPairedHistoryQueries R t true v j) :
      causalPairQueryValues u i = causalPairQueryValues v j := by
    let a := causalPairQueries (selectorFreeLeaderRoot R s false) (selectorFreeTrailerRoot R s false) u i
    let b := causalPairQueries (selectorFreeLeaderRoot R t true) (selectorFreeTrailerRoot R t true) v j
    obtain ⟨n,ha,hb⟩ := (selectorPairedRoot_cross_eq a b).mp he
    have he₀ : selectorPairedHistoryQueries R s false u i = .inl n := by
      change selectorPairedRoot false a = .inl n
      rw [ha]
      rfl
    have he₁ : selectorPairedHistoryQueries R t true v j = .inl n := by
      change selectorPairedRoot true b = .inl n
      rw [hb]
      rfl
    have h₀ := selectorPairedHistory_shared_value R s false u i n he₀
    have h₁ := selectorPairedHistory_shared_value R t true v j n he₁
    rw [hword,h₁] at h₀
    exact (Option.some.inj h₀).symm
  rintro (i|i) (j|j) h
  · exact congrArg (causalPairQueryValues u) (selectorPairedHistory_injective R s false u h)
  · exact cross i j h
  · exact (cross j i h.symm).symm
  · exact congrArg (causalPairQueryValues v) (selectorPairedHistory_injective R t true v h)

/-- Every pair of finite physical words sharing its prescribed
retained letters is realized by a single joint root assignment. -/
theorem selectorPairedHistory_realize {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (hword : selectorSharedWord R s false u = selectorSharedWord R t true v) :
    ∃ x : SelectorPairedRoots → Fin 2,
      selectorPairedWord R s false x u.length = u ∧ selectorPairedWord R t true x v.length = v := by
  let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
  let W := Sum.elim (causalPairQueryValues u) (causalPairQueryValues v)
  let x (r : SelectorPairedRoots) := if h : ∃ i, Q i = r then W (Classical.choose h) else 0
  have hx (i : (Fin u.length ⊕ Fin u.length) ⊕ (Fin v.length ⊕ Fin v.length)) : x (Q i) = W i := by
    let h : ∃ j, Q j = Q i := ⟨i,rfl⟩
    rw [show x (Q i) = W (Classical.choose h) from dite_eq_left h]
    exact selectorPairedHistory_consistent R s t u v hword (Classical.choose h) i (Classical.choose_spec h)
  refine ⟨x,?_,?_⟩
  · apply (selectorPairedHistory_iff R s false u x).mpr
    exact fun i => hx (.inl i)
  · apply (selectorPairedHistory_iff R t true v x).mpr
    exact fun i => hx (.inr i)

end Agafonov.Algthermo.Heads
