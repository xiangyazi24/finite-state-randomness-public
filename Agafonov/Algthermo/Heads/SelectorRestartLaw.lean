module
public import Agafonov.Algthermo.Heads.SelectorRestartFreshness
public import Agafonov.Algthermo.Heads.SelectorClockFootprint
public import Agafonov.Algthermo.Heads.StoppedReplayMass
@[expose] public section

/-!
# Conditional finite root law at synchronized paired rank boundaries

The physical-time conditional atom in *Selection-based multi-head
Kamae–Weiss* (§3.14.10) conditions only on two complete histories
through the preceding common rank. The remaining roots that can
be queried in a finite restarted experiment have their fair law.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The joint query footprint of two past paired histories. -/
def selectorPairedPastRoots {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) : Finset SelectorPairedRoots :=
  (Finset.univ.image (selectorPairedHistoryQueries R s false u)) ∪
    (Finset.univ.image (selectorPairedHistoryQueries R t true v))

/-- Every root that can occur in either restarted physical horizon
is unused in the two earlier histories at a common-rank boundary. -/
theorem selectorPairedRestart_footprint_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (B H : ℕ)
    (hu : selectorClockBoundary R s false B u) (hv : selectorClockBoundary R t true B v)
    (a : SelectorPairedRoots)
    (ha : a ∈ selectorClockFootprint R (selectorFreeReadState R s false u).vertex false H ∪
      selectorClockFootprint R (selectorFreeReadState R t true v).vertex true H) :
    selectorPairedOffset B (selectorPairedHistoryOffset R s t u v) a ∉ selectorPairedPastRoots R s t u v := by
  let offset := selectorPairedHistoryOffset R s t u v
  have hku := ((selectorSharedStop_iff R s false B u).mp hu).2
  have hkv := ((selectorSharedStop_iff R t true B v).mp hv).2
  have htagsU : (selectorSharedWord R s false u).length = B := hu.2
  have htagsV : (selectorSharedWord R t true v).length = B := hv.2
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
      rw [← hj] at hi
      exact selectorPairedRestart_sameSide_fresh R s false u (List.ofFn w) B hku offset rfl i j hi
    · obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
      rw [← hj] at hi
      exact selectorPairedRestart_crossSide_fresh R s false true (by decide) u B htagsU offset i
        (causalPairQueries (selectorFreeLeaderRoot R (selectorFreeReadState R t true v).vertex true)
          (selectorFreeTrailerRoot R (selectorFreeReadState R t true v).vertex true) (List.ofFn w) j) hi
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
      rw [← hj] at hi
      exact selectorPairedRestart_crossSide_fresh R t true false (by decide) v B htagsV offset i
        (causalPairQueries (selectorFreeLeaderRoot R (selectorFreeReadState R s false u).vertex false)
          (selectorFreeTrailerRoot R (selectorFreeReadState R s false u).vertex false) (List.ofFn w) j) hi
    · obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
      rw [← hj] at hi
      exact selectorPairedRestart_sameSide_fresh R t true v (List.ofFn w) B hkv offset rfl i j hi

/-- A finite test of the restarted future roots factors out of
any prescribed joint stopped-prefix cylinder. The test may depend
on the two reached vertices, without conditioning on a future
completion or a random physical offset. -/
theorem selectorPairedRestart_test_mass {q n : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (B H : ℕ)
    (hu : selectorClockBoundary R s false B u) (hv : selectorClockBoundary R t true B v)
    (a : Fin n → SelectorPairedRoots) (ha : Function.Injective a)
    (hfuture : ∀ j, a j ∈ selectorClockFootprint R (selectorFreeReadState R s false u).vertex false H ∪
      selectorClockFootprint R (selectorFreeReadState R t true v).vertex true H)
    (test : (Fin n → Fin 2) → Prop) :
    let P : Set (SelectorPairedRoots → Fin 2) := {x | selectorPairedWord R s false x u.length = u ∧
      selectorPairedWord R t true x v.length = v}
    let shift := selectorPairedOffset B (selectorPairedHistoryOffset R s t u v)
    fairRootLaw SelectorPairedRoots (P ∩ {x | test (fun j => x (shift (a j)))}) =
      fairRootLaw SelectorPairedRoots P*rootTestFraction test := by
  intro P shift
  let Q := selectorPairedPastRoots R s t u v
  have hlocal (x y : SelectorPairedRoots → Fin 2) (h : ∀ i ∈ Q, x i = y i) : x ∈ P ↔ y ∈ P := by
    change (selectorPairedWord R s false x u.length = u ∧ selectorPairedWord R t true x v.length = v) ↔
      (selectorPairedWord R s false y u.length = u ∧ selectorPairedWord R t true y v.length = v)
    rw [selectorPairedHistory_iff,selectorPairedHistory_iff,selectorPairedHistory_iff,selectorPairedHistory_iff]
    have he₀ (i : Fin u.length ⊕ Fin u.length) : x (selectorPairedHistoryQueries R s false u i) =
        y (selectorPairedHistoryQueries R s false u i) := h _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have he₁ (i : Fin v.length ⊕ Fin v.length) : x (selectorPairedHistoryQueries R t true v i) =
        y (selectorPairedHistoryQueries R t true v i) := h _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [he₀,he₁]
  exact fairRoot_finiteEvent_test Q P hlocal (shift ∘ a)
    ((selectorPairedOffset_injective B (selectorPairedHistoryOffset R s t u v)).comp ha)
    (fun j => selectorPairedRestart_footprint_fresh R s t u v B H hu hv (a j) (hfuture j)) test

end
end Agafonov.Algthermo.Heads
