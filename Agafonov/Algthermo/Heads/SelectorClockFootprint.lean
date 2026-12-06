module
public import Agafonov.Algthermo.Heads.SelectorPhysicalMarkers
@[expose] public section

/-!
# Finite primitive support of capped paired clock blocks

The local physical-time atom argument in *Selection-based
multi-head Kamae–Weiss* (§3.14.10) permits arbitrarily long
free waiting. A fixed finite physical horizon only queries a
finite set of primitive inputs over all possible complete histories.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- All possible queries of one prescribed side during a physical horizon. -/
def selectorClockFootprint {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (H : ℕ) : Finset SelectorPairedRoots :=
  (Finset.univ : Finset (Fin H → Fin 2 × Fin 2)).biUnion (fun w =>
    Finset.univ.image (selectorPairedHistoryQueries R s p (List.ofFn w)))

/-- The finite footprint contains every queried root of the
actual complete history of the specified physical horizon. -/
theorem selectorClockFootprint_mem {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (H : ℕ) (w : List (Fin 2 × Fin 2)) (h : w.length = H)
    (i : Fin w.length ⊕ Fin w.length) :
    selectorPairedHistoryQueries R s p w i ∈ selectorClockFootprint R s p H := by
  let v (j : Fin H) := w[j.val]'(h.symm ▸ j.isLt)
  have hv : List.ofFn v = w := by
    apply List.ext_getElem (by rw [List.length_ofFn,h])
    intro j hj _
    simp only [List.getElem_ofFn,v]
  unfold selectorClockFootprint
  refine Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,?_⟩
  rw [hv]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Agreement on the finite footprint determines the complete
physical history at the cap. -/
theorem selectorPairedWord_congr_footprint {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (H : ℕ) (x y : SelectorPairedRoots → Fin 2)
    (h : ∀ i ∈ selectorClockFootprint R s p H, x i = y i) :
    selectorPairedWord R s p x H = selectorPairedWord R s p y H := by
  let u := selectorPairedWord R s p x H
  have hu : u.length = H := causalPairWord_length _ _ _ _
  have hx : selectorPairedWord R s p x u.length = u := by rw [hu]
  have hy : selectorPairedWord R s p y u.length = u := by
    apply (selectorPairedHistory_iff R s p u y).mpr
    have hx' := (selectorPairedHistory_iff R s p u x).mp hx
    intro i
    rw [← h _ (selectorClockFootprint_mem R s p H u hu i)]
    exact hx' i
  rw [hu] at hy
  exact hy.symm

/-- Every earlier physical prefix agrees when the full capped
histories agree. -/
theorem selectorPairedWord_congr_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (H n : ℕ) (hn : n ≤ H) (x y : SelectorPairedRoots → Fin 2)
    (h : selectorPairedWord R s p x H = selectorPairedWord R s p y H) :
    selectorPairedWord R s p x n = selectorPairedWord R s p y n := by
  have hu := causalPairWord_take (selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p)
    (fun w a => selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)) x H n hn
  have hv := causalPairWord_take (selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p)
    (fun w a => selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)) y H n hn
  change (selectorPairedWord R s p x H).take n = selectorPairedWord R s p x n at hu
  change (selectorPairedWord R s p y H).take n = selectorPairedWord R s p y n at hv
  rw [h,hv] at hu
  exact hu.symm

/-- The finite primitive footprint determines whether the
shared-rank cutoff exists and where it occurs. -/
theorem selectorClockCut_congr {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (B H : ℕ) (x y : SelectorPairedRoots → Fin 2)
    (h : ∀ i ∈ selectorClockFootprint R s p H, x i = y i) :
    selectorClockCut R s p B H x = selectorClockCut R s p B H y := by
  have hp := selectorPairedWord_congr_footprint R s p H x y h
  cases he : selectorClockCut R s p B H x with
  | none =>
      cases hy : selectorClockCut R s p B H y with
      | none => rfl
      | some n =>
          obtain ⟨hn,hb⟩ := selectorClockCut_spec R s p B H y n hy
          rw [← selectorPairedWord_congr_prefix R s p H n hn x y hp] at hb
          rw [selectorClockCut_eq_of_boundary R s p B H n x hn hb] at he
          contradiction
  | some n =>
      obtain ⟨hn,hb⟩ := selectorClockCut_spec R s p B H x n he
      rw [selectorPairedWord_congr_prefix R s p H n hn x y hp] at hb
      exact (selectorClockCut_eq_of_boundary R s p B H n y hn hb).symm

/-- The cap's marked exit and elapsed duration use only its finite footprint. -/
theorem selectorClockBlock_congr_footprint {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : Fin q × Fin 2) (p : Bool) (a : SelectorClockVertex R D p) (B H : ℕ)
    (x y : SelectorPairedRoots → Fin 2) (hs : a.val.val.1 = s)
    (h : ∀ i ∈ selectorClockFootprint R s p H, x i = y i) :
    selectorClockBlock R D hD p a B H x = selectorClockBlock R D hD p a B H y := by
  subst s
  have hcut := selectorClockCut_congr R a.val.val.1 p B H x y h
  unfold selectorClockBlock
  split
  next he =>
    split
    next => rfl
    next m hm => rw [he,hm] at hcut; contradiction
  next n he =>
    split
    next hm => rw [he,hm] at hcut; contradiction
    next m hm =>
      have heq := Option.some.inj (he.symm.trans (hcut.trans hm))
      subst m
      have hn := (selectorClockCut_spec R a.val.val.1 p B H x n he).1
      have hwords := selectorPairedWord_congr_prefix R a.val.val.1 p H n hn x y
        (selectorPairedWord_congr_footprint R a.val.val.1 p H x y h)
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change (selectorPairedWord R a.val.val.1 p x n).foldl (selectorMarkedParity (selectorFreeControl R) p).step
          (a.val.val.1,p) = (selectorPairedWord R a.val.val.1 p y n).foldl
            (selectorMarkedParity (selectorFreeControl R) p).step (a.val.val.1,p)
        rw [hwords]
      · rfl

/-- The same finite union works for the two marked sides from
any entrance in the reached paired class. -/
def selectorPairedBlockFootprint {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (H : ℕ) : Finset SelectorPairedRoots :=
  (Finset.univ : Finset (SelectorClockPair R D)).biUnion (fun s =>
    selectorClockFootprint R s.1.val.val.1 false H ∪ selectorClockFootprint R s.2.val.val.1 true H)

/-- Every capped paired transition and duration is invariant under
changes outside its common finite primitive support. -/
theorem selectorPairedBlock_congr_footprint {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H : ℕ) (x y : SelectorPairedRoots → Fin 2)
    (h : ∀ i ∈ selectorPairedBlockFootprint R D H, x i = y i) :
    selectorPairedBlock R D hD s B H x = selectorPairedBlock R D hD s B H y := by
  have h₀ := selectorClockBlock_congr_footprint R D hD s.1.val.val.1 false s.1 B H x y rfl
    (fun i hi => h i (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_left _ hi⟩))
  have h₁ := selectorClockBlock_congr_footprint R D hD s.2.val.val.1 true s.2 B H x y rfl
    (fun i hi => h i (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_union_right _ hi⟩))
  unfold selectorPairedBlock
  rw [h₀,h₁]

end
end Agafonov.Algthermo.Heads
