module
public import Agafonov.Algthermo.Heads.SelectorPhysicalTrailerRoots
public import Agafonov.Algthermo.Heads.SelectorPairedClockRange
public import Agafonov.Algthermo.Heads.CausalPairCylinderTransfer
@[expose] public section

/-!
# Complete free-label law of a matched fresh physical window

The first-half retention supply in *Selection-based multi-head
Kamae–Weiss* (§3.14.9) uses a single raw leader stream and the raw
quiet corridor. Fixing its entrance, the full labeled physical
history has at most the corresponding independent free-word mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

/-- Matching data of a raw physical window with a fresh corridor. -/
structure SelectorFreshWindowMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (s : Fin q × Fin 2) (w : List (Fin 2 × Fin 2)) (a l H : ℕ) : Prop where
  /-- The prescribed entering control and trailer symbol. -/
  state : s = selectorFreeState R x a
  /-- The entering trailer coordinate. -/
  tail : l = (R.run x a).2 0
  /-- The full physical history, with independent hold dummies. -/
  word : w = selectorPhysicalHistory R x (fun j => raw (H+2*(j-a))) a w.length
  /-- Every physical trailer coordinate lies before the leader interval. -/
  quiet : (R.run x (a+w.length)).2 0 < a
  /-- The corridor cells newly scanned by the trailer are raw. -/
  corridorRaw : ∀ n, l < n → n ≤ (R.run x (a+w.length)).2 0 → x n = raw n
  /-- The whole leader window is raw. -/
  leaderRaw : ∀ i < w.length, x (a+i) = raw (a+i)

/-- The matched fresh physical word has distinct raw addresses
and fixes the required values on those coordinates. -/
theorem selectorFreshWindowMatch_cylinder {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s : Fin q × Fin 2) (w : List (Fin 2 × Fin 2))
    (a l H : ℕ) (hH : a+w.length ≤ H) (P : Set (ℕ → Fin 2))
    (hP : ∀ raw ∈ P, SelectorFreshWindowMatch R (tape raw) raw s w a l H) :
    fairRootLaw ℕ P ≤ fairRootLaw SelectorPairedRoots {y | selectorPairedWord R s false y w.length = w} := by
  let A := Fin w.length ⊕ Fin w.length
  let addr : A → ℕ := Sum.elim (fun i => a+i.val) (selectorPhysicalTrailerAddress R s false w l H)
  let value := causalPairQueryValues w
  by_cases hp : P.Nonempty
  · obtain ⟨raw,hraw⟩ := hp
    let x := tape raw
    let hm := hP raw hraw
    have hgeometry (i : Fin w.length) (hi : selectorPairedHistoryQueries R s false w (.inr i) =
        .inr (false,.inr (.inl (selectorFreeReadState R s false (w.take i.val)).moved))) :
        l+(selectorFreeReadState R s false (w.take i.val)).moved+1 < a := by
      have H' := (selectorPhysicalTrailerAddress_actual R x raw a w.length H false s l w hm.state hm.tail
        (by simpa only [Bool.toNat_false,Nat.add_zero] using hm.word) i).1 hi
      have ha : selectorPhysicalTrailerAddress R s false w l H i =
          l+(selectorFreeReadState R s false (w.take i.val)).moved+1 := by
        rcases selectorPhysicalTrailerAddress_cases R s false w l H i with ⟨h,_⟩|⟨_,h⟩
        · exact h
        · rw [hi] at h
          simp at h
      rw [ha] at H'
      rw [H'.1]
      exact ((selectorPhysicalPosition_monotone R x) (by have E := i.isLt; omega)).trans_lt hm.quiet
    have hsep : Function.Injective addr := by
      have hmix (i j : Fin w.length) : a+i.val ≠ selectorPhysicalTrailerAddress R s false w l H j := by
        have h := selectorPhysicalTrailerAddress_region R s false w l a H hgeometry j
        have hi := i.isLt
        omega
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (Fin.ext (by change a+i.val = a+j.val at h; omega))
      · exact (hmix i j h).elim
      · exact (hmix j i h.symm).elim
      · apply selectorPairedHistory_injective R s false w
        exact selectorPhysicalTrailerAddress_sep R s false w l H (fun i hi => (hgeometry i hi).trans_le (by omega)) i j h
    have hsub : P ⊆ {raw | ∀ i, raw (addr i) = value i} := by
      intro raw hraw
      let x := tape raw
      let hm := hP raw hraw
      rintro (i|i)
      · change raw (a+i.val) = w[i.val].1
        have he := selectorPhysicalLeader_actual R x (fun j => raw (H+2*(j-a))) a w.length false s w hm.state hm.word i
        exact (hm.leaderRaw i.val i.isLt).symm.trans he.1.symm
      · change raw (selectorPhysicalTrailerAddress R s false w l H i) = w[i.val].2
        have H' := selectorPhysicalTrailerAddress_actual R x raw a w.length H false s l w hm.state hm.tail
          (by simpa only [Bool.toNat_false,Nat.add_zero] using hm.word) i
        rcases selectorPhysicalTrailerAddress_cases R s false w l H i with ⟨ha,hq⟩|⟨ha,hq⟩
        · obtain ⟨haddr,hbit⟩ := H'.1 hq
          have hlt : l < (R.run x (a+i.val+1)).2 0 := by rw [← haddr,ha]; omega
          rw [haddr,← hm.corridorRaw _ hlt ((selectorPhysicalPosition_monotone R x) (by have E := i.isLt; omega))]
          exact hbit.symm
        · obtain ⟨haddr,hbit⟩ := H'.2 hq
          rw [haddr]
          exact hbit.symm
    apply (measure_mono hsub).trans
    rw [fairRoot_injective_mass addr value hsep]
    have he : {y : SelectorPairedRoots → Fin 2 | selectorPairedWord R s false y w.length = w} =
        {y | ∀ i, y (selectorPairedHistoryQueries R s false w i) = value i} := by
      ext y
      exact selectorPairedHistory_iff R s false w y
    rw [he,fairRoot_injective_mass _ value (selectorPairedHistory_injective R s false w)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hp,measure_empty]
    exact zero_le

/-- Any fixed matched raw physical window test is dominated by
its ordinary complete free-history test. -/
theorem selectorFreshWindow_test_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s : Fin q × Fin 2) (a l H n : ℕ) (hH : a+n ≤ H)
    (test : List (Fin 2 × Fin 2) → Prop) (P : Set (ℕ → Fin 2))
    (hcover : ∀ raw ∈ P, ∃ w : List (Fin 2 × Fin 2), w.length = n ∧ test w ∧
      SelectorFreshWindowMatch R (tape raw) raw s w a l H) :
    fairRootLaw ℕ P ≤ fairRootLaw SelectorPairedRoots {y | test (selectorPairedWord R s false y n)} := by
  let K := {w : List (Fin 2 × Fin 2) // w.length = n ∧ test w}
  let E (w : K) : Set (ℕ → Fin 2) := {raw | raw ∈ P ∧ SelectorFreshWindowMatch R (tape raw) raw s w.val a l H}
  let F (w : K) : Set (SelectorPairedRoots → Fin 2) := {y | selectorPairedWord R s false y w.val.length = w.val}
  apply fairRoot_replay_union_le P E F
  · intro raw hraw
    obtain ⟨w,hn,ht,hm⟩ := hcover raw hraw
    exact Set.mem_iUnion.mpr ⟨⟨w,hn,ht⟩,hraw,hm⟩
  · intro w
    exact selectorFreshWindowMatch_cylinder R tape s w.val a l H (w.property.1.symm ▸ hH) (E w) (fun raw h => h.2)
  · intro u v hne
    apply Set.disjoint_left.mpr
    intro y hu hv
    apply hne
    apply Subtype.ext
    change selectorPairedWord R s false y u.val.length = u.val at hu
    change selectorPairedWord R s false y v.val.length = v.val at hv
    rw [u.property.1] at hu
    rw [v.property.1] at hv
    exact hu.symm.trans hv
  · intro w
    exact causalPairWord_measurable _ _ w.val
  · intro w y hy
    change selectorPairedWord R s false y w.val.length = w.val at hy
    rw [w.property.1] at hy
    change test (selectorPairedWord R s false y n)
    rw [hy]
    exact w.property.2

end Agafonov.Algthermo.Heads
