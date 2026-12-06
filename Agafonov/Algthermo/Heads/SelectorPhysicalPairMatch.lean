module
public import Agafonov.Algthermo.Heads.SelectorPhysicalRootCoupling
@[expose] public section

/-!
# Matched physical stage histories and their free root cylinders

In the active copying interval of *Selection-based multi-head
Kamae–Weiss* (§3.14.12), the source interval is raw, the corridor
is raw, and the only nonraw front letters are the designated
shared retentions. A matching physical interface therefore gives
an unconditional cylinder domination.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- The measurable test uses a fixed pair of guessed physical
histories. A match requires exactly the physical raw and copy
relations used by the free pair's prescribed representatives. -/
structure SelectorPhysicalPairMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (a b l m H : ℕ) : Prop where
  /-- The guessed source entrance control. -/
  sourceState : s = selectorFreeState R x a
  /-- The guessed front entrance control. -/
  frontState : t = selectorFreeState R x b
  /-- The guessed source entrance trailer coordinate. -/
  sourceTail : l = (R.run x a).2 0
  /-- The guessed front entrance trailer coordinate. -/
  frontTail : m = (R.run x b).2 0
  /-- The complete source history including its private dummies. -/
  sourceWord : u = selectorPhysicalHistory R x (fun j => raw (H+2*(j-a))) a u.length
  /-- The complete front history including its private dummies. -/
  frontWord : v = selectorPhysicalHistory R x (fun j => raw (H+2*(j-b)+1)) b v.length
  /-- The fresh quiet corridor ends before the source leader. -/
  quiet : (R.run x (b+v.length)).2 0 < a
  /-- The complete quiet corridor is raw. -/
  corridorRaw : ∀ n, l < n → n ≤ (R.run x (b+v.length)).2 0 → x n = raw n
  /-- The source leader interval is raw. -/
  sourceRaw : ∀ j < u.length, x (a+j) = raw (a+j)
  /-- A front designated retained letter copies the aligned source rank. -/
  frontCopy : ∀ j < v.length, ∀ k : ℕ, adaptiveFlag R x (b+j) →
    retained (adaptiveFlag R x) (b+j) = retained (adaptiveFlag R x) b+2*k →
    x (b+j) = output x (adaptiveFlag R x) (retained (adaptiveFlag R x) a+2*k)
  /-- Every other front letter is raw. -/
  frontRaw : ∀ j < v.length, (¬ ∃ k : ℕ, adaptiveFlag R x (b+j) ∧
    retained (adaptiveFlag R x) (b+j) = retained (adaptiveFlag R x) b+2*k) → x (b+j) = raw (b+j)

/-- A matched history's new trailer coordinates are ordered in the
quiet corridor; this supplies the fixed-word geometric premises. -/
theorem selectorPhysicalPairMatch_geometry {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (a b l m H : ℕ) (hab : a+u.length ≤ b)
    (hm : SelectorPhysicalPairMatch R x raw s t u v a b l m H) :
    m < a ∧
    (∀ i : Fin u.length, selectorPairedHistoryQueries R s false u (.inr i) =
      .inr (false,.inr (.inl (selectorFreeReadState R s false (u.take i.val)).moved)) →
      l+(selectorFreeReadState R s false (u.take i.val)).moved+1 ≤ m) ∧
    (∀ i : Fin v.length, selectorPairedHistoryQueries R t true v (.inr i) =
      .inr (true,.inr (.inl (selectorFreeReadState R t true (v.take i.val)).moved)) →
      m+(selectorFreeReadState R t true (v.take i.val)).moved+1 < a) := by
  have hmono := selectorPhysicalPosition_monotone R x
  refine ⟨hm.frontTail.symm ▸ (hmono (Nat.le_add_right _ _)).trans_lt hm.quiet,?_,?_⟩
  · intro i hi
    have H₀ := (selectorPhysicalTrailerAddress_actual R x raw a u.length H false s l u hm.sourceState hm.sourceTail
      (by simpa only [Bool.toNat_false,Nat.add_zero] using hm.sourceWord) i).1 hi
    have ha : selectorPhysicalTrailerAddress R s false u l H i =
        l+(selectorFreeReadState R s false (u.take i.val)).moved+1 := by
      rcases selectorPhysicalTrailerAddress_cases R s false u l H i with ⟨h,_⟩|⟨_,h⟩
      · exact h
      · rw [hi] at h
        simp at h
    rw [ha] at H₀
    rw [H₀.1,hm.frontTail]
    exact hmono (by have E := i.isLt; omega)
  · intro i hi
    have H₁ := (selectorPhysicalTrailerAddress_actual R x raw b v.length H true t m v hm.frontState hm.frontTail
      (by simpa only [Bool.toNat_true] using hm.frontWord) i).1 hi
    have ha : selectorPhysicalTrailerAddress R t true v m H i =
        m+(selectorFreeReadState R t true (v.take i.val)).moved+1 := by
      rcases selectorPhysicalTrailerAddress_cases R t true v m H i with ⟨h,_⟩|⟨_,h⟩
      · exact h
      · rw [hi] at h
        simp at h
    rw [ha] at H₁
    rw [H₁.1]
    exact (hmono (by have E := i.isLt; omega)).trans_lt hm.quiet

/-- On a matched interface every read value is the value of the raw
coordinate prescribed by the physical-to-free root map. -/
theorem selectorPhysicalPairMatch_values {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x raw : ℕ → Fin 2) (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2))
    (a b l m H k : ℕ) (hab : a+u.length ≤ b)
    (hu : selectorClockBoundary R s false k u) (hv : selectorClockBoundary R t true k v)
    (hm : SelectorPhysicalPairMatch R x raw s t u v a b l m H) :
    ∀ i, raw (selectorPhysicalPairAddress R s t u v a b l m H i) =
      Sum.elim (causalPairQueryValues u) (causalPairQueryValues v) i := by
  have hmono := selectorPhysicalPosition_monotone R x
  have hpos : l ≤ m := by rw [hm.sourceTail,hm.frontTail]; exact hmono (by omega)
  let sourceValue (i : Fin u.length) := selectorPhysicalLeader_actual R x
    (fun j => raw (H+2*(j-a))) a u.length false s u hm.sourceState hm.sourceWord i
  let frontValue (i : Fin v.length) := selectorPhysicalLeader_actual R x
    (fun j => raw (H+2*(j-b)+1)) b v.length true t v hm.frontState hm.frontWord i
  rintro ((i|i)|(i|i))
  · change raw (a+i.val) = u[i.val].1
    exact (hm.sourceRaw i.val i.isLt).symm.trans (sourceValue i).1.symm
  · change raw (selectorPhysicalTrailerAddress R s false u l H i) = u[i.val].2
    have ht := selectorPhysicalTrailerAddress_actual R x raw a u.length H false s l u hm.sourceState hm.sourceTail
      (by simpa only [Bool.toNat_false,Nat.add_zero] using hm.sourceWord) i
    rcases selectorPhysicalTrailerAddress_cases R s false u l H i with ⟨ha,hq⟩|⟨ha,hq⟩
    · obtain ⟨he,hs⟩ := ht.1 hq
      have hlt : l < (R.run x (a+i.val+1)).2 0 := by rw [← he,ha]; omega
      rw [he,← hm.corridorRaw _ hlt (hmono (by have E := i.isLt; omega))]
      exact hs.symm
    · obtain ⟨he,hs⟩ := ht.2 hq
      rw [he]
      exact hs.symm
  · change raw (selectorFrontRootAddress R s t u v a b i) = v[i.val].1
    rcases selectorFrontRootAddress_cases R s t u v a b i with ⟨j,haddr,hq⟩|⟨haddr,hno⟩
    · have hcross := (selectorPairedRoot_cross_eq
        (causalPairQueries (selectorFreeLeaderRoot R s false) (selectorFreeTrailerRoot R s false) u (.inl j))
        (causalPairQueries (selectorFreeLeaderRoot R t true) (selectorFreeTrailerRoot R t true) v (.inl i))).mp hq
      obtain ⟨r,h₀,h₁⟩ := hcross
      have hs : selectorPairedHistoryQueries R s false u (.inl j) = .inl r := by
        unfold selectorPairedHistoryQueries; rw [Function.comp_apply,h₀]; rfl
      have ht : selectorPairedHistoryQueries R t true v (.inl i) = .inl r := hq.symm.trans hs
      obtain ⟨hflag₀,hrank₀⟩ := ((sourceValue j).2 r).mp hs
      obtain ⟨hflag₁,hrank₁⟩ := ((frontValue i).2 r).mp ht
      have hcopy := hm.frontCopy i.val i.isLt r hflag₁ hrank₁
      rw [← hrank₀,output_at_selected x (adaptiveFlag R x) _ hflag₀] at hcopy
      rw [haddr,← hm.sourceRaw j.val j.isLt,← hcopy]
      exact (frontValue i).1.symm
    · have hf : ¬ ∃ r : ℕ, adaptiveFlag R x (b+i.val) ∧
          retained (adaptiveFlag R x) (b+i.val) = retained (adaptiveFlag R x) b+2*r := by
        rintro ⟨r,hr⟩
        have hq := ((frontValue i).2 r).mpr hr
        obtain ⟨j,hj⟩ := selectorFrontRootAddress_hasSource R s t u v k hu hv i r hq
        exact hno j hj
      rw [haddr,← hm.frontRaw i.val i.isLt hf]
      exact (frontValue i).1.symm
  · change raw (selectorPhysicalTrailerAddress R t true v m H i) = v[i.val].2
    have ht := selectorPhysicalTrailerAddress_actual R x raw b v.length H true t m v hm.frontState hm.frontTail
      (by simpa only [Bool.toNat_true] using hm.frontWord) i
    rcases selectorPhysicalTrailerAddress_cases R t true v m H i with ⟨ha,hq⟩|⟨ha,hq⟩
    · obtain ⟨he,hs⟩ := ht.1 hq
      have hlt : l < (R.run x (b+i.val+1)).2 0 := by rw [← he,ha]; omega
      rw [he,← hm.corridorRaw _ hlt (hmono (by have E := i.isLt; omega))]
      exact hs.symm
    · obtain ⟨he,hs⟩ := ht.2 hq
      rw [he]
      exact hs.symm

/-- Any event whose outcomes match the prescribed physical history
has at most the mass of its free prescribed history cylinder. -/
theorem selectorPhysicalPairMatch_cylinder_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (tape : (ℕ → Fin 2) → ℕ → Fin 2) (s t : Fin q × Fin 2)
    (u v : List (Fin 2 × Fin 2)) (a b l m H k : ℕ)
    (hab : a+u.length ≤ b) (hb : b+v.length ≤ H)
    (hu : selectorClockBoundary R s false k u) (hv : selectorClockBoundary R t true k v)
    (P : Set (ℕ → Fin 2)) (hP : ∀ raw ∈ P, SelectorPhysicalPairMatch R (tape raw) raw s t u v a b l m H) :
    fairRootLaw ℕ P ≤ fairRootLaw SelectorPairedRoots (selectorClockWordEvent R (s,t) (u,v)) := by
  by_cases hp : P.Nonempty
  · obtain ⟨raw,hraw⟩ := hp
    obtain ⟨hm,hs,hf⟩ := selectorPhysicalPairMatch_geometry R (tape raw) raw s t u v a b l m H hab (hP raw hraw)
    apply selectorPhysicalPair_cylinder_le R s t u v a b l m H hab hb hm hs hf P
    intro x hx
    exact selectorPhysicalPairMatch_values R (tape x) x s t u v a b l m H k hab hu hv (hP x hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp hp,measure_empty]
    exact zero_le

end Agafonov.Algthermo.Heads
