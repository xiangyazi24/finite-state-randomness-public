module
public import Agafonov.Algthermo.Heads.SelectorPhysicalTrailerRoots
@[expose] public section

/-!
# Physical-to-free root-cylinder coupling in the adaptive corridor

In *Selection-based multi-head Kamae–Weiss* (§3.14.12) the
actual interface is fixed before performing the probability test.
The two physical leader intervals, fresh quiet corridor and
private dummy addresses provide the free history's representatives.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- The physical representative of each prescribed paired query. -/
def selectorPhysicalPairAddress {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b l m H : ℕ) :
    (Fin u.length ⊕ Fin u.length) ⊕ (Fin v.length ⊕ Fin v.length) → ℕ
  | .inl (.inl i) => selectorPhysicalLeaderAddress R s t u v a b (.inl i)
  | .inl (.inr i) => selectorPhysicalTrailerAddress R s false u l H i
  | .inr (.inl i) => selectorPhysicalLeaderAddress R s t u v a b (.inr i)
  | .inr (.inr i) => selectorPhysicalTrailerAddress R t true v m H i

/-- Distinct free roots have distinct physical representatives when
all new source corridor coordinates precede the front boundary and
all new front corridor coordinates precede the source leader. -/
theorem selectorPhysicalPairAddress_sep {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b l m H : ℕ)
    (hab : a+u.length ≤ b) (hb : b+v.length ≤ H) (hm : m < a)
    (hsource : ∀ i : Fin u.length, selectorPairedHistoryQueries R s false u (.inr i) =
      .inr (false,.inr (.inl (selectorFreeReadState R s false (u.take i.val)).moved)) →
      l+(selectorFreeReadState R s false (u.take i.val)).moved+1 ≤ m)
    (hfront : ∀ i : Fin v.length, selectorPairedHistoryQueries R t true v (.inr i) =
      .inr (true,.inr (.inl (selectorFreeReadState R t true (v.take i.val)).moved)) →
      m+(selectorFreeReadState R t true (v.take i.val)).moved+1 < a) :
    let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
    ∀ i j, selectorPhysicalPairAddress R s t u v a b l m H i = selectorPhysicalPairAddress R s t u v a b l m H j →
      Q i = Q j := by
  intro Q
  have haH : a ≤ H := by omega
  have hsrc (i : Fin u.length) (h : selectorPairedHistoryQueries R s false u (.inr i) =
      .inr (false,.inr (.inl (selectorFreeReadState R s false (u.take i.val)).moved))) :
      l+(selectorFreeReadState R s false (u.take i.val)).moved+1 < a := (hsource i h).trans_lt hm
  have noSource (i : Fin u.length ⊕ Fin v.length) (j : Fin u.length) :
      selectorPhysicalLeaderAddress R s t u v a b i ≠ selectorPhysicalTrailerAddress R s false u l H j := by
    have h₀ := selectorPhysicalLeaderAddress_range R s t u v a b H hab hb i
    have h₁ := selectorPhysicalTrailerAddress_region R s false u l a H hsrc j
    omega
  have noFront (i : Fin u.length ⊕ Fin v.length) (j : Fin v.length) :
      selectorPhysicalLeaderAddress R s t u v a b i ≠ selectorPhysicalTrailerAddress R t true v m H j := by
    have h₀ := selectorPhysicalLeaderAddress_range R s t u v a b H hab hb i
    have h₁ := selectorPhysicalTrailerAddress_region R t true v m a H hfront j
    omega
  have hcross (i : Fin u.length) (j : Fin v.length) := selectorPhysicalTrailerAddress_cross_ne R s t u v l m H
    hsource (fun i hi => (hfront i hi).trans_le haH) (hm.trans_le haH) i j
  have hlead := selectorPhysicalLeaderAddress_sep R s t u v a b hab
  have hsrcSep := selectorPhysicalTrailerAddress_sep R s false u l H
    (fun i hi => (hsrc i hi).trans_le haH)
  have hfrontSep := selectorPhysicalTrailerAddress_sep R t true v m H
    (fun i hi => (hfront i hi).trans_le haH)
  rintro ((i|i)|(i|i)) ((j|j)|(j|j)) h
  · exact hlead (.inl i) (.inl j) h
  · exact (noSource (.inl i) j h).elim
  · exact hlead (.inl i) (.inr j) h
  · exact (noFront (.inl i) j h).elim
  · exact (noSource (.inl j) i h.symm).elim
  · exact hsrcSep i j h
  · exact (noSource (.inr j) i h.symm).elim
  · exact (hcross i j h).elim
  · exact hlead (.inr i) (.inl j) h
  · exact (noSource (.inr i) j h).elim
  · exact hlead (.inr i) (.inr j) h
  · exact (noFront (.inr i) j h).elim
  · exact (noFront (.inl j) i h.symm).elim
  · exact (hcross j i h.symm).elim
  · exact (noFront (.inr j) i h.symm).elim
  · exact hfrontSep i j h

/-- A common free coordinate has one raw representative. All
cross-side identifications are the copied leader pairs. -/
theorem selectorPhysicalPairAddress_of_eq {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b l m H : ℕ) :
    let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
    ∀ i j, Q i = Q j → selectorPhysicalPairAddress R s t u v a b l m H i =
      selectorPhysicalPairAddress R s t u v a b l m H j := by
  intro Q
  have cross (i : Fin u.length ⊕ Fin u.length) (j : Fin v.length ⊕ Fin v.length)
      (h : selectorPairedHistoryQueries R s false u i = selectorPairedHistoryQueries R t true v j) :
      selectorPhysicalPairAddress R s t u v a b l m H (.inl i) =
        selectorPhysicalPairAddress R s t u v a b l m H (.inr j) := by
    let i₀ := causalPairQueries (selectorFreeLeaderRoot R s false) (selectorFreeTrailerRoot R s false) u i
    let j₀ := causalPairQueries (selectorFreeLeaderRoot R t true) (selectorFreeTrailerRoot R t true) v j
    obtain ⟨k,hi,hj⟩ := (selectorPairedRoot_cross_eq i₀ j₀).mp h
    cases i with
    | inr i =>
        change selectorFreeTrailerRoot R s false (u.take i.val) u[i.val].1 = .inl (.inl (0,k)) at hi
        unfold selectorFreeTrailerRoot at hi
        contradiction
    | inl i =>
        cases j with
        | inr j =>
            change selectorFreeTrailerRoot R t true (v.take j.val) v[j.val].1 = .inl (.inl (1,k)) at hj
            unfold selectorFreeTrailerRoot at hj
            contradiction
        | inl j =>
            change a+i.val = selectorFrontRootAddress R s t u v a b j
            rcases selectorFrontRootAddress_cases R s t u v a b j with ⟨r,hr,hq⟩|⟨_,hn⟩
            · have he : i = r := Sum.inl.inj (selectorPairedHistory_injective R s false u (h.trans hq.symm))
              rw [hr,he]
            · exact (hn i h).elim
  rintro (i|i) (j|j) h
  · have he := selectorPairedHistory_injective R s false u h
    rw [he]
  · exact cross i j h
  · exact (cross j i h.symm).symm
  · have he := selectorPairedHistory_injective R t true v h
    rw [he]

/-- A prescribed matched physical event is dominated by its free
joint cylinder, without conditioning on entrance matches. -/
theorem selectorPhysicalPair_cylinder_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (a b l m H : ℕ)
    (hab : a+u.length ≤ b) (hb : b+v.length ≤ H) (hm : m < a)
    (hsource : ∀ i : Fin u.length, selectorPairedHistoryQueries R s false u (.inr i) =
      .inr (false,.inr (.inl (selectorFreeReadState R s false (u.take i.val)).moved)) →
      l+(selectorFreeReadState R s false (u.take i.val)).moved+1 ≤ m)
    (hfront : ∀ i : Fin v.length, selectorPairedHistoryQueries R t true v (.inr i) =
      .inr (true,.inr (.inl (selectorFreeReadState R t true (v.take i.val)).moved)) →
      m+(selectorFreeReadState R t true (v.take i.val)).moved+1 < a)
    (P : Set (ℕ → Fin 2))
    (hP : P ⊆ {x | ∀ i, x (selectorPhysicalPairAddress R s t u v a b l m H i) =
      Sum.elim (causalPairQueryValues u) (causalPairQueryValues v) i}) :
    fairRootLaw ℕ P ≤ fairRootLaw SelectorPairedRoots (selectorClockWordEvent R (s,t) (u,v)) := by
  let physical := selectorPhysicalPairAddress R s t u v a b l m H
  let Q := Sum.elim (selectorPairedHistoryQueries R s false u) (selectorPairedHistoryQueries R t true v)
  let W := Sum.elim (causalPairQueryValues u) (causalPairQueryValues v)
  by_cases hp : P.Nonempty
  · obtain ⟨x,hx⟩ := hp
    have hvalue (i j : (Fin u.length ⊕ Fin u.length) ⊕ (Fin v.length ⊕ Fin v.length)) (h : Q i = Q j) : W i = W j := by
      have hi := hP hx i
      have hj := hP hx j
      have he := selectorPhysicalPairAddress_of_eq R s t u v a b l m H i j h
      exact hi.symm.trans ((congrArg x he).trans hj)
    have H := fairRoot_query_compare physical Q W
      (selectorPhysicalPairAddress_sep R s t u v a b l m H hab hb hm hsource hfront) hvalue
    apply (measure_mono hP).trans
    apply H.trans_eq
    congr 1
    ext y
    change (∀ i, y (Q i) = W i) ↔ (selectorPairedWord R s false y u.length = u ∧ selectorPairedWord R t true y v.length = v)
    rw [selectorPairedHistory_iff,selectorPairedHistory_iff]
    constructor
    · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
    · rintro ⟨h₀,h₁⟩ (i|i)
      · exact h₀ i
      · exact h₁ i
  · rw [Set.not_nonempty_iff_eq_empty.mp hp,measure_empty]
    exact zero_le

end
end Agafonov.Algthermo.Heads
