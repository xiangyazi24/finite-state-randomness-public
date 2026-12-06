module
public import Agafonov.Algthermo.Heads.SelectorPairedHistory
public import Agafonov.Algthermo.Heads.SelectorPairedMarkers
@[expose] public section

/-!
# A finite capped macro block of the paired physical selector

In *Selection-based multi-head Kamae–Weiss* (§3.14.10), a
prescribed number of common reads determines one macro block.
The local physical cap can be chosen arbitrarily above the
marker lengths. A cap failure returns an arbitrary fixed
marked state; all completed finite-horizon paths agree before it.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

noncomputable section

/-- The designated clock's marked vertices in its reached lifted class. -/
abbrev SelectorClockVertex {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (p : Bool) := SelectorMarkedVertex (selectorFreeControl R) D p

/-- A marked vertex carries the designated retained parity. -/
theorem selectorClockVertex_parity {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (p : Bool) (s : SelectorClockVertex R D p) :
    s.val.val.2 = p := by
  have h := s.property
  change (R.accepts s.val.val.1.1 && (s.val.val.2 == p)) = true at h
  cases hs : s.val.val.2 <;> cases p <;> simp_all

/-- The pre-read entrance at the specified common rank in a
prescribed physical history. -/
def selectorClockBoundary {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (B : ℕ) (w : List (Fin 2 × Fin 2)) : Prop :=
  markedClockStop (selectorMarkedParity (selectorFreeControl R) p).step
    (selectorMarkedParity (selectorFreeControl R) p).keep Prod.fst (s,p) B w

/-- A completed physical history splits at any intermediate common
rank, including its final rank. The suffix starts at the reached
control with the same designated parity. -/
theorem selectorClockBoundary_split {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (B r : ℕ) (w : List (Fin 2 × Fin 2))
    (hw : selectorClockBoundary R s p (B+r) w) :
    ∃ u v, w = u++v ∧ selectorClockBoundary R s p B u ∧
      selectorClockBoundary R (selectorFreeReadState R s p u).vertex p r v := by
  let M := selectorMarkedParity (selectorFreeControl R) p
  have hex : ∃ k ≤ w.length, selectorClockBoundary R s p B (w.take k) := by
    by_cases h : r = 0
    · refine ⟨w.length,le_rfl,?_⟩
      simpa only [h,Nat.add_zero,List.take_length] using hw
    · have hn : B < (markedTagWord M.step M.keep Prod.fst (s,p) w).length := by
        have H := hw.2
        change (markedTagWord M.step M.keep Prod.fst (s,p) w).length = B+r at H
        omega
      obtain ⟨k,hk,hstop⟩ := markedClockStop_take_exists M.step M.keep Prod.fst (s,p) w B hn
      exact ⟨k,hk.le,hstop⟩
  obtain ⟨k,_,hk⟩ := hex
  let u := w.take k
  let v := w.drop k
  have he : u++v = w := List.take_append_drop k w
  have hsuffix := markedClockStop_suffix M.step M.keep Prod.fst (s,p) B r u v hk (he.symm ▸ hw)
  rw [selectorSharedStop_exit R s p B u hk] at hsuffix
  exact ⟨u,v,he.symm,hk,hsuffix⟩

/-- Every earlier common root is queried by exactly the marked
leader read of a completed physical history. -/
theorem selectorClockBoundary_shared_exists {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (B : ℕ) (w : List (Fin 2 × Fin 2))
    (hw : selectorClockBoundary R s p B w) (j : ℕ) (hj : j < B) :
    ∃ i : Fin w.length, selectorPairedHistoryQueries R s p w (.inl i) = .inl j := by
  let M := selectorMarkedParity (selectorFreeControl R) p
  have hlen := hw.2
  change (markedTagWord M.step M.keep Prod.fst (s,p) w).length = B at hlen
  obtain ⟨k,hk,hstop⟩ := markedClockStop_take_exists M.step M.keep Prod.fst (s,p) w j (hlen.symm ▸ hj)
  have hkept := (selectorSharedStop_iff R s p j (w.take k)).mp hstop
  refine ⟨⟨k,hk⟩,?_⟩
  change selectorPairedRoot p (selectorFreeLeaderRoot R s p (w.take k)) = .inl j
  apply (selectorPairedLeader_shared_iff R s p (w.take k) j).mpr
  refine ⟨hkept.1,?_,hstop.2⟩
  rw [hkept.2]
  cases p <;> simp

/-- A completed capped physical clock has a pre-read endpoint
inside the horizon and at exactly the designated common rank. -/
def selectorClockCut {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (B H : ℕ) (x : SelectorPairedRoots → Fin 2) : Option ℕ :=
  if h : ∃ n ≤ H, selectorClockBoundary R s p B (selectorPairedWord R s p x n) then
    some (Classical.choose h) else none

/-- Every returned cut satisfies the physical horizon and the
pre-read designated boundary. -/
theorem selectorClockCut_spec {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (B H : ℕ) (x : SelectorPairedRoots → Fin 2) (n : ℕ)
    (h : selectorClockCut R s p B H x = some n) :
    n ≤ H ∧ selectorClockBoundary R s p B (selectorPairedWord R s p x n) := by
  unfold selectorClockCut at h
  split at h
  next hcut =>
    have he := Option.some.inj h
    exact he ▸ Classical.choose_spec hcut
  next => contradiction

/-- On a realized marked history inside the local cap, its
physical duration is the unique returned common-rank cut. -/
theorem selectorClockCut_eq_of_boundary {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (B H n : ℕ) (x : SelectorPairedRoots → Fin 2)
    (hn : n ≤ H) (hbound : selectorClockBoundary R s p B (selectorPairedWord R s p x n)) :
    selectorClockCut R s p B H x = some n := by
  let L := selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p
  let T (w : List (Fin 2 × Fin 2)) (a : Fin 2) := selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)
  have h : ∃ m ≤ H, selectorClockBoundary R s p B (selectorPairedWord R s p x m) := ⟨n,hn,hbound⟩
  unfold selectorClockCut
  rw [dite_eq_left h]
  let m := Classical.choose h
  have hm := Classical.choose_spec h
  have H (a b : ℕ) (hab : a ≤ b)
      (ha : selectorClockBoundary R s p B (selectorPairedWord R s p x a))
      (hb : selectorClockBoundary R s p B (selectorPairedWord R s p x b)) : a = b := by
    have ht := causalPairWord_take L T x b a hab
    change (selectorPairedWord R s p x b).take a = selectorPairedWord R s p x a at ht
    have he := markedClockStop_prefix_free _ _ Prod.fst (s,p) B
      (selectorPairedWord R s p x a) (selectorPairedWord R s p x b)
      ((selectorPairedWord R s p x b).drop a) ha hb (by rw [← ht,List.take_append_drop])
    have hlen := congrArg List.length he
    change (causalPairWord L T x a).length = (causalPairWord L T x b).length at hlen
    rwa [causalPairWord_length,causalPairWord_length] at hlen
  congr 1
  by_cases hmn : m ≤ n
  · exact H m n hmn hm.2 hbound
  · exact (H n m (le_of_not_ge hmn) hbound hm.2).symm

theorem clockFold_closed {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (p : Bool) (s : (Fin q × Fin 2) × Bool) (hs : s ∈ D) (w : List (Fin 2 × Fin 2)) :
    w.foldl (selectorMarkedParity (selectorFreeControl R) p).step s ∈ D := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (hD.2.1 s hs a)

/-- The prescribed boundary reaches a marked vertex in the same closed class. -/
def selectorClockWordExit {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (p : Bool) (s : SelectorClockVertex R D p) (B : ℕ) (w : List (Fin 2 × Fin 2))
    (hw : selectorClockBoundary R s.val.val.1 p B w) : SelectorClockVertex R D p :=
  ⟨⟨w.foldl (selectorMarkedParity (selectorFreeControl R) p).step (s.val.val.1,p),
    clockFold_closed R D hD p _ (by
      have he : (s.val.val.1,p) = s.val.val := Prod.ext rfl (selectorClockVertex_parity R D p s).symm
      rw [he]
      exact s.val.property) w⟩,hw.1⟩

/-- At each restarted boundary the unlifted control of the exit
is exactly the free read state after the prescribed word. -/
theorem selectorClockWordExit_control {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (p : Bool) (s : SelectorClockVertex R D p) (B : ℕ) (w : List (Fin 2 × Fin 2))
    (hw : selectorClockBoundary R s.val.val.1 p B w) :
    (selectorClockWordExit R D hD p s B w hw).val.val.1 = (selectorFreeReadState R s.val.val.1 p w).vertex :=
  congrArg Prod.fst (selectorSharedStop_exit R s.val.val.1 p B w hw)

/-- The capped designated clock returns a marked exit and its
physical duration. On overflow it returns its entrance and zero;
markers and all completed physical tests use the successful branch. -/
def selectorClockBlock {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (p : Bool) (s : SelectorClockVertex R D p) (B H : ℕ) (x : SelectorPairedRoots → Fin 2) :
    SelectorClockVertex R D p × ℕ :=
  match h : selectorClockCut R s.val.val.1 p B H x with
  | none => (s,0)
  | some n =>
    let w := selectorPairedWord R s.val.val.1 p x n
    let t := w.foldl (selectorMarkedParity (selectorFreeControl R) p).step (s.val.val.1,p)
    have hs : (s.val.val.1,p) ∈ D := by
      have he : (s.val.val.1,p) = s.val.val := Prod.ext rfl (selectorClockVertex_parity R D p s).symm
      exact he.symm ▸ s.val.property
    let hstop := (selectorClockCut_spec R s.val.val.1 p B H x n h).2
    (⟨⟨t,clockFold_closed R D hD p _ hs w⟩,hstop.1⟩,n)

/-- A marker word realized by the local roots determines both the
capped clock's exit vertex and its exact physical duration. -/
theorem selectorClockBlock_of_word {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (p : Bool) (s t : SelectorClockVertex R D p) (B H : ℕ) (x : SelectorPairedRoots → Fin 2)
    (w : List (Fin 2 × Fin 2)) (hlen : w.length ≤ H)
    (hw : selectorPairedWord R s.val.val.1 p x w.length = w)
    (hend : w.foldl (selectorMarkedParity (selectorFreeControl R) p).step (s.val.val.1,p) = t.val.val)
    (htags : (selectorSharedWord R s.val.val.1 p w).length = B) :
    selectorClockBlock R D hD p s B H x = (t,w.length) := by
  have hstop : selectorClockBoundary R s.val.val.1 p B w := ⟨by rw [hend]; exact t.property,htags⟩
  have hcut := selectorClockCut_eq_of_boundary R s.val.val.1 p B H w.length x hlen (by rwa [hw])
  unfold selectorClockBlock
  split
  next h => rw [hcut] at h; contradiction
  next n hn =>
    have he := Option.some.inj (hn.symm.trans hcut)
    subst n
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change (selectorPairedWord R s.val.val.1 p x w.length).foldl
        (selectorMarkedParity (selectorFreeControl R) p).step (s.val.val.1,p) = t.val.val
      rwa [hw]
    · rfl

end
end Agafonov.Algthermo.Heads
