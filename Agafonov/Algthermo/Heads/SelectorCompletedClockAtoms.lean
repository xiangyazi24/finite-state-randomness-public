module
public import Agafonov.Algthermo.Heads.SelectorClockTraceLaw
public import Agafonov.Algthermo.Heads.SelectorPairedBlockLaw
@[expose] public section

/-!
# Atom bound for the actual shared-root physical clock

The clock estimate in *Selection-based multi-head Kamae–Weiss*
(§3.14.10) concerns the original shared-root process, when both
physical histories complete a common rank inside a finite horizon.
The independent macro array law gives the same total cylinder
mass for these completed histories.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- Project the two marked lifted states to their physical controls. -/
def selectorClockPairControls {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (s : SelectorClockPair R D) : SelectorClockControls q :=
  (s.1.val.val.1,s.2.val.val.1)

/-- A realized valid physical pair determines the next paired block
state and its exact duration difference. -/
theorem selectorPairedBlock_of_words {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H : ℕ) (w : SelectorClockWords)
    (hw : selectorClockWordsValid R (selectorClockPairControls R D s) B H w)
    (x : SelectorPairedRoots → Fin 2) (hx : x ∈ selectorClockWordEvent R (selectorClockPairControls R D s) w) :
    selectorClockPairControls R D (selectorPairedBlock R D hD s B H x).1 =
      selectorClockControlsNext R (selectorClockPairControls R D s) w ∧
      (selectorPairedBlock R D hD s B H x).2 = (w.2.length : ℤ)-w.1.length := by
  let t₀ := selectorClockWordExit R D hD false s.1 B w.1 hw.2.2.1
  let t₁ := selectorClockWordExit R D hD true s.2 B w.2 hw.2.2.2
  have h₀ := selectorClockBlock_of_word R D hD false s.1 t₀ B H x w.1 hw.1 hx.1 rfl hw.2.2.1.2
  have h₁ := selectorClockBlock_of_word R D hD true s.2 t₁ B H x w.2 hw.2.1 hx.2 rfl hw.2.2.2.2
  unfold selectorPairedBlock
  rw [h₀,h₁]
  refine ⟨?_,rfl⟩
  exact Prod.ext (selectorClockWordExit_control R D hD false s.1 B w.1 hw.2.2.1)
    (selectorClockWordExit_control R D hD true s.2 B w.2 hw.2.2.2)

/-- Every realized valid independent transcript has its concatenated
physical displacement as the value of the capped macro clock. -/
theorem selectorClockTrace_weight {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (B r H N : ℕ) (s : SelectorClockPair R D) (ws : List SelectorClockWords)
    (h : selectorClockTraceValid R B r H N (selectorClockPairControls R D s) ws)
    (x : ℕ × SelectorPairedRoots → Fin 2)
    (hx : x ∈ rootPrescription (selectorClockTracePrescription R (selectorClockPairControls R D s) ws)) :
    selectorPairedMacroWeight R D hD s B H N r x =
      ((selectorClockTraceJoin ws).2.length : ℤ)-(selectorClockTraceJoin ws).1.length := by
  induction N generalizing s ws x with
  | zero =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
          cases ws with
          | cons => contradiction
          | nil =>
              have H := selectorPairedBlock_of_words R D hD s r H w h (fun a => x (0,a))
                ((selectorClockTracePrescription_cons R _ w [] x).mp hx).1
              rw [selectorPairedMacroWeight_zero,H.2]
              simp [selectorClockTraceJoin]
  | succ n ih =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
          have ht := (selectorClockTracePrescription_cons R _ w ws x).mp hx
          have he := selectorPairedBlock_of_words R D hD s B H w h.1 (fun a => x (0,a)) ht.1
          let t := (selectorPairedBlock R D hD s B H (fun a => x (0,a))).1
          have hn : selectorClockTraceValid R B r H n (selectorClockPairControls R D t) ws := he.1.symm ▸ h.2
          have hnext : (fun a : ℕ × SelectorPairedRoots => x (a.1+1,a.2)) ∈
              rootPrescription (selectorClockTracePrescription R (selectorClockPairControls R D t) ws) := he.1.symm ▸ ht.2
          rw [selectorPairedMacroWeight_succ,he.2,ih t ws hn _ hnext]
          simp only [selectorClockTraceJoin,List.length_append,Nat.cast_add]
          omega

/-- The completed global paired clock has probability at most that
of the corresponding atom on the independent macro arrays. -/
theorem selectorCompletedClock_le_macroAtom {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H N r : ℕ) (y : ℤ) :
    fairRootLaw SelectorPairedRoots {x | ∃ w : SelectorClockWords,
      selectorClockWordsValid R (selectorClockPairControls R D s) (N*B+r) H w ∧
      (w.2.length : ℤ)-w.1.length = y ∧ x ∈ selectorClockWordEvent R (selectorClockPairControls R D s) w} ≤
    fairRootLaw (ℕ × SelectorPairedRoots) {x | selectorPairedMacroWeight R D hD s B H N r x = y} := by
  let t := selectorClockPairControls R D s
  let K := {ws : List SelectorClockWords // selectorClockTraceValid R B r H N t ws ∧
    ((selectorClockTraceJoin ws).2.length : ℤ)-(selectorClockTraceJoin ws).1.length = y}
  let physical (k : K) := selectorClockWordEvent R t (selectorClockTraceJoin k.val)
  let prescribed (k : K) := rootPrescription (selectorClockTracePrescription R t k.val)
  apply fairRoot_replay_union_le _ physical prescribed
  · intro x hx
    obtain ⟨w,hw,hy,hx⟩ := hx
    obtain ⟨ws,hws,he⟩ := selectorClockTrace_exists R B r H N t w hw
    let k : K := ⟨ws,hws,by simpa only [he] using hy⟩
    apply Set.mem_iUnion.mpr
    refine ⟨k,?_⟩
    change x ∈ selectorClockWordEvent R t (selectorClockTraceJoin ws)
    rwa [he]
  · intro k
    exact (selectorClockTrace_mass R B r H N t k.val k.property.1).le
  · intro k l hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (Subtype.ext (selectorClockTrace_unique R B r H N t k.val l.val k.property.1 l.property.1 x hx hy))
  · intro k
    exact rootPrescription_measurable _
  · intro k x hx
    exact (selectorClockTrace_weight R D hD B r H N s k.val k.property.1 x hx).trans k.property.2

/-- For a common reached closed parity class with unequal return
retention ratios, the completed physical-time difference at a
specified common rank has a square-root atom bound. The coefficient
is uniform over the two entering marked states, residual rank and
all sufficiently large finite physical horizons. -/
theorem selectorCompletedClock_atom {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B : ℕ, 0 < B ∧ ∃ H₀ : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ H ≥ H₀, ∀ N r, ∀ s : SelectorClockPair R D, ∀ y : ℤ,
        fairRootLaw SelectorPairedRoots {x | ∃ w : SelectorClockWords,
          selectorClockWordsValid R (selectorClockPairControls R D s) (N*B+r) H w ∧
          (w.2.length : ℤ)-w.1.length = y ∧ x ∈ selectorClockWordEvent R (selectorClockPairControls R D s) w} ≤
          ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) := by
  obtain ⟨B,hB,H₀,A,hA,hbound⟩ := selectorPairedMacroWeight_atom R C hC D hD hproj hret z hz hk u v hu hv hneq
  exact ⟨B,hB,H₀,A,hA,fun H hH N r s y =>
    (selectorCompletedClock_le_macroAtom R D hD s B H N r y).trans (hbound H hH N r s y)⟩

end
end Agafonov.Algthermo.Heads
