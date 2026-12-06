module
public import Agafonov.Algthermo.Heads.SelectorClockTrace
public import Agafonov.Algthermo.Heads.FairRootBlockPrescriptions
public import Agafonov.Algthermo.Heads.FairRootQueryComparison
@[expose] public section

/-!
# The common-root law and independently restarted clock transcripts

The stopped paired clock in *Selection-based multi-head Kamae–Weiss*
(§3.14.10) has the same cylinder mass as its finite transcript on
independent block arrays. The histories may consume unequal physical
durations on each side; the common rank boundaries synchronize the
shared addresses.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- A prescription of both complete physical read words on one array. -/
def selectorClockWordEvent {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (w : SelectorClockWords) : Set (SelectorPairedRoots → Fin 2) :=
  {x | selectorPairedWord R s.1 false x w.1.length = w.1 ∧
    selectorPairedWord R s.2 true x w.2.length = w.2}

/-- An observed pair of physical words also determines their prefixes. -/
theorem selectorClockWordEvent_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (u v : SelectorClockWords) (x : SelectorPairedRoots → Fin 2)
    (h : x ∈ selectorClockWordEvent R s (u.1++v.1,u.2++v.2)) : x ∈ selectorClockWordEvent R s u := by
  have H (s : Fin q × Fin 2) (p : Bool) (a b : List (Fin 2 × Fin 2))
      (h : selectorPairedWord R s p x (a++b).length = a++b) : selectorPairedWord R s p x a.length = a := by
    have ht := causalPairWord_take (selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p)
      (fun w a => selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)) x (a++b).length a.length
      (by simp only [List.length_append]; omega)
    change (selectorPairedWord R s p x (a++b).length).take a.length = selectorPairedWord R s p x a.length at ht
    rw [h,List.take_append_of_le_length le_rfl,List.take_length] at ht
    exact ht.symm
  exact ⟨H s.1 false u.1 v.1 h.1,H s.2 true u.2 v.2 h.2⟩

/-- The finite primitive root prescriptions of a pair of physical words. -/
def selectorClockWordPrescription {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (w : SelectorClockWords) : List (SelectorPairedRoots × Fin 2) :=
  let I := (Fin w.1.length ⊕ Fin w.1.length) ⊕ (Fin w.2.length ⊕ Fin w.2.length)
  let e := Fintype.equivFin I
  let addr := Sum.elim (selectorPairedHistoryQueries R s.1 false w.1) (selectorPairedHistoryQueries R s.2 true w.2)
  let bit := Sum.elim (causalPairQueryValues w.1) (causalPairQueryValues w.2)
  List.ofFn (fun i => (addr (e.symm i),bit (e.symm i)))

/-- The finite primitive prescription realizes exactly the two physical words. -/
theorem selectorClockWordPrescription_eq {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (w : SelectorClockWords) :
    rootPrescription (selectorClockWordPrescription R s w) = selectorClockWordEvent R s w := by
  let I := (Fin w.1.length ⊕ Fin w.1.length) ⊕ (Fin w.2.length ⊕ Fin w.2.length)
  let e := Fintype.equivFin I
  let addr := Sum.elim (selectorPairedHistoryQueries R s.1 false w.1) (selectorPairedHistoryQueries R s.2 true w.2)
  let bit := Sum.elim (causalPairQueryValues w.1) (causalPairQueryValues w.2)
  ext x
  change (∀ a ∈ List.ofFn (fun i => (addr (e.symm i),bit (e.symm i))), x a.1 = a.2) ↔ _
  rw [List.forall_mem_ofFn_iff]
  change (∀ i, x (addr (e.symm i)) = bit (e.symm i)) ↔
    (selectorPairedWord R s.1 false x w.1.length = w.1 ∧ selectorPairedWord R s.2 true x w.2.length = w.2)
  rw [selectorPairedHistory_iff,selectorPairedHistory_iff]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [e.symm_apply_apply,addr,bit,Sum.elim_inl] using h (e (.inl i)),
      fun j => by simpa only [e.symm_apply_apply,addr,bit,Sum.elim_inr] using h (e (.inr j))⟩
  · rintro ⟨h₀,h₁⟩ i
    cases hi : e.symm i with
    | inl i => exact h₀ i
    | inr j => exact h₁ j

/-- The independent prescription uses a separate root array for each rank block. -/
def selectorClockTracePrescription {q : ℕ} (R : SelectionRule 2 1 (Fin q)) :
    SelectorClockControls q → List SelectorClockWords → List ((ℕ × SelectorPairedRoots) × Fin 2)
  | _,[] => []
  | s,w::ws => (selectorClockWordPrescription R s w).map (fun a => ((0,a.1),a.2)) ++
      (selectorClockTracePrescription R (selectorClockControlsNext R s w) ws).map
        (fun a => ((a.1.1+1,a.1.2),a.2))

/-- The independent transcript event splits into its first word and its shifted tail. -/
theorem selectorClockTracePrescription_cons {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (w : SelectorClockWords) (ws : List SelectorClockWords)
    (x : ℕ × SelectorPairedRoots → Fin 2) :
    x ∈ rootPrescription (selectorClockTracePrescription R s (w::ws)) ↔
      (fun r => x (0,r)) ∈ selectorClockWordEvent R s w ∧
      (fun r => x (r.1+1,r.2)) ∈ rootPrescription
        (selectorClockTracePrescription R (selectorClockControlsNext R s w) ws) := by
  rw [← selectorClockWordPrescription_eq]
  change (∀ a : (ℕ × SelectorPairedRoots) × Fin 2, a ∈ selectorClockTracePrescription R s (w::ws) → x a.1 = a.2) ↔ _
  simp only [selectorClockTracePrescription,List.mem_append,List.mem_map]
  constructor
  · intro h
    exact ⟨fun a ha => h _ (Or.inl ⟨a,ha,rfl⟩),fun a ha => h _ (Or.inr ⟨a,ha,rfl⟩)⟩
  · rintro ⟨h₀,h₁⟩ a (ha|ha)
    · obtain ⟨b,hb,rfl⟩ := ha
      exact h₀ b hb
    · obtain ⟨b,hb,rfl⟩ := ha
      exact h₁ b hb

/-- Each valid finite independent transcript has exactly the joint
cylinder mass of its concatenated physical histories. -/
theorem selectorClockTrace_mass {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (B r H N : ℕ) (s : SelectorClockControls q) (ws : List SelectorClockWords)
    (h : selectorClockTraceValid R B r H N s ws) :
    fairRootLaw SelectorPairedRoots (selectorClockWordEvent R s (selectorClockTraceJoin ws)) =
      fairRootLaw (ℕ × SelectorPairedRoots) (rootPrescription (selectorClockTracePrescription R s ws)) := by
  induction N generalizing s ws with
  | zero =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
          cases ws with
          | nil =>
              have he : selectorClockTraceJoin [w] = w := by cases w; simp [selectorClockTraceJoin]
              rw [he]
              change _ = fairRootLaw _ (rootPrescription ((selectorClockWordPrescription R s w).map
                (fun a => ((0,a.1),a.2)) ++ []))
              rw [List.append_nil,rootPrescription_map_mass
                (fun a : SelectorPairedRoots => ((0 : ℕ),a))
                (fun _ _ h => congrArg Prod.snd h) (selectorClockWordPrescription R s w),
                selectorClockWordPrescription_eq]
          | cons v vs => contradiction
  | succ n ih =>
      cases ws with
      | nil => contradiction
      | cons w ws =>
          have h₀ : selectorClockWordsValid R s B H w := h.1
          have ht : selectorClockTraceValid R B r H n (selectorClockControlsNext R s w) ws := h.2
          let a := selectorClockTraceJoin ws
          have hm := selectorPairedHistory_append_mass R s.1 s.2 w.1 w.2 a.1 a.2 B h₀.2.2.1 h₀.2.2.2
          change fairRootLaw _ (selectorClockWordEvent R s (w.1++a.1,w.2++a.2)) = _
          change fairRootLaw _ (selectorClockWordEvent R s (w.1++a.1,w.2++a.2)) =
            fairRootLaw _ (selectorClockWordEvent R s w) * fairRootLaw _ (selectorClockWordEvent R (selectorClockControlsNext R s w) a) at hm
          rw [hm,ih _ _ ht,← selectorClockWordPrescription_eq]
          exact (rootPrescription_block_mass (selectorClockWordPrescription R s w)
            (selectorClockTracePrescription R (selectorClockControlsNext R s w) ws)).symm

/-- A fixed-rank paired event cannot realize two different valid physical words. -/
theorem selectorClockWord_unique {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (B H : ℕ) (u v : SelectorClockWords)
    (hu : selectorClockWordsValid R s B H u) (hv : selectorClockWordsValid R s B H v)
    (x : SelectorPairedRoots → Fin 2) (hx : x ∈ selectorClockWordEvent R s u)
    (hy : x ∈ selectorClockWordEvent R s v) : u = v := by
  have H (s : Fin q × Fin 2) (p : Bool) (w z : List (Fin 2 × Fin 2))
      (hw : selectorClockBoundary R s p B w) (hz : selectorClockBoundary R s p B z)
      (h₀ : selectorPairedWord R s p x w.length = w) (h₁ : selectorPairedWord R s p x z.length = z) : w = z := by
    have h (w z : List (Fin 2 × Fin 2)) (hw : selectorClockBoundary R s p B w)
        (hz : selectorClockBoundary R s p B z) (h₀ : selectorPairedWord R s p x w.length = w)
        (h₁ : selectorPairedWord R s p x z.length = z) (hle : w.length ≤ z.length) : w = z := by
      have he := causalPairWord_take (selectorPairedRoot p ∘ selectorFreeLeaderRoot R s p)
        (fun w a => selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)) x z.length w.length hle
      change (selectorPairedWord R s p x z.length).take w.length = selectorPairedWord R s p x w.length at he
      rw [h₀,h₁] at he
      exact markedClockStop_prefix_free _ _ Prod.fst (s,p) B w z (z.drop w.length) hw hz
        (calc z = z.take w.length ++ z.drop w.length := (List.take_append_drop _ _).symm
              _ = w ++ z.drop w.length := congrArg (fun l => l ++ z.drop w.length) he)
    by_cases hle : w.length ≤ z.length
    · exact h w z hw hz h₀ h₁ hle
    · exact (h z w hz hw h₁ h₀ (le_of_not_ge hle)).symm
  exact Prod.ext (H s.1 false u.1 v.1 hu.2.2.1 hv.2.2.1 hx.1 hy.1)
    (H s.2 true u.2 v.2 hu.2.2.2 hv.2.2.2 hx.2 hy.2)

/-- Valid transcripts at a common schedule are pairwise disjoint on
independent block arrays, by uniqueness at each local boundary. -/
theorem selectorClockTrace_unique {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (B r H N : ℕ) (s : SelectorClockControls q) (u v : List SelectorClockWords)
    (hu : selectorClockTraceValid R B r H N s u) (hv : selectorClockTraceValid R B r H N s v)
    (x : ℕ × SelectorPairedRoots → Fin 2)
    (hx : x ∈ rootPrescription (selectorClockTracePrescription R s u))
    (hy : x ∈ rootPrescription (selectorClockTracePrescription R s v)) : u = v := by
  induction N generalizing s u v x with
  | zero =>
      cases u with
      | nil => contradiction
      | cons a u =>
          cases v with
          | nil => contradiction
          | cons b v =>
              cases u with
              | cons => contradiction
              | nil =>
                  cases v with
                  | cons => contradiction
                  | nil =>
                      have H := selectorClockWord_unique R s r H a b hu hv (fun r => x (0,r))
                        ((selectorClockTracePrescription_cons R s a [] x).mp hx).1
                        ((selectorClockTracePrescription_cons R s b [] x).mp hy).1
                      rw [H]
  | succ n ih =>
      cases u with
      | nil => contradiction
      | cons a u =>
          cases v with
          | nil => contradiction
          | cons b v =>
              have h₀ := (selectorClockTracePrescription_cons R s a u x).mp hx
              have h₁ := (selectorClockTracePrescription_cons R s b v x).mp hy
              have he := selectorClockWord_unique R s B H a b hu.1 hv.1 (fun r => x (0,r)) h₀.1 h₁.1
              subst b
              rw [ih _ u v hu.2 hv.2 _ h₀.2 h₁.2]

end
end Agafonov.Algthermo.Heads
