import Agafonov.Algthermo.ObservationSelection
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Range

/-!
# Observation-language and countable-controller representations

Finite-state movement is paired with a right continuation language.
The physical execution lemma compares the two controllers at each
pre-read time, without restricting virtual observation words.
-/

namespace Agafonov.Algthermo

open Multihead

noncomputable section

/-- The finite driver's state after a virtual observation word. -/
private def driverState {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (w : List (View b k)) : Fin q :=
  w.foldl (fun s a => (G.step s a.1 a.2).1) G.start

private theorem driverState_snoc {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (w : List (View b k)) (a : View b k) :
    driverState G (w ++ [a]) = (G.step (driverState G w) a.1 a.2).1 := by
  simp only [driverState, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem virtualState_snoc {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (w : List (View b k)) (a : View b k) :
    R.virtualState (w ++ [a]) = (R.step (R.virtualState w) a).1 := by
  simp only [SelectionRule.virtualState, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- The new physical observation is appended after the preceding history. -/
private theorem history_snoc {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (n : ℕ) :
    history G x (n + 1) =
      history G x n ++ [(fun i => x (G.position x n i), x n)] := by
  unfold history
  exact AdaptiveMultiheadGambler.prefixList_snoc'
    (fun t => (fun i => x (G.position x t i), x t)) n

/-- Virtual folding of the finite driver agrees with its physical state. -/
private theorem driverState_history {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (x : ℕ → Fin b) (n : ℕ) :
    driverState G (history G x n) = (G.run x n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [history_snoc, driverState_snoc, ih]
      rfl

/-- Agreement of virtual movement instructions forces agreement of the
physical positions and of the virtual controller state at every time. -/
private theorem physical_execution {b q k : ℕ} {Q : Type}
    (R : SelectionRule b k Q)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (hmove : ∀ w a,
      (R.step (R.virtualState w) a).2 =
        (G.step (driverState G w) a.1 a.2).2)
    (x : ℕ → Fin b) (n : ℕ) :
    (R.run x n).1 = R.virtualState (history G x n) ∧
      (R.run x n).2 = (G.run x n).2 := by
  induction n with
  | zero =>
      constructor
      · simp [SelectionRule.run, SelectionRule.virtualState, history, prefixList]
      · rfl
  | succ n ih =>
      let a : View b k := (fun i => x (G.position x n i), x n)
      have hobs :
          (fun i => x ((R.run x n).2 i), x n) = a := by
        dsimp [a]
        rw [ih.2]
        rfl
      have hstep :
          (R.step (R.run x n).1
            (fun i => x ((R.run x n).2 i), x n)).2 =
          (G.step (G.run x n).1
            (fun i => x ((G.run x n).2 i)) (x n)).2 := by
        rw [hobs, ih.1, hmove (history G x n) a, driverState_history]
        rfl
      constructor
      · change
          (R.step (R.run x n).1
            (fun i => x ((R.run x n).2 i), x n)).1 =
          R.virtualState (history G x (n + 1))
        rw [history_snoc G x n, virtualState_snoc, ← ih.1, hobs]
      · change
          (fun i => (R.run x n).2 i +
            ((R.step (R.run x n).1
              (fun i => x ((R.run x n).2 i), x n)).2 i).toNat) =
          (fun i => (G.run x n).2 i +
            ((G.step (G.run x n).1
              (fun i => x ((G.run x n).2 i)) (x n)).2 i).toNat)
        funext i
        rw [hstep, ih.2]

/-- A state of the residual controller is a right language represented
by at least one finite virtual observation word. -/
private abbrev ObservationMemory {b k : ℕ}
    (L : Set (List (View b k))) :=
  {S : Set (List (View b k)) // S ∈ Set.range (residual L)}

private instance observationMemoryCountable {b k : ℕ}
    (L : Set (List (View b k))) : Countable (ObservationMemory L) := by
  classical
  exact (Set.countable_range (residual L)).to_subtype

/-- Feed one observation into a reachable right continuation language. -/
private def advanceLanguage {b k : ℕ}
    (L : Set (List (View b k))) (S : ObservationMemory L)
    (a : View b k) : ObservationMemory L :=
  ⟨{v | a :: v ∈ S.1}, by
    rcases S.2 with ⟨w, hw⟩
    refine ⟨w ++ [a], ?_⟩
    rw [← hw]
    ext v
    simp [residual, List.append_assoc]⟩

private theorem advanceLanguage_spec {b k : ℕ}
    (L : Set (List (View b k))) (S : ObservationMemory L)
    (a : View b k) (w : List (View b k))
    (h : S.1 = residual L w) :
    (advanceLanguage L S a).1 = residual L (w ++ [a]) := by
  ext v
  simp [advanceLanguage, h, residual, List.append_assoc]

/-- A countable controller with a finite driver and right-language memory. -/
private def languageRule {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) :
    SelectionRule b k (Fin q × ObservationMemory L) := by
  classical
  exact
    { start := (G.start, ⟨residual L [], ⟨[], rfl⟩⟩)
      accepts := fun s => decide ([] ∈ s.2.1)
      step := fun s a =>
        (( (G.step s.1 a.1 a.2).1, advanceLanguage L s.2 a),
          (G.step s.1 a.1 a.2).2) }

/-- On every virtual word, the controller stores exactly the driver's
folded state and the language's right residual. -/
private theorem language_virtual {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (w : List (View b k)) :
    (languageRule G L).virtualState w =
      (driverState G w, ⟨residual L w, ⟨w, rfl⟩⟩) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [virtualState_snoc, driverState_snoc, ih]
      change
        ((G.step (driverState G w) a.1 a.2).1,
          advanceLanguage L
            (⟨residual L w, ⟨w, rfl⟩⟩ : ObservationMemory L) a) =
        ((G.step (driverState G w) a.1 a.2).1,
          (⟨residual L (w ++ [a]), ⟨w ++ [a], rfl⟩⟩ :
            ObservationMemory L))
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact advanceLanguage_spec L
          (⟨residual L w, ⟨w, rfl⟩⟩ : ObservationMemory L)
          a w rfl

private theorem language_move {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) :
    ∀ w a,
      ((languageRule G L).step ((languageRule G L).virtualState w) a).2 =
        (G.step (driverState G w) a.1 a.2).2 := by
  intro w a
  rw [language_virtual G L w]
  rfl

/-- Only the finite driver's state and an accepted right residual need
be counted among accepting reachable states. -/
private theorem language_finiteFlags {b q k : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) k)
    (L : Set (List (View b k))) (hL : FiniteAccepting L) :
    (languageRule G L).finiteFlags := by
  classical
  let A : Set (Set (List (View b k))) := residual L '' L
  have hA : A.Finite := hL
  letI : Finite {S : Set (List (View b k)) // S ∈ A} := hA.to_subtype
  let liftAccept :
      Fin q × {S : Set (List (View b k)) // S ∈ A} →
        Fin q × ObservationMemory L :=
    fun z => (z.1, ⟨z.2.1, by
      rcases z.2.2 with ⟨w, _, hw⟩
      exact ⟨w, hw⟩⟩)
  have hbound : (Set.range liftAccept).Finite := Set.finite_range liftAccept
  change
    {s : Fin q × ObservationMemory L |
      (languageRule G L).accepts s = true ∧
        s ∈ Set.range (languageRule G L).virtualState}.Finite
  refine hbound.subset ?_
  rintro s ⟨hacc, ⟨w, rfl⟩⟩
  have hwL : w ∈ L := by
    rw [language_virtual G L w] at hacc
    simpa [languageRule, residual] using hacc
  refine ⟨(driverState G w,
    ⟨residual L w, ⟨w, hwL, rfl⟩⟩), ?_⟩
  rw [language_virtual G L w]

/-- Accept a virtual word exactly when its reached state accepts. -/
private def acceptanceLanguage {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) : Set (List (View b k)) :=
  {w | R.accepts (R.virtualState w) = true}

/-- The accepting continuations from a given controller state. -/
private def continuationLanguage {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (s : Q) : Set (List (View b k)) :=
  {v | R.accepts (v.foldl (fun t a => (R.step t a).1) s) = true}

private theorem acceptance_quotient {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (w : List (View b k)) :
    residual (acceptanceLanguage R) w =
      continuationLanguage R (R.virtualState w) := by
  ext v
  simp only [residual, acceptanceLanguage, continuationLanguage,
    SelectionRule.virtualState, List.foldl_append, Set.mem_setOf_eq]

/-- Every accepted right language is represented by a reachable
accepting state, of which there are finitely many. -/
private theorem acceptance_finite {b k : ℕ} {Q : Type}
    (R : SelectionRule b k Q) (hR : R.finiteFlags) :
    FiniteAccepting (acceptanceLanguage R) := by
  classical
  let F : Set Q :=
    {s | R.accepts s = true ∧ s ∈ Set.range R.virtualState}
  have hF : F.Finite := hR
  letI : Finite {s : Q // s ∈ F} := hF.to_subtype
  let f : {s : Q // s ∈ F} → Set (List (View b k)) :=
    fun s => continuationLanguage R s.1
  change (residual (acceptanceLanguage R) '' acceptanceLanguage R).Finite
  refine (Set.finite_range f).subset ?_
  rintro S ⟨w, hw, rfl⟩
  have hreach : R.virtualState w ∈ F :=
    ⟨hw, ⟨w, rfl⟩⟩
  exact ⟨⟨R.virtualState w, hreach⟩,
    (acceptance_quotient R w).symm⟩

/-- Language-based and countable-state presentations have identical
selection predicates when movement factors through a finite driver. -/
theorem observationRepresentation : ObservationRepresentationStatement := by
  intro b k hb P
  constructor
  · rintro ⟨q, G, L, hfinite, hselect⟩
    let R : SelectionRule b k (Fin q × ObservationMemory L) :=
      languageRule G L
    have hmove : ∀ w a,
        (R.step (R.virtualState w) a).2 =
          (G.step (driverState G w) a.1 a.2).2 :=
      language_move G L
    refine ⟨Fin q × ObservationMemory L, inferInstance, R, ?_, ?_, q, G, ?_⟩
    · exact language_finiteFlags G L hfinite
    · intro x n
      have hstate :=
        (physical_execution R G hmove x n).1
      rw [hstate, language_virtual G L (history G x n)]
      simpa [R, languageRule, residual] using hselect x n
    · intro w a
      exact hmove w a
  · rintro ⟨Q, hcountable, R, hfinite, hselect, q, G, hmove⟩
    letI : Countable Q := hcountable
    let L : Set (List (View b k)) := acceptanceLanguage R
    refine ⟨q, G, L, ?_, ?_⟩
    · exact acceptance_finite R hfinite
    · intro x n
      have hstate :=
        (physical_execution R G hmove x n).1
      rw [hselect x n, hstate]
      rfl

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.observationRepresentation
