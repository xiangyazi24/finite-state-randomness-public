import Agafonov.MatrixNormality.DiracBettingEmbedding
import Agafonov.MatrixNormality.NormalityCharacterization
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Transport of probabilistic betting automata across finite-state equivalences

A bijective relabelling of the state space preserves the stochastic
transition kernel, betting factors, finite-prefix state-capital weights,
expected capital, and E-success. Lifting the finite witness to an arbitrary
universe therefore removes the universe restriction from the automata
quantifier in Bienvenu–Cifuentes–Gimbert (2026), Corollary 9.
-/

namespace Agafonov

open scoped BigOperators Classical

universe u

namespace ProbabilisticBettingAutomaton

/-- Relabel the states of a probabilistic betting automaton along a finite
equivalence. The transition probabilities and betting factors are transported
by the inverse equivalence. Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
noncomputable def transport {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T) :
    ProbabilisticBettingAutomaton q T := by
  classical
  refine
    { start := e B.start
      transition := fun t a t' =>
        B.transition (e.symm t) a (e.symm t')
      transition_nonneg := ?_
      transition_sum_one := ?_
      betting := fun t a => B.betting (e.symm t) a
      betting_nonneg := ?_
      fair := ?_ }
  · intro t a t'
    exact B.transition_nonneg (e.symm t) a (e.symm t')
  · intro t a
    calc
      (∑ t' : T, B.transition (e.symm t) a (e.symm t')) =
          ∑ s : S, B.transition (e.symm t) a s :=
        Equiv.sum_comp e.symm _
      _ = 1 := B.transition_sum_one (e.symm t) a
  · intro t a
    exact B.betting_nonneg (e.symm t) a
  · intro t
    exact B.fair (e.symm t)

private theorem transport_startRow {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T) (t : T) :
    (B.transport e).startRow t = B.startRow (e.symm t) := by
  classical
  simp [ProbabilisticBettingAutomaton.startRow, transport,
    Equiv.symm_apply_eq]

private theorem transport_matrix {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T)
    (a : Fin q) (s t : T) :
    (B.transport e).matrix a s t =
      B.matrix a (e.symm s) (e.symm t) := rfl

/-- State-capital weights are carried coordinatewise by a state-space
equivalence. Bienvenu–Cifuentes–Gimbert (2026), Corollary 9 and the
finite-prefix identity used in the proof of Theorem 8. -/
theorem transport_stateCapital {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T)
    (X : ℕ → Fin q) (n : ℕ) (t : T) :
    (B.transport e).stateCapital X n t =
      B.stateCapital X n (e.symm t) := by
  classical
  induction n generalizing t with
  | zero =>
      change (B.transport e).startRow t = B.startRow (e.symm t)
      exact transport_startRow B e t
  | succ n ih =>
      change
        (∑ s : T,
          (B.transport e).stateCapital X n s *
            (B.transport e).matrix (X n) s t) =
        ∑ s : S,
          B.stateCapital X n s * B.matrix (X n) s (e.symm t)
      calc
        _ =
          ∑ s : T,
            B.stateCapital X n (e.symm s) *
              B.matrix (X n) (e.symm s) (e.symm t) := by
                apply Finset.sum_congr rfl
                intro s _hs
                rw [ih s, transport_matrix B e (X n) s t]
        _ =
          ∑ s : S,
            B.stateCapital X n s * B.matrix (X n) s (e.symm t) :=
          Equiv.sum_comp e.symm
            (fun s => B.stateCapital X n s * B.matrix (X n) s (e.symm t))

/-- Expected capital is invariant under relabelling the finite state space.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem transport_expectedCapital {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T)
    (X : ℕ → Fin q) (n : ℕ) :
    (B.transport e).expectedCapital X n = B.expectedCapital X n := by
  classical
  unfold expectedCapital
  calc
    (∑ t : T, (B.transport e).stateCapital X n t) =
        ∑ t : T, B.stateCapital X n (e.symm t) := by
      apply Finset.sum_congr rfl
      intro t _ht
      exact transport_stateCapital B e X n t
    _ = ∑ s : S, B.stateCapital X n s :=
      Equiv.sum_comp e.symm _

/-- E-success is invariant under a bijective relabelling of the state space.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem transport_ESucceeds_iff {q : ℕ} {S T : Type*}
    [Fintype S] [Fintype T]
    (B : ProbabilisticBettingAutomaton q S) (e : S ≃ T)
    (X : ℕ → Fin q) :
    (B.transport e).ESucceeds X ↔ B.ESucceeds X := by
  simp [ESucceeds, transport_expectedCapital]

end ProbabilisticBettingAutomaton

/-- Every nonnormal input has an E-successful probabilistic betting
automaton whose finite state type lies in the prescribed universe. The
witness is obtained by lifting the small-universe witness.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem exists_pba_ESuccess_of_not_normal_ulift
    {q : ℕ} (hq : 0 < q) (X : ℕ → Fin q)
    (hX : ¬ IsNormal X) :
    ∃ (S : Type u) (_ : Fintype S)
      (B : ProbabilisticBettingAutomaton q S), B.ESucceeds X := by
  obtain ⟨S, hS, B, hB⟩ :=
    exists_pba_ESuccess_of_not_normal hq X hX
  let e : S ≃ ULift.{u} S := Equiv.ulift.symm
  refine ⟨ULift.{u} S, inferInstance, B.transport e, ?_⟩
  exact (ProbabilisticBettingAutomaton.transport_ESucceeds_iff B e X).2 hB

/-- Corollary 9 with no restriction on the universe of the finite state
type. Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem probabilisticBettingAutomata_iff_normal_univ
    {q : ℕ} (hq : 0 < q) (X : ℕ → Fin q) :
    IsNormal X ↔
      ∀ (S : Type u) [Fintype S]
        (B : ProbabilisticBettingAutomaton q S), ¬ B.ESucceeds X := by
  constructor
  · intro hX S _ B
    exact normal_implies_no_pba_ESuccess hq X hX S B
  · intro h
    by_contra hX
    obtain ⟨S, hS, B, hB⟩ :=
      exists_pba_ESuccess_of_not_normal_ulift.{u} hq X hX
    exact @h S hS B hB

#print axioms ProbabilisticBettingAutomaton.transport
#print axioms ProbabilisticBettingAutomaton.transport_stateCapital
#print axioms ProbabilisticBettingAutomaton.transport_expectedCapital
#print axioms ProbabilisticBettingAutomaton.transport_ESucceeds_iff
#print axioms exists_pba_ESuccess_of_not_normal_ulift
#print axioms probabilisticBettingAutomata_iff_normal_univ

end Agafonov
