import Agafonov.MatrixNormality.ProbabilisticCapitalConvergence
import Agafonov.MatrixNormality.DiracBettingEmbedding

/-!
# Normality characterized by probabilistic betting automata

Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. By Theorem 8 the expected
capital of each fixed finite-state probabilistic betting automaton is
bounded along every normal input, so no such automaton E-succeeds on a
normal input. Conversely, the Dirac embedding of the deterministic
exponential-gain witness E-succeeds on every nonnormal input. The bound is
for each fixed automaton; no bound uniform over automata is needed.
-/

namespace Agafonov

/-- Theorem 8 makes the expected capital of a fixed probabilistic betting
automaton bounded along every normal input.
Bienvenu–Cifuentes–Gimbert (2026), Theorem 8 and Corollary 9. -/
theorem pba_expectedCapital_bounded_of_normal
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (B : ProbabilisticBettingAutomaton q S)
    (X : ℕ → Fin q) (hX : IsNormal X) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, B.expectedCapital X n ≤ C := by
  obtain ⟨α, hα, hconv⟩ := pba_expectedCapital_exponential_convergence hq B
  obtain ⟨ℓ, C, hℓ, hC, _hlim, hbound⟩ := hconv X hX
  refine ⟨ℓ + C, add_nonneg hℓ hC, fun n => ?_⟩
  have hexp : Real.exp (-α * (n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n))
  have hupper := (abs_le.mp (hbound n)).2
  have hscaled : C * Real.exp (-α * (n : ℝ)) ≤ C :=
    mul_le_of_le_one_right hC hexp
  linarith

/-- On a normal input no finite-state probabilistic betting automaton
E-succeeds. Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem normal_implies_no_pba_ESuccess
    {q : ℕ} (hq : 0 < q) (X : ℕ → Fin q)
    (hX : IsNormal X) :
    ∀ (S : Type*) [Fintype S]
      (B : ProbabilisticBettingAutomaton q S),
        ¬ B.ESucceeds X := by
  intro S _ B hE
  obtain ⟨C, _hC, hbound⟩ := pba_expectedCapital_bounded_of_normal hq B X hX
  obtain ⟨n, _hn, hlarge⟩ := hE (C + 1) 0
  linarith [hbound n]

/-- Corollary 9: a sequence is normal if and only if no finite-state
probabilistic betting automaton E-succeeds on it. The state types range
over `Type`, which contains the witness for nonnormal inputs.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem probabilisticBettingAutomata_iff_normal
    {q : ℕ} (hq : 0 < q) (X : ℕ → Fin q) :
    IsNormal X ↔
      ∀ (S : Type) [Fintype S]
        (B : ProbabilisticBettingAutomaton q S),
          ¬ B.ESucceeds X := by
  constructor
  · intro hX S _ B
    exact normal_implies_no_pba_ESuccess hq X hX S B
  · intro h
    by_contra hX
    obtain ⟨S, hS, B, hB⟩ := exists_pba_ESuccess_of_not_normal hq X hX
    exact @h S hS B hB

#print axioms pba_expectedCapital_bounded_of_normal
#print axioms normal_implies_no_pba_ESuccess
#print axioms probabilisticBettingAutomata_iff_normal

end Agafonov
