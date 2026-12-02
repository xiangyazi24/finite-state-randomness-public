import Agafonov.MatrixNormality.ProbabilisticBettingAutomaton
import Agafonov.WeightedSchnorrStimm
import Agafonov.WeightedNormality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding deterministic weighted gamblers into probabilistic betting automata

The transition kernel is a point mass at the deterministic next state.
Consequently the unnormalized state-capital distribution remains
concentrated at the state of the deterministic run, and expected capital
agrees exactly with weighted-gambler capital. This is the Dirac embedding
used in Bienvenu–Cifuentes–Gimbert (2026), Corollary 9.
-/

namespace Agafonov

open Filter
open scoped BigOperators Classical

namespace WeightedGambler

/-- The deterministic run after the first n letters of a stream is
updated by the next letter. -/
theorem run_prefix_succ {q : ℕ} {α : LetterDistribution q}
    {S : Type*} (G : WeightedGambler α S)
    (x : ℕ → Fin q) (n : ℕ) :
    G.run G.start (prefixList x (n + 1)) =
      G.step (G.run G.start (prefixList x n)) (x n) := by
  rw [prefix_add]
  show G.machine.run G.start
      (prefixList x n ++ prefixList (fun i => x (n + i)) 1) =
    G.step (G.machine.run G.start (prefixList x n)) (x n)
  rw [Selector.run_append]
  simp [machine, Selector.run, prefixList]

end WeightedGambler

/-- A deterministic weighted gambler is viewed as a PBA whose transition
kernel is concentrated at its deterministic next state.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
noncomputable def diracPBA
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (G : WeightedGambler (LetterDistribution.uniform q hq) S) :
    ProbabilisticBettingAutomaton q S := by
  classical
  refine
    { start := G.start
      transition := fun s a t => if t = G.step s a then 1 else 0
      transition_nonneg := ?_
      transition_sum_one := ?_
      betting := G.factor
      betting_nonneg := G.factor_nonneg
      fair := ?_ }
  · intro s a t
    split_ifs <;> norm_num
  · intro s a
    simp
  · intro s
    have hqR : (q : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hq)
    have hf := G.fair s
    change (∑ a : Fin q, (q : ℝ)⁻¹ * G.factor s a) = 1 at hf
    have hsum : ∑ a : Fin q, G.factor s a = (q : ℝ) := by
      calc
        (∑ a : Fin q, G.factor s a) =
            ∑ a : Fin q, (q : ℝ) * ((q : ℝ)⁻¹ * G.factor s a) := by
          apply Finset.sum_congr rfl
          intro a ha
          field_simp
        _ = (q : ℝ) * ∑ a : Fin q,
              (q : ℝ)⁻¹ * G.factor s a := by
          rw [Finset.mul_sum]
        _ = (q : ℝ) := by rw [hf]; ring
    exact hsum

/-- Under the Dirac transition kernel, the unnormalized state-capital
row is concentrated at the deterministic run state, with weight equal
to the deterministic capital. Bienvenu–Cifuentes–Gimbert (2026),
Corollary 9, point-mass embedding. -/
theorem dirac_stateCapital_eq
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (G : WeightedGambler (LetterDistribution.uniform q hq) S)
    (X : ℕ → Fin q) (n : ℕ) (t : S) :
    (diracPBA hq G).stateCapital X n t =
      if t = G.run G.start (prefixList X n) then
        G.capital G.start (prefixList X n) else 0 := by
  induction n generalizing t with
  | zero =>
      rfl
  | succ n ih =>
      rw [ProbabilisticBettingAutomaton.stateCapital_succ,
        WeightedGambler.run_prefix_succ, WeightedGambler.capital_prefix_succ]
      simp only [Matrix.vecMul, dotProduct, ih]
      rw [Finset.sum_eq_single (G.run G.start (prefixList X n))]
      · have hm :
            (diracPBA hq G).matrix (X n) (G.run G.start (prefixList X n)) t =
              G.factor (G.run G.start (prefixList X n)) (X n) *
                (if t = G.step (G.run G.start (prefixList X n)) (X n)
                  then 1 else 0) := rfl
        rw [if_pos rfl, hm]
        split_ifs <;> ring
      · intro s _ hs
        rw [if_neg hs, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- Expected capital of the Dirac embedding is exactly the deterministic
weighted-gambler capital at every prefix. Bienvenu–Cifuentes–Gimbert
(2026), Corollary 9. -/
theorem dirac_expectedCapital_eq_weightedCapital
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (G : WeightedGambler (LetterDistribution.uniform q hq) S)
    (X : ℕ → Fin q) (n : ℕ) :
    (diracPBA hq G).expectedCapital X n =
      G.capital G.start (prefixList X n) := by
  unfold ProbabilisticBettingAutomaton.expectedCapital
  simp_rw [dirac_stateCapital_eq hq G X n]
  simp

/-- Arbitrarily late exponential capital gains imply the exact
tail-unbounded E-success predicate after Dirac embedding.
Bienvenu–Cifuentes–Gimbert (2026), Corollary 9. -/
theorem dirac_ESuccess_of_frequentExponentialGain
    {q : ℕ} (hq : 0 < q)
    {S : Type*} [Fintype S]
    (G : WeightedGambler (LetterDistribution.uniform q hq) S)
    (X : ℕ → Fin q)
    (hG : G.FrequentExponentialGain X) :
    (diracPBA hq G).ESucceeds X := by
  rcases hG with ⟨r, hr, hgain⟩
  intro R N
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp
      (hpow.eventually (eventually_ge_atTop R))
  obtain ⟨n, hn, hcapital⟩ := hgain (max N N₁)
  refine ⟨n, le_trans (le_max_left N N₁) hn, ?_⟩
  rw [dirac_expectedCapital_eq_weightedCapital]
  exact le_trans (hN₁ n (le_trans (le_max_right N N₁) hn)) hcapital

/-- Every nonnormal input has an E-successful probabilistic betting
automaton, using the rational weighted exponential-gain witness and
its point-mass embedding. Bienvenu–Cifuentes–Gimbert (2026),
Corollary 9. -/
theorem exists_pba_ESuccess_of_not_normal
    {q : ℕ} (hq : 0 < q) (X : ℕ → Fin q)
    (hX : ¬ IsNormal X) :
    ∃ (S : Type) (_ : Fintype S)
      (B : ProbabilisticBettingAutomaton q S),
        B.ESucceeds X := by
  have hnot :
      ¬ IsWeightedNormal (LetterDistribution.uniform q hq) X := by
    intro h
    exact hX ((isWeightedNormal_uniform_iff hq X).mp h)
  have hfull : (LetterDistribution.uniform q hq).FullSupport := by
    intro a
    simp [LetterDistribution.uniform, hq]
  obtain ⟨S, hS, G, _hpositive, _hrational, hgain⟩ :=
    exists_rational_weighted_exponential_gain
      (LetterDistribution.uniform q hq) hfull X hnot
  exact ⟨S, hS, diracPBA hq G,
    dirac_ESuccess_of_frequentExponentialGain hq G X hgain⟩

#print axioms WeightedGambler.run_prefix_succ
#print axioms diracPBA
#print axioms dirac_stateCapital_eq
#print axioms dirac_expectedCapital_eq_weightedCapital
#print axioms dirac_ESuccess_of_frequentExponentialGain
#print axioms exists_pba_ESuccess_of_not_normal

end Agafonov
