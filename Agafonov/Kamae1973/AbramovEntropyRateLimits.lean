import Agafonov.Kamae1973.EntropyIncrements
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entropy rate as the limit of stationary entropy increments

For a finite-alphabet stationary block law, one-step entropy increments
decrease and converge to the entropy rate. This is the finite conditional
entropy limit used in Kamae (1973), Lemma 4.2 and formula (4.24),
and the entropy-rate step of the finite-partition proof.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- The empty block carries a single atom of mass one. -/
private theorem entropyZeroBlock
    {C : Type*} [Fintype C] (κ : BlockFamily C) :
    κ.blockEntropy 0 = 0 := by
  classical
  have hmass : κ.law 0 (default : Fin 0 → C) = 1 := by
    simpa using κ.normalized 0
  simp [BlockFamily.blockEntropy, finiteLawEntropy, hmass]

/-- The last of the first n+1 decreasing increments is at most
their arithmetic mean, by a finite telescoping induction. -/
private theorem entropyIncrement_scaled_le
    {C : Type*} [Fintype C] (κ : BlockFamily C) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) *
        (κ.blockEntropy (n + 1) - κ.blockEntropy n) ≤
      κ.blockEntropy (n + 1) := by
  induction n with
  | zero =>
      norm_num [entropyZeroBlock κ]
  | succ n ih =>
      have hscale :
          ((n + 1 : ℕ) : ℝ) *
              (κ.blockEntropy (n + 2) - κ.blockEntropy (n + 1)) ≤
            ((n + 1 : ℕ) : ℝ) *
              (κ.blockEntropy (n + 1) - κ.blockEntropy n) :=
        mul_le_mul_of_nonneg_left
          (blockEntropy_increment_antitone κ n)
          (Nat.cast_nonneg (n + 1))
      calc
        ((n + 1 + 1 : ℕ) : ℝ) *
            (κ.blockEntropy (n + 1 + 1) -
              κ.blockEntropy (n + 1)) =
            ((n + 1 : ℕ) : ℝ) *
              (κ.blockEntropy (n + 2) -
                κ.blockEntropy (n + 1)) +
              (κ.blockEntropy (n + 2) -
                κ.blockEntropy (n + 1)) := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring
        _ ≤ ((n + 1 : ℕ) : ℝ) *
              (κ.blockEntropy (n + 1) -
                κ.blockEntropy n) +
              (κ.blockEntropy (n + 2) -
                κ.blockEntropy (n + 1)) :=
          add_le_add hscale le_rfl
        _ ≤ κ.blockEntropy (n + 1) +
              (κ.blockEntropy (n + 2) -
                κ.blockEntropy (n + 1)) :=
          add_le_add ih le_rfl
        _ = κ.blockEntropy (n + 1 + 1) := by
          ring

/-- Each entropy increment is bounded above by its block-entropy
average. Together with the infimum definition of entropy rate, this
provides the upper half of the convergence squeeze. -/
private theorem entropyIncrement_le_average
    {C : Type*} [Fintype C] (κ : BlockFamily C) (n : ℕ) :
    κ.blockEntropy (n + 1) - κ.blockEntropy n ≤
      κ.blockEntropy (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.succ_pos n)
  apply (le_div_iff₀ hden).2
  calc
    (κ.blockEntropy (n + 1) - κ.blockEntropy n) *
        ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) *
          (κ.blockEntropy (n + 1) - κ.blockEntropy n) := by
      ring
    _ ≤ κ.blockEntropy (n + 1) :=
      entropyIncrement_scaled_le κ n

/-- The nonincreasing sequence of conditional entropy increments
converges to the entropy rate, without an ergodicity hypothesis.
This is the increment limit in Kamae (1973), Lemma 4.2, (4.24). -/
theorem entropyRate_tendsto_increments
    {C : Type*} [Fintype C] (κ : BlockFamily C) :
    Tendsto
      (fun n : ℕ =>
        κ.blockEntropy (n + 1) - κ.blockEntropy n)
      atTop (𝓝 κ.entropyRate) := by
  have hanti :
      Antitone (fun n : ℕ =>
        κ.blockEntropy (n + 1) - κ.blockEntropy n) := by
    apply antitone_nat_of_succ_le
    intro n
    exact blockEntropy_increment_antitone κ n
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Filter.Eventually.of_forall fun n =>
      lt_of_lt_of_le hb (entropyRate_le_increment κ n)
  · intro b hb
    change (⨅ k : ℕ,
      κ.blockEntropy (k + 1) / ((k + 1 : ℕ) : ℝ)) < b at hb
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hb
    have hsmall :
        κ.blockEntropy (k + 1) - κ.blockEntropy k < b :=
      lt_of_le_of_lt (entropyIncrement_le_average κ k) hk
    filter_upwards [eventually_ge_atTop k] with n hn
    exact lt_of_le_of_lt (hanti hn) hsmall

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.entropyRate_tendsto_increments
