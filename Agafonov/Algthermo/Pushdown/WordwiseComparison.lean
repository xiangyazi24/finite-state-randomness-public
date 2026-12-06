module
public import Agafonov.Algthermo.FiniteWordEntropyAssembly
public import Agafonov.Algthermo.PushdownMassComparison
@[expose] public section

/-! Wordwise comparison of pushdown masses with rational finite-state
masses, Corollary 4.2. Apply the finite-word entropy bound on the longest
aligned prefix, and the Laplace predictor on the full word. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage
open scoped Classical

noncomputable section

/-- Pushdown masses are nonnegative and at most one, even on words
with an undefined snapshot. -/
theorem pushdown_wordMass_bounds (G : PushdownGambler) (w : Word) :
    0 ≤ G.wordMass w ∧ G.wordMass w ≤ 1 :=
  storage_mass_bounds G.toPushdown.control G.timing
    (fun c => G.bet c.state c.top) w

/-- The positive-mass surprisal cost of a pushdown word is nonnegative. -/
theorem pushdown_cost_nonneg (G : PushdownGambler) (w : Word)
    (hw : 0 < G.wordMass w) : 0 ≤ logBits (1/G.wordMass w) := by
  have h : 1 ≤ 1/G.wordMass w := (le_div_iff₀ hw).mpr
    (by simpa only [one_mul] using (pushdown_wordMass_bounds G w).2)
  exact div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by norm_num))

/-- One rational finite-state predictor and one constant control the
surprisal on every word of positive pushdown mass. -/
theorem wordwise_cost_bound (G : PushdownGambler) (η : ℝ) (hη : 0 < η) :
    ∃ μ ∈ fsMasses, ∃ D : ℝ, 0 ≤ D ∧
      ∀ w : Word, 0 < G.wordMass w →
        0 < μ w ∧
        logBits (1/μ w) ≤ 2 * logBits (1/G.wordMass w) +
          η * (w.length : ℝ) + D := by
  obtain ⟨c, _, hentropy⟩ := finiteWordEntropy_holds G
  obtain ⟨k, hk, hsmall⟩ :=
    exists_small_logarithmic_overhead c 0 (η/2) (half_pos hη) 2
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hsmall' : c * logBits (k : ℝ) ≤ (η/2) * (k : ℝ) := by
    apply le_of_lt
    apply (div_lt_iff₀ hkR).mp
    simpa only [add_zero] using hsmall
  obtain ⟨μ,hμ,D,hD,hshort,hlong⟩ :=
    laplace_word_costs k (by omega) (η * (k : ℝ)/2)
      (half_pos (mul_pos hη hkR))
  refine ⟨μ,hμ,D,hD,?_⟩
  intro w hw
  by_cases hlen : w.length < k
  · obtain ⟨hp,hc'⟩ := hshort w hlen
    refine ⟨hp,hc'.trans ?_⟩
    exact le_add_of_nonneg_left (add_nonneg
      (mul_nonneg (by norm_num) (pushdown_cost_nonneg G w hw))
      (mul_nonneg hη.le (Nat.cast_nonneg _)))
  · let N := w.length / k
    let u := w.take (N*k)
    let v := w.drop (N*k)
    have hN : 1 ≤ N := by
      change 1 ≤ w.length / k
      apply (Nat.le_div_iff_mul_le hkpos).mpr
      simpa only [one_mul] using Nat.le_of_not_gt hlen
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNk : N*k ≤ w.length := Nat.div_mul_le_self _ _
    have hu : u.length = N*k := by
      simp only [u, List.length_take, Nat.min_eq_left hNk]
    have hv : v.length < k := by
      have hmod := Nat.mod_lt w.length hkpos
      have hdecomp := Nat.mod_add_div w.length k
      have E : w.length % k + N*k = w.length := by
        simpa only [N, Nat.mul_comm] using hdecomp
      change (w.drop (N*k)).length < k
      rw [List.length_drop]
      omega
    have huv : u ++ v = w := List.take_append_drop _ _
    have hmass : G.wordMass w ≤ G.wordMass u := pushdownMass_take_le G w _ hNk
    have hpu : 0 < G.wordMass u := hw.trans_le hmass
    have hcost := massCost_antitone hw hmass
    obtain ⟨hμpos,hμcost⟩ := hlong N u v hN hu hv
    rw [huv] at hμpos hμcost
    have hE := hentropy k N u hk hN hu hpu
    have hNkR : (N : ℝ)*(k : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast hNk
    have hcharge : c * logBits (k : ℝ) + η*(k : ℝ)/2 ≤ η*(k : ℝ) := by
      calc
        _ ≤ (η/2)*(k : ℝ) + η*(k : ℝ)/2 := add_le_add hsmall' le_rfl
        _ = _ := by ring
    refine ⟨hμpos, ?_⟩
    calc
      logBits (1/μ w) ≤ (N : ℝ) * alignedEntropy u k N +
          (N : ℝ) * (η*(k : ℝ)/2) + D := hμcost
      _ ≤ (N : ℝ) * ((2 : ℝ)/(N : ℝ)*logBits (1/G.wordMass u) +
          c*logBits (k : ℝ)) + (N : ℝ)*(η*(k : ℝ)/2) + D :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hE hNR.le) le_rfl) le_rfl
      _ = 2 * logBits (1/G.wordMass u) +
          (N : ℝ)*(c*logBits (k : ℝ) + η*(k : ℝ)/2) + D := by
        field_simp [hNR.ne']; ring
      _ ≤ 2 * logBits (1/G.wordMass w) + (N : ℝ)*(η*(k : ℝ)) + D :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 2))
            (mul_le_mul_of_nonneg_left hcharge hNR.le)) le_rfl
      _ = 2 * logBits (1/G.wordMass w) + η*((N : ℝ)*(k : ℝ)) + D := by ring
      _ ≤ _ := add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNkR hη.le)) le_rfl

end
end Agafonov.Algthermo.Pushdown

namespace Agafonov.Algthermo.Storage

open Agafonov.Algthermo.Pushdown

/-- Wordwise comparison, including undefined or zero-mass words. -/
theorem wordwiseComparison_holds : wordwiseComparisonStatement := by
  intro G η hη
  obtain ⟨μ,hμ,D,hD,hcost⟩ := wordwise_cost_bound G η hη
  refine ⟨μ,hμ,D,hD,?_⟩
  intro w
  rcases eq_or_lt_of_le (pushdown_wordMass_bounds G w).1 with hz | hp
  · rw [← hz]
    simpa using (fsMass_bounds hμ w).1
  · obtain ⟨hμp,hc⟩ := hcost w hp
    have h := square_mass_le_of_cost (G.wordMass w) (μ w)
      (D + η*(w.length : ℝ)) hp hμp (by
        calc
          _ ≤ 2*logBits (1/G.wordMass w) + η*(w.length : ℝ) + D := hc
          _ = _ := by ring)
    simpa only [neg_add, sub_eq_add_neg] using h

end Agafonov.Algthermo.Storage
