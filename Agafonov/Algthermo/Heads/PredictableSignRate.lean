module
public import Agafonov.Algthermo.Heads.BlindStageSpeedLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Almost sure rates for bounded causal signed tests

In the adaptive corridor of *Selection-based multi-head
Kamae–Weiss* (§3.14.16), a finite predictor places a tested
wager before the next fresh input bit. The accumulated signed
reward from all uncopied steps is sublinear.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Topology
open scoped ENNReal Classical

noncomputable section

private theorem predictableSignReward_ae_bound (c : List (Fin 2) → ℝ)
    (hc : ∀ u, |c u| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂(fairRootLaw ℕ), ∀ᶠ n : ℕ in atTop,
      |predictableSignReward c [] (prefixList x n)/(n : ℝ)| ≤ ε := by
  let μ := fairRootLaw ℕ
  let E (n : ℕ) : Set (ℕ → Fin 2) := {x | ε < |predictableSignReward c [] (prefixList x n)/(n : ℝ)|}
  let r := Real.exp (-(ε^2)/2)
  have ht : ∀ n, μ (E n) ≤ ENNReal.ofReal (2*r^n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      have H : E 0 = ∅ := by ext x; simp [E,hε.not_gt]
      rw [H,measure_empty]
      exact zero_le
    · have hn₀ : 0 < n := Nat.pos_of_ne_zero hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
      let b := ε*(n : ℝ)
      have hb : 0 < b := by unfold b; positivity
      have htail (f : List (Fin 2) → ℝ) (hf : ∀ u, |f u| ≤ 1) :
          μ {x | b < predictableSignReward f [] (prefixList x n)} ≤ ENNReal.ofReal (r^n) := by
        rw [show μ {x | b < predictableSignReward f [] (prefixList x n)} =
          ENNReal.ofReal (Agafonov.wordProb n (fun w => b < predictableSignReward f [] (List.ofFn w))) from
          fairRoot_test_eq_wordProb n (fun w => b < predictableSignReward f [] (List.ofFn w))]
        apply ENNReal.ofReal_le_ofReal
        refine (predictableSignReward_upper_tail f hf n hn₀ b hb).trans_eq ?_
        rw [show r^n = Real.exp ((n : ℝ)*(-(ε^2)/2)) from (Real.exp_nat_mul _ _).symm]
        congr 1
        unfold b
        field_simp [ne_of_gt hn']
      let A : Set (ℕ → Fin 2) := {x | b < predictableSignReward c [] (prefixList x n)}
      let B : Set (ℕ → Fin 2) := {x | b < predictableSignReward (fun u => -c u) [] (prefixList x n)}
      have hs : E n ⊆ A∪B := by
        intro x hx
        let v := predictableSignReward c [] (prefixList x n)
        change ε < |v/(n : ℝ)| at hx
        rw [abs_div,abs_of_pos hn'] at hx
        have H : b < |v| := (lt_div_iff₀ hn').1 hx
        by_cases hv : 0 ≤ v
        · left
          change b < v
          simpa only [abs_of_nonneg hv] using H
        · right
          change b < predictableSignReward (fun u => -c u) [] (prefixList x n)
          rw [predictableSignReward_neg]
          simpa only [abs_of_neg (lt_of_not_ge hv)] using H
      calc
        _ ≤ μ A+μ B := (measure_mono hs).trans (measure_union_le _ _)
        _ ≤ _ := by
          rw [two_mul,ENNReal.ofReal_add (by positivity : 0 ≤ r^n) (by positivity)]
          exact add_le_add (htail c hc) (htail (fun u => -c u) (fun u => by simpa only [abs_neg] using hc u))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold r; positivity)]
    apply Real.exp_lt_one_iff.mpr
    have H : 0 < ε^2/2 := by positivity
    simpa only [neg_div] using neg_lt_zero.mpr H
  have hs := (summable_geometric_of_norm_lt_one hr).mul_left 2
  have hsum : (∑' n, μ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum ht)
  filter_upwards [ae_eventually_notMem (μ := μ) hsum] with x hx
  exact hx.mono (fun n h => le_of_not_gt h)

/-- On fair roots any uniformly bounded predictable signed
reward has normalized rate zero. -/
theorem predictableSignReward_ae_rate (c : List (Fin 2) → ℝ) (hc : ∀ u, |c u| ≤ 1) :
    ∀ᵐ x ∂(fairRootLaw ℕ), Tendsto (fun n : ℕ => predictableSignReward c [] (prefixList x n)/(n : ℝ))
      atTop (𝓝 0) := by
  have H (j : ℕ) := predictableSignReward_ae_bound c hc (1/((j : ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr H] with x hx
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx j] with n hn
  simpa only [Real.dist_eq,sub_zero] using hn.trans_lt hj

end
end Agafonov.Algthermo.Heads
