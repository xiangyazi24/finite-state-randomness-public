module
public import Agafonov.OrdinaryDimensionUpperBound
@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section
namespace WeightedGambler
variable {b : ℕ} {α : LetterDistribution b} {Q : Type*}

theorem positive_galeValue_pos (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hG : G.Positive) (s : ℝ) (q : Q) (w : List (Fin b)) :
    0 < G.galeValue s q w :=
  mul_pos (Real.rpow_pos_of_pos (α.wordMass_pos hα _) _) (G.capital_pos hG _ _)

theorem log_galeValue_eq (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hG : G.Positive) (s : ℝ) (q : Q) (w : List (Fin b)) :
    Real.log (G.galeValue s q w) = (1-s) * Real.log (α.wordMass w) +
      Real.log (G.capital q w) := by
  rw [galeValue, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (α.wordMass_pos hα _) _))
    (ne_of_gt (G.capital_pos hG _ _)), Real.log_rpow (α.wordMass_pos hα _)]

theorem log_galeValue_append (G : WeightedGambler α Q) (hα : α.FullSupport)
    (hG : G.Positive) (s : ℝ) (q : Q) (u v : List (Fin b)) :
    Real.log (G.galeValue s q (u ++ v)) = Real.log (G.galeValue s q u) +
      Real.log (G.galeValue s (G.run q u) v) := by
  simp only [G.log_galeValue_eq hα hG, LetterDistribution.wordMass_append,
    G.capital_append, Real.log_mul (ne_of_gt (α.wordMass_pos hα _))
      (ne_of_gt (α.wordMass_pos hα _)),
    Real.log_mul (ne_of_gt (G.capital_pos hG _ _)) (ne_of_gt (G.capital_pos hG _ _))]
  ring

/-- A uniform finite-state bound on each logarithmic gale increment. -/
def galeLogFactorBound [Fintype Q] (G : WeightedGambler α Q) (s : ℝ) : ℝ :=
  ∑ q, ∑ a, |(1-s) * Real.log (α.prob a) + Real.log (G.factor q a)|

theorem galeLogFactorBound_nonneg [Fintype Q] (G : WeightedGambler α Q) (s : ℝ) :
    0 ≤ G.galeLogFactorBound s :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem log_galeValue_le_length [Fintype Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) (hG : G.Positive) (s : ℝ) (q : Q) (w : List (Fin b)) :
    Real.log (G.galeValue s q w) ≤ (w.length : ℝ) * G.galeLogFactorBound s := by
  classical
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have hb : (1-s) * Real.log (α.prob a) + Real.log (G.factor q a) ≤
        G.galeLogFactorBound s := by
      apply (le_abs_self _).trans
      exact (Finset.single_le_sum (fun a _ => abs_nonneg ((1-s) * Real.log (α.prob a) + Real.log (G.factor q a))) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun a _ => abs_nonneg ((1-s) * Real.log (α.prob a) + Real.log (G.factor q a)))) (Finset.mem_univ q))
    rw [G.log_galeValue_eq hα hG, LetterDistribution.wordMass_cons, capital,
      Real.log_mul (ne_of_gt (hα a)) (ne_of_gt (α.wordMass_pos hα _)),
      Real.log_mul (ne_of_gt (hG q a)) (ne_of_gt (G.capital_pos hG _ _))]
    have hi := ih (G.step q a)
    rw [G.log_galeValue_eq hα hG] at hi
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Removing a suffix of length at most k loses at most a fixed logarithmic cost. -/
theorem log_galeValue_prefix_le_add [Fintype Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) (hG : G.Positive) (s : ℝ) (x : ℕ → Fin b)
    (n j : ℕ) :
    Real.log (G.galeValue s G.start (prefixList x (n+j))) ≤
      Real.log (G.galeValue s G.start (prefixList x n)) +
        (j : ℝ) * G.galeLogFactorBound s := by
  rw [prefix_add, G.log_galeValue_append hα hG]
  have h := G.log_galeValue_le_length hα hG s (G.run G.start (prefixList x n))
    (prefixList (fun i => x (n+i)) j)
  apply add_le_add_right
  simpa [prefixList] using h
/-- Eventual positive aligned logarithmic growth forces strong success at all prefixes. -/
theorem galeSucceedsStrongly_of_aligned_log_rate
    [Fintype Q] (G : WeightedGambler α Q)
    (hα : α.FullSupport) (hG : G.Positive) (x : ℕ → Fin b)
    {c s r : ℝ} (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a))
    (hs : s ≤ 1) (hmargin : (1-s)*c < r)
    {k : ℕ} (hk : 0 < k)
    (hf : ∀ᶠ n in atTop, r <
      Real.log (G.capital G.start (prefixList x ((n+1)*k))) /
        ((((n+1)*k : ℕ) : ℝ) * Real.log 2)) : G.GaleSucceedsStrongly s x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := (r - (1-s)*c) * Real.log 2
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hmargin) hlog2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨L, hL⟩ := exists_nat_gt ((M + (k : ℝ) * G.galeLogFactorBound s) / δ)
  filter_upwards [eventually_ge_atTop (max L (N*k))] with n hn
  have hnL : L ≤ n := (le_max_left _ _).trans hn
  have hnN : N*k ≤ n := (le_max_right _ _).trans hn
  have hidx : N ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hnN
  let m := (n/k+1)*k
  have hn_m : n ≤ m := by
    have hd := Nat.div_add_mod n k
    rw [Nat.mul_comm k] at hd
    have hm := Nat.mod_lt n hk
    dsimp [m]
    rw [Nat.add_mul, one_mul]
    omega
  have hgap : m-n ≤ k := by
    have hd := Nat.div_add_mod n k
    rw [Nat.mul_comm k] at hd
    dsimp [m]
    rw [Nat.add_mul, one_mul]
    omega
  have hmpos : 0 < m := Nat.mul_pos (Nat.succ_pos _) hk
  have hden : (0 : ℝ) < (m : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast hmpos) hlog2
  have hcap := (lt_div_iff₀ hden).mp (hN (n/k) hidx)
  have hmass := α.log_wordMass_lower_bound hα c hc (prefixList x m)
  have hmass' := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hs)
  have hlength : (prefixList x m).length = m := by simp [prefixList]
  rw [hlength] at hmass'
  have hlarge : (m : ℝ) * δ < Real.log (G.galeValue s G.start (prefixList x m)) := by
    rw [G.log_galeValue_eq hα hG]
    change r * ((m : ℝ) * Real.log 2) < _ at hcap
    dsimp [δ]
    nlinarith
  have hcost := G.log_galeValue_prefix_le_add hα hG s x n (m-n)
  rw [Nat.add_sub_of_le hn_m] at hcost
  have hcost' : ((m-n : ℕ) : ℝ) * G.galeLogFactorBound s ≤
      (k : ℝ) * G.galeLogFactorBound s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hgap) (G.galeLogFactorBound_nonneg s)
  have hLm : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnL.trans hn_m
  have hM : M + (k : ℝ) * G.galeLogFactorBound s < (m : ℝ) * δ :=
    (div_lt_iff₀ hδ).mp (hL.trans_le hLm)
  have hlog : M < Real.log (G.galeValue s G.start (prefixList x n)) := by linarith
  have he := Real.add_one_le_exp (Real.log (G.galeValue s G.start (prefixList x n)))
  rw [Real.exp_log (G.positive_galeValue_pos hα hG s _ _)] at he
  linarith

end WeightedGambler
end
end Agafonov
