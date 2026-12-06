module
public import Agafonov.Algthermo.GibbsBlockApproximation
public import Agafonov.Algthermo.GibbsCylinderProducts
public import Agafonov.UniformFrequency
@[expose] public section

/-!
# Sliding averages of cylinder energies

Subadditive log-ratio energies and their empirical bounds for the
suppression lemma in *Gibbs-generic likelihood ratios*, §2.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators

noncomputable section

/-- The logarithmic ratio with the cylinder product constant added on
nonempty words. -/
def suppressionEnergy {b : ℕ} (S P : List (Fin b) → ℝ) (D : ℝ) (w : List (Fin b)) : ℝ :=
  if w = [] then 0 else Real.log (S w / P w) + Real.log D

/-- The cylinder product constant makes the log ratio subadditive; an
exponential lower bound on the numerator gives the required linear growth. -/
theorem isWordEnergy_suppressionEnergy {b : ℕ} (S P : List (Fin b) → ℝ)
    {D ρ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hS : ∀ w, ρ ^ w.length ≤ S w) (hP : ∀ w, 0 < P w)
    (hP1 : ∀ w, P w ≤ 1)
    (hSub : ∀ u v, S (u ++ v) ≤ S u * S v)
    (hSuper : ∀ u v, P u * P v / D ≤ P (u ++ v)) :
    IsWordEnergy (suppressionEnergy S P D) := by
  let U := suppressionEnergy S P D
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hs (w : List (Fin b)) : 0 < S w := (pow_pos hρ _).trans_le (hS w)
  have hnil : U [] = 0 := by simp [U, suppressionEnergy]
  have hval (w : List (Fin b)) (hw : w ≠ []) :
      U w = Real.log (S w / P w) + Real.log D := by
    simp [U, suppressionEnergy, hw]
  have hsub (u v : List (Fin b)) : U (u ++ v) ≤ U u + U v := by
    by_cases hu : u = []
    · simp [hu, hnil]
    by_cases hv : v = []
    · simp [hv, hnil]
    have huv : u ++ v ≠ [] := by simp [hu]
    rw [hval _ huv, hval _ hu, hval _ hv]
    have hratio : S (u ++ v) / P (u ++ v) ≤ (S u / P u) * (S v / P v) * D := by
      have h := div_le_div_of_nonneg_left (mul_nonneg (hs u).le (hs v).le)
        (div_pos (mul_pos (hP u) (hP v)) hDpos) (hSuper u v)
      have heq : S u * S v / (P u * P v / D) = S u / P u * (S v / P v) * D := by
        field_simp [(hP u).ne', (hP v).ne', hDpos.ne']
      rw [← heq]
      exact (div_le_div_of_nonneg_right (hSub u v) (hP _).le).trans h
    have hlog := Real.log_le_log (div_pos (hs _) (hP _)) hratio
    have hpos (w : List (Fin b)) : 0 < S w / P w := div_pos (hs w) (hP w)
    rw [Real.log_mul (mul_pos (hpos u) (hpos v)).ne' hDpos.ne',
      Real.log_mul (hpos u).ne' (hpos v).ne'] at hlog
    linarith
  refine ⟨hnil, hsub, ?_⟩
  let B : ℝ := ∑ a : Fin b, |U [a]|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu (w : List (Fin b)) : U w ≤ B * w.length := by
    induction w with
    | nil => simp [hnil]
    | cons a w ih =>
        have hsingle : U [a] ≤ B := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun a : Fin b => |U [a]|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
        simpa only [List.singleton_append, List.length_cons, Nat.cast_add, Nat.cast_one,
          mul_add, mul_one, add_comm] using (hsub [a] w).trans (add_le_add hsingle ih)
  have hl (w : List (Fin b)) : Real.log ρ * w.length ≤ U w := by
    by_cases hw : w = []
    · simp [hw, hnil]
    rw [hval _ hw]
    have hratio : ρ ^ w.length ≤ S w / P w := by
      apply (le_div_iff₀ (hP w)).2
      exact (mul_le_of_le_one_right (pow_nonneg hρ.le _) (hP1 w)).trans (hS w)
    have hlog := Real.log_le_log (pow_pos hρ w.length) hratio
    rw [Real.log_pow, mul_comm] at hlog
    linarith [Real.log_nonneg hD]
  refine ⟨B + |Real.log ρ|, fun w => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := mul_le_mul_of_nonneg_right (neg_abs_le (Real.log ρ)) (Nat.cast_nonneg w.length)
    nlinarith [hl w, mul_nonneg hB (Nat.cast_nonneg w.length)]
  · exact (hu w).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg _))

/-- Genericity gives convergence of sliding averages of any fixed-length word function. -/
theorem generic_windowAverage_tendsto {b : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hx : CylinderGeneric μ x) (k : ℕ) (U : List (Fin b) → ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, U (prefixList (tapeShift i x) k)) / n) atTop
      (𝓝 (∑ w : Fin k → Fin b, cylinderProbability μ (List.ofFn w) * U (List.ofFn w))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin b))
    (fun w _ => (hx (List.ofFn w)).mul_const (U (List.ofFn w)))
  convert h using 1
  funext n
  rw [show (∑ i ∈ Finset.range n, U (prefixList (tapeShift i x) k)) = _ from
    windowSum_eq_blockCounts x k n U]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- On a generic tape, the cylinder weights at each fixed length sum to one. -/
theorem cylinderProbability_sum_of_generic {b : ℕ} {μ : Measure (ℕ → Fin b)}
    {x : ℕ → Fin b} (hx : CylinderGeneric μ x) (k : ℕ) :
    (∑ w : Fin k → Fin b, cylinderProbability μ (List.ofFn w)) = 1 := by
  have h := generic_windowAverage_tendsto hx k (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hc : (fun n : ℕ => (n : ℝ) / n) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_self (by exact_mod_cast (show n ≠ 0 by omega))
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' hc.symm)

/-- A strictly negative mean at a single positive window length bounds
the long-prefix energy at every sufficiently large time. -/
theorem prefixEnergy_eventually_le {b : ℕ} {μ : Measure (ℕ → Fin b)}
    {x : ℕ → Fin b} (hx : CylinderGeneric μ x) (U : List (Fin b) → ℝ)
    (hU : IsWordEnergy U) {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    (hmean : (∑ w : Fin k → Fin b, cylinderProbability μ (List.ofFn w) * U (List.ofFn w)) ≤
      -c * k / 4) :
    ∀ᶠ n : ℕ in atTop, U (prefixList x n) ≤ -c * n / 8 := by
  obtain ⟨B, hB⟩ := hU.2.2
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hCb (w : List (Fin b)) : |U w| ≤ C * (w.length : ℝ) :=
    (hB w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hck : 0 < c * (k : ℝ) := mul_pos hc hkR
  have havg : ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, U (prefixList (tapeShift i x) k)) / n < -3 * c * k / 16 :=
    (generic_windowAverage_tendsto hx k U).eventually
      (gt_mem_nhds (hmean.trans_lt (by linarith only [hck])))
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * C * (k : ℝ) * k / (c * k / 16))
  filter_upwards [havg, eventually_ge_atTop (max N k)] with n hAvg hn
  have hnk : k ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (hk.trans_le hnk)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N k).trans hn
  have hsmall : 3 * C * (k : ℝ) * k ≤ (c * k / 16) * n := by
    rw [mul_comm (c * (k : ℝ) / 16)]
    exact (div_le_iff₀ (by linarith only [hck])).mp (hN.trans hnN)
  have hslide := slidingWordEnergy_bound U hU C hC hCb x n k hnk
  have havg' := (div_lt_iff₀ hnR).mp hAvg
  change (k : ℝ) * U (prefixList x n) ≤
    (∑ i ∈ Finset.range n, U (prefixList (tapeShift i x) k)) + 3 * C * k * k at hslide
  apply le_of_mul_le_mul_left _ hkR
  linarith only [hslide, hsmall, havg']

end

end Agafonov.Algthermo.StorageGibbs
