module
public import Agafonov.Algthermo.KernelGroupProcess
@[expose] public section

/-!
# Finite marginals of parity groups

The parity source for the head-product sharpness theorem
(Selection-based multi-head Kamae–Weiss, §3.10.1) has fair cylinder
probabilities on every proper coordinate set. An unbiased group also has
fair cylinder probabilities on the full set.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

noncomputable section

private def groupIndicator {d : ℕ} (S : Finset (Fin d))
    (v w : Fin d → Fin 2) : ℝ := if ∀ i ∈ S, w i = v i then 1 else 0

private theorem groupIndicator_product {d : ℕ} (S : Finset (Fin d)) (v w : Fin d → Fin 2) :
    groupIndicator S v w = ∏ i : Fin d, if i ∈ S ∧ w i ≠ v i then 0 else 1 := by
  classical
  by_cases he : ∀ i ∈ S, w i = v i
  · rw [groupIndicator, ite_eq_left he]
    symm
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ S
    · simp [hi, he i hi]
    · simp [hi]
  · rw [groupIndicator, ite_eq_right he]
    push Not at he
    obtain ⟨i, hi, hne⟩ := he
    have hi0 : (if i ∈ S ∧ w i ≠ v i then (0 : ℝ) else 1) = 0 := ite_eq_left ⟨hi,hne⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi0).symm

private theorem uniformGroup_mass {d : ℕ} (S : Finset (Fin d)) (v : Fin d → Fin 2) :
    (∑ w : Fin d → Fin 2, ((2 : ℝ)^d)⁻¹ * groupIndicator S v w) =
      ((2 : ℝ)⁻¹)^S.card := by
  classical
  let f (i : Fin d) (a : Fin 2) : ℝ := (2 : ℝ)⁻¹ * if i ∈ S ∧ a ≠ v i then 0 else 1
  have hlocal (i : Fin d) : (∑ a, f i a) = if i ∈ S then (2 : ℝ)⁻¹ else 1 := by
    rw [Fin.sum_univ_two]
    by_cases hi : i ∈ S
    · generalize h : v i = b
      fin_cases b <;> norm_num [f, hi, h]
    · norm_num [f, hi]
  calc
    _ = ∑ w : Fin d → Fin 2, ∏ i : Fin d, f i (w i) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [groupIndicator_product]
      simp only [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, inv_pow]
    _ = ∏ i : Fin d, ∑ a : Fin 2, f i a := (Fintype.prod_sum f).symm
    _ = ∏ i : Fin d, if i ∈ S then (2 : ℝ)⁻¹ else 1 := by simp only [hlocal]
    _ = ((2 : ℝ)⁻¹)^S.card := by
      rw [← Finset.prod_filter]
      simp

/-- A cylinder has exactly its fair mass when some coordinate is omitted,
or when the bias parameter is zero. -/
theorem parityGroup_cylinder_uniform {d : ℕ} (hd : 0 < d) (a : ℝ) (ha : |a| ≤ 1)
    (S : Finset (Fin d)) (v : Fin d → Fin 2)
    (hfair : a = 0 ∨ ∃ j : Fin d, j ∉ S) :
    (biasedParityGroupPMF hd a ha).toMeasure {w | ∀ i ∈ S, w i = v i} =
      ((2 : ℝ≥0∞)⁻¹)^S.card := by
  classical
  let keep := Finset.univ.filter fun w : Fin d → Fin 2 => ∀ i ∈ S, w i = v i
  have hset : (keep : Set (Fin d → Fin 2)) = {w | ∀ i ∈ S, w i = v i} := by
    ext w
    simp [keep]
  have hmass : (∑ w : Fin d → Fin 2, biasedParityGroupMass a w * groupIndicator S v w) =
      ((2 : ℝ)⁻¹)^S.card := by
    rcases hfair with he | ⟨j,hj⟩
    · simpa [he, biasedParityGroupMass] using uniformGroup_mass S v
    · exact (biasedParityGroupMass_properMarginal a S j hj v).trans (uniformGroup_mass S v)
  rw [← hset, (biasedParityGroupPMF hd a ha).toMeasure_apply_finset]
  simp only [biasedParityGroupPMF_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => biasedParityGroupMass_nonneg a ha w)]
  have hsum : (∑ w ∈ keep, biasedParityGroupMass a w) =
      ∑ w : Fin d → Fin 2, biasedParityGroupMass a w * groupIndicator S v w := by
    unfold keep
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : ∀ i ∈ S, w i = v i <;> simp [groupIndicator, hw]
  rw [hsum, hmass, ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  have he : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [he]

end
end Agafonov.Algthermo.Heads
