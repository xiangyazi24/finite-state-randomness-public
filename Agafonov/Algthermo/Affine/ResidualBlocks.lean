module
public import Agafonov.Algthermo.AffineMomentEstimates
@[expose] public section

/-!
# Residuals on a finite past-context sample

A small adjacent variance drop bounds every phase-truncated product
whose lower factors are known in the finer context. The same residual
has positive indicator correlation on the retained block. This is the
finite least-squares estimate in note 35, §§3.4.3–3.4.5.
-/

namespace Agafonov.Algthermo.Affine

open Agafonov.Algthermo
open scoped Classical

noncomputable section

/-- A uniform lower bound on the upper limiting normalized variance of
a mask indicator across all affine-past contexts. -/
def PastVarianceLowerBound {B : Type*} (z : ℕ → B) (P : B → Prop) (κ : ℝ) : Prop := by
  classical
  exact ∀ D : PastContext, κ ≤ Filter.limsup (fun N =>
    empiricalFiberSquaredError (Finset.Icc 1 N) (fun t => if P (z t) then 1 else 0)
      (D.observe z N) / (N : ℝ)) Filter.atTop

/-- A coarse context which is constant on fine fibers has a projection
from fine labels on the sample. An empty fine fiber is assigned the
coarse label at zero. -/
theorem exists_context_projection {C D : Type*} (I : Finset ℕ)
    (c : ℕ → C) (d : ℕ → D) (h : ∀ s ∈ I, ∀ t ∈ I, d s = d t → c s = c t) :
    ∃ f : D → C, ∀ t ∈ I, f (d t) = c t := by
  classical
  let f := fun x : D =>
    if hx : ∃ t ∈ I, d t = x then c (Classical.choose hx) else c 0
  refine ⟨f, ?_⟩
  intro t ht
  have hx : ∃ s ∈ I, d s = d t := ⟨t, ht, rfl⟩
  have H := Classical.choose_spec hx
  simpa only [f, dite_eq_left hx] using h _ H.1 t ht H.2

/-- The coarse residual correlates with a binary observable on its
retained phase block. The early sample costs at most one quarter per point. -/
theorem block_residual_correlation {D : Type*} (I : Finset ℕ)
    (Q : ℕ → Prop) (c : ℕ → D) (early : D → Prop) (κ : ℝ)
    (hκ : 3 * κ * (I.card : ℝ) / 4 ≤
      empiricalFiberSquaredError I (fun t => if Q t then 1 else 0) c)
    (hearly : ((I.filter (fun t => early (c t))).card : ℝ) ≤ κ * I.card) :
    κ * I.card / 2 ≤
      ∑ t ∈ I.filter (fun t => ¬ early (c t)),
        ((if Q t then (1 : ℝ) else 0) -
          empiricalFiberMean I (fun s => if Q s then 1 else 0) c (c t)) *
          (if Q t then 1 else 0) := by
  classical
  have H := empiricalCentered_late_correlation I Q c early
  linarith

/-- A bounded test constant on the finer context except on E has
residual sum at most twice |E| plus the contribution of the variance drop. -/
theorem block_residual_test_bound {C D : Type*} (I E : Finset ℕ)
    (v : ℕ → ℝ) (c : ℕ → C) (d : ℕ → D) (u : ℕ → ℝ)
    (hm : ∀ s ∈ I, ∀ t ∈ I, d s = d t → c s = c t)
    (hv : ∀ t ∈ I, 0 ≤ v t ∧ v t ≤ 1)
    (hu : ∀ t ∈ I, |u t| ≤ 1)
    (hE : E ⊆ I)
    (hclean : ∀ s ∈ I, s ∉ E → ∀ t ∈ I, t ∉ E → d s = d t → u s = u t) :
    |∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * u t| ≤
      2 * (E.card : ℝ) + Real.sqrt ((I.card : ℝ) *
        (empiricalFiberSquaredError I v c - empiricalFiberSquaredError I v d)) := by
  classical
  obtain ⟨f, hf⟩ := exists_context_projection I c d hm
  let g := fun x : D =>
    if hx : ∃ t, t ∈ I ∧ t ∉ E ∧ d t = x then u (Classical.choose hx) else 0
  have hg (x : D) : |g x| ≤ 1 := by
    unfold g
    split
    · rename_i hx
      exact hu _ (Classical.choose_spec hx).1
    · norm_num
  have hagree (t : ℕ) (ht : t ∈ I) (htE : t ∉ E) : u t = g (d t) := by
    have hx : ∃ s, s ∈ I ∧ s ∉ E ∧ d s = d t := ⟨t, ht, htE, rfl⟩
    obtain ⟨hs, hsE, hst⟩ := Classical.choose_spec hx
    simpa only [g, dite_eq_left hx] using (hclean _ hs hsE _ ht htE hst).symm
  let a := fun t => v t - empiricalFiberMean I v d (d t)
  let b := fun t => empiricalFiberMean I v d (d t) - empiricalFiberMean I v c (c t)
  have hzero : (∑ t ∈ I, a t * g (d t)) = 0 :=
    empiricalCentered_weighted_sum I v d g
  have hsplit :
      (∑ t ∈ I, (v t - empiricalFiberMean I v c (c t)) * u t) =
        (∑ t ∈ I, a t * (u t - g (d t))) + ∑ t ∈ I, b t * u t := by
    calc
      _ = ∑ t ∈ I, (a t * (u t - g (d t)) + b t * u t + a t * g (d t)) := by
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [a, b]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzero, add_zero]
  have herr : |∑ t ∈ I, a t * (u t - g (d t))| ≤ 2 * (E.card : ℝ) := by
    calc
      _ ≤ ∑ t ∈ I, |a t * (u t - g (d t))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ I, if t ∈ E then (2 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro t ht
        by_cases htE : t ∈ E
        · rw [ite_eq_left htE, abs_mul]
          have hdiff := (abs_sub _ _).trans (add_le_add (hu t ht) (hg (d t)))
          calc
            _ ≤ 1 * (1 + 1) := mul_le_mul
              (empiricalCentered_abs_le I v d hv t ht) hdiff (abs_nonneg _) zero_le_one
            _ = _ := by norm_num
        · rw [ite_eq_right htE, hagree t ht htE, sub_self, mul_zero, abs_zero]
      _ = _ := by
        have heq : I.filter (fun t => t ∈ E) = E := by
          ext t
          exact Finset.mem_filter.trans ⟨And.right, fun ht => ⟨hE ht, ht⟩⟩
        rw [← Finset.sum_filter, heq]
        simp [nsmul_eq_mul, mul_comm]
  rw [hsplit]
  exact (abs_add_le _ _).trans
    (add_le_add herr (empiricalMean_refinement_test_bound I v c d f hf u hu))

end

end Agafonov.Algthermo.Affine
