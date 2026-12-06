module
public import Agafonov.Algthermo.Heads.FiniteWalkDrift
public import Agafonov.MatrixNormality.WordProbBasics
@[expose] public section

/-!
# Uniform physical-time count concentration in a free class

A bounded Poisson potential turns the centered walk reward
into a martingale. The resulting finite-horizon concentration
gives the common clock range for the adaptive selection
argument in *Selection-based multi-head Kamae–Weiss* (§3.14).
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators Classical

noncomputable section

/-- Sum the state reward before each letter of a finite walk. -/
def freeWalkReward {A Q : Type*} (step : Q → A → Q) (r : Q → ℝ) : Q → List A → ℝ
  | _, [] => 0
  | s, a::w => r s+freeWalkReward step r (step s a) w

private theorem freeWalkReward_snoc {A Q : Type*} (step : Q → A → Q) (r : Q → ℝ)
    (s : Q) (w : List A) (a : A) :
    freeWalkReward step r s (w++[a]) = freeWalkReward step r s w+r (w.foldl step s) := by
  induction w generalizing s with
  | nil => simp [freeWalkReward]
  | cons a w ih => simp only [List.cons_append,freeWalkReward,List.foldl_cons,ih,add_assoc]

/-- Uniform tail at any physical horizon from any entering
state in the same irreducible free graph. The sign parameter
allows the same bound on either side of the common drift. -/
theorem freeWalkReward_azuma {Q : Type} [Fintype Q] {b : ℕ} (hb : 0 < b)
    (step : Q → Fin b → Q) (reach : ∀ s t, ∃ w : List (Fin b), w.foldl step s = t)
    (r : Q → ℝ) (hr : ∀ s, 0 ≤ r s) (t : Q) (ht : 0 < r t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M B : ℝ, 0 ≤ M ∧ 0 < B ∧
      ∀ s : Q, ∀ n : ℕ, 0 < n → ∀ τ σ : ℝ, 0 < τ → |σ| ≤ 1 →
        Agafonov.wordProb n (fun w => τ+2*M < σ*(freeWalkReward step r s (List.ofFn w)-δ*n)) ≤
          Real.exp (-τ^2/(2*(n : ℝ)*B^2)) := by
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨δ,hδ,h,he⟩ := freeWalk_exists_positive_drift step reach r hr t ht
  let M := ∑ s : Q, |h s|
  let A := ∑ s : Q, |r s|
  let B := 1+A+|δ|+2*M
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB : 0 < B := by unfold B; positivity
  have hh (s : Q) : |h s| ≤ M := Finset.single_le_sum (f := fun t => |h t|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hr₁ (s : Q) : |r s| ≤ A := Finset.single_le_sum (f := fun t => |r t|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  refine ⟨δ,hδ,M,B,hM,hB,?_⟩
  intro s n hn τ σ hτ hσ
  let D (w : List (Fin b)) := σ*(freeWalkReward step r s w-δ*w.length+h (w.foldl step s)-h s)
  let inc (q : Q) (a : Fin b) := r q-δ+h (step q a)-h q
  have hmean (q : Q) : ∑ a : Fin b, inc q a = 0 := by
    have hbr : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    have H := he q
    rw [Fintype.card_fin] at H
    have H' : (δ+h q-r q)*(b : ℝ) = ∑ a, h (step q a) := by
      apply (eq_div_iff hbr.ne').mp
      linarith only [H]
    unfold inc
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [H']
  have hsnoc (w : List (Fin b)) (a : Fin b) : D (w++[a]) = D w+σ*inc (w.foldl step s) a := by
    unfold D inc
    simp only [freeWalkReward_snoc,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    ring
  have hD : Agafonov.IsWordSupermartingale D := by
    intro w
    simp_rw [hsnoc]
    rw [Finset.sum_add_distrib]
    have he : (∑ a : Fin b, σ * inc (w.foldl step s) a) = 0 := by
      rw [← Finset.mul_sum,hmean,mul_zero]
    rw [he,add_zero]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]
  have hinc (w : List (Fin b)) (a : Fin b) : |D (w++[a])-D w| ≤ B := by
    rw [hsnoc,add_sub_cancel_left,abs_mul]
    refine (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans ?_
    rw [one_mul]
    let q := w.foldl step s
    have H₀ := (abs_sub (r q) δ).trans (add_le_add (hr₁ q) le_rfl)
    have H₁ := (abs_add_le (r q-δ) (h (step q a))).trans (add_le_add H₀ (hh (step q a)))
    have H₂ := (abs_sub (r q-δ+h (step q a)) (h q)).trans (add_le_add H₁ (hh q))
    unfold B
    exact H₂.trans (by linarith)
  have htail := Agafonov.wordSupermartingale_azuma hb D hD (fun _ => B) (fun _ => hB) hinc n hn τ hτ
  refine (Agafonov.wordProb_mono hb ?_).trans (htail.trans_eq ?_)
  · intro w hw
    let q := (List.ofFn w).foldl step s
    have H := (abs_sub (h q) (h s)).trans (add_le_add (hh q) (hh s))
    have H' : |σ*(h q-h s)| ≤ 2*M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hσ (abs_nonneg _)).trans (by rw [one_mul,two_mul]; exact H)
    have H₀ : D [] = 0 := by simp [D,freeWalkReward]
    rw [H₀,sub_zero]
    change τ < σ*(freeWalkReward step r s (List.ofFn w)-δ*(List.ofFn w).length+h q-h s)
    rw [List.length_ofFn]
    linarith only [hw,(abs_le.mp H').1]
  · congr 2
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring

end
end Agafonov.Algthermo.Heads
