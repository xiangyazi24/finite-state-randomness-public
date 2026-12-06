module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Product weights and binary resampling

The displacement tests of the adaptive three-head separation (§5)
average over the fair sign of designated excursions. A coordinate
permutation on a letter paired with its auxiliary bit transfers the
weighted finite-word law when it preserves the letter weights.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators ENNReal

/-- The sum of word weights is the corresponding power of the
single-letter sum, including the empty word. -/
theorem finiteWordWeights_tsum {A : Type*} (f : A → ℝ≥0∞) (n : ℕ) :
    (∑' w : Fin n → A, ∏ i, f (w i)) = (∑' a, f a)^n := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).tsum_eq
      (fun w => ∏ i, f (w i)),tsum_prod']
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

private def wordPairEquiv {A B : Type*} (n : ℕ) :
    (Fin n → A) × (Fin n → B) ≃ (Fin n → A × B) where
  toFun p := fun i => (p.1 i,p.2 i)
  invFun w := (fun i => (w i).1,fun i => (w i).2)
  left_inv := by rintro ⟨u,v⟩; rfl
  right_inv w := funext (fun _ => Prod.eta _)

private def wordLetterEquiv {A : Type*} (e : A ≃ A) (n : ℕ) :
    (Fin n → A) ≃ (Fin n → A) where
  toFun w := e ∘ w
  invFun w := e.symm ∘ w
  left_inv w := funext (fun i => e.symm_apply_apply (w i))
  right_inv w := funext (fun i => e.apply_symm_apply (w i))

/-- A weight-preserving permutation of one letter and a fair bit
may be applied independently at each coordinate. Averaging a test
of the resulting first component gives its original weighted sum. -/
theorem finiteWordWeights_resample {A : Type*} (f : A → ℝ≥0∞)
    (e : A × Fin 2 ≃ A × Fin 2) (he : ∀ p, f (e p).1 = f p.1)
    (n : ℕ) (test : (Fin n → A) → ℝ≥0∞) :
    (∑' w : Fin n → A, (∏ i, f (w i))*
      ((∑ b : Fin n → Fin 2, test (fun i => (e (w i,b i)).1))*((2 : ℝ≥0∞)⁻¹)^n)) =
      ∑' w : Fin n → A, (∏ i, f (w i))*test w := by
  let M (w : Fin n → A × Fin 2) := (∏ i, f (w i).1) *
    test (fun i => (w i).1) * ((2 : ℝ≥0∞)⁻¹)^n
  let P := wordPairEquiv (A := A) (B := Fin 2) n
  have hswap : (∑' p, M (wordLetterEquiv e n (P p))) = ∑' p, M (P p) :=
    ((P.trans (wordLetterEquiv e n)).tsum_eq M).trans (P.tsum_eq M).symm
  have hcancel : (Fintype.card (Fin n → Fin 2) : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^n = 1 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_two,
      ← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
  change (∑' p : (Fin n → A) × (Fin n → Fin 2), M (wordLetterEquiv e n (P p))) =
    ∑' p : (Fin n → A) × (Fin n → Fin 2), M (P p) at hswap
  rw [tsum_prod',tsum_prod'] at hswap
  calc
    _ = ∑' a : Fin n → A, ∑' b : Fin n → Fin 2, M (wordLetterEquiv e n (P (a,b))) := by
      apply tsum_congr
      intro a
      simp only [tsum_fintype,M,wordLetterEquiv,wordPairEquiv,P,Equiv.coe_fn_mk,Function.comp_apply,he]
      rw [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]
    _ = ∑' a : Fin n → A, ∑' b : Fin n → Fin 2, M (P (a,b)) := hswap
    _ = _ := by
      apply tsum_congr
      intro a
      simp only [tsum_fintype,M,wordPairEquiv,P,Equiv.coe_fn_mk,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [show (Fintype.card (Fin n → Fin 2) : ℝ≥0∞) *
          ((∏ i, f (a i))*test a*((2 : ℝ≥0∞)⁻¹)^n) =
          ((∏ i, f (a i))*test a) *
            ((Fintype.card (Fin n → Fin 2) : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^n) by ac_rfl,hcancel,mul_one]

end Agafonov.Algthermo.Heads
