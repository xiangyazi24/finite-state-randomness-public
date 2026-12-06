module
public import Agafonov.Algthermo.Heads.PairingWalk
public import Agafonov.Algthermo.Heads.PairingDisplacementMoment
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
@[expose] public section

/-!
# The one-excursion law of the pairing walk

The two equal flags give two zero-displacement outcomes. Each sign
of nonzero displacement has the same geometric weight. Retaining
the individual excursion outcomes also identifies independent
single-step signs on the excursions of displacement one in magnitude.
-/

namespace Agafonov.Algthermo.Heads

open scoped BigOperators ENNReal

private def pairingExcursionEquiv : Fin 2 ⊕ (ℕ ⊕ ℕ) ≃ PairingExcursion where
  toFun := Sum.elim PairingExcursion.equal (Sum.elim PairingExcursion.first PairingExcursion.second)
  invFun
    | .equal a => .inl a
    | .first n => .inr (.inl n)
    | .second n => .inr (.inr n)
  left_inv := by rintro (a | n | n) <;> rfl
  right_inv := by intro e; cases e <;> rfl

/-- There are only countably many excursion words. -/
instance : Countable PairingExcursion := pairingExcursionEquiv.surjective.countable

/-- The cylinder weight paid at the two flag streams by one excursion. -/
noncomputable def pairingExcursionWeight (e : PairingExcursion) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)⁻¹)^(e.firstFlags.length+e.secondFlags.length)

private theorem pairingExcursionWeight_equal (a : Fin 2) :
    pairingExcursionWeight (.equal a) = ((2 : ℝ≥0∞)⁻¹)^2 := rfl

private theorem pairingExcursionWeight_first (n : ℕ) :
    pairingExcursionWeight (.first n) = ((2 : ℝ≥0∞)⁻¹)^(n+3) := by
  simp only [pairingExcursionWeight,PairingExcursion.firstFlags,PairingExcursion.secondFlags,
    List.length_append,List.length_replicate,List.length_singleton]

private theorem pairingExcursionWeight_second (n : ℕ) :
    pairingExcursionWeight (.second n) = ((2 : ℝ≥0∞)⁻¹)^(n+3) := by
  simp only [pairingExcursionWeight,PairingExcursion.firstFlags,PairingExcursion.secondFlags,
    List.length_append,List.length_replicate,List.length_singleton]
  congr 1
  omega

/-- The two excursions of unit signed displacement each have mass one eighth. -/
theorem pairingExcursionWeight_unit :
    pairingExcursionWeight (.first 0) = ((2 : ℝ≥0∞)⁻¹)^3 ∧
    pairingExcursionWeight (.second 0) = ((2 : ℝ≥0∞)⁻¹)^3 :=
  ⟨pairingExcursionWeight_first 0,pairingExcursionWeight_second 0⟩

/-- Summation over excursions splits into equal flags and the two possible run signs. -/
theorem pairingExcursion_tsum (f : PairingExcursion → ℝ≥0∞) :
    (∑' e, f e) = (∑ a : Fin 2, f (.equal a)) +
      ((∑' n : ℕ, f (.first n))+(∑' n : ℕ, f (.second n))) := by
  rw [← pairingExcursionEquiv.tsum_eq f]
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  change (∑' a : Fin 2, f (.equal a)) +
    (∑' v : ℕ ⊕ ℕ, f (Sum.elim PairingExcursion.first PairingExcursion.second v)) = _
  rw [tsum_fintype,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  rfl

private theorem pairingExcursionMoment_branch (t : ℝ) (ht : t ≤ 1/4) :
    (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹)^(n+3)*ENNReal.ofReal (Real.exp (t*(n+1)))) =
      ENNReal.ofReal (1/4*(∑' n : ℕ,(Real.exp t/2)^(n+1))) := by
  let x := Real.exp t/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x < 1 := by
    have hc := (le_abs_self _).trans
      (Real.abs_exp_sub_one_sub_id_le (show |(1/4 : ℝ)| ≤ 1 by norm_num))
    have he : Real.exp t ≤ Real.exp (1/4) := Real.exp_le_exp.mpr ht
    dsimp [x]
    linarith only [hc,he]
  have hs : Summable (fun n : ℕ => x^(n+1)) := by
    simp_rw [pow_succ']
    have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hx]
    exact (summable_geometric_of_norm_lt_one hnorm).mul_left x
  have hmult : (∑' n : ℕ, (1/4 : ℝ)*x^(n+1)) = (1/4)*(∑' n : ℕ, x^(n+1)) := tsum_mul_left
  change _ = ENNReal.ofReal (1/4*(∑' n : ℕ, x^(n+1)))
  rw [← hmult,ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (pow_nonneg hx (n+1)))
      (hs.mul_left _)]
  apply tsum_congr
  intro n
  have hcast : ((2 : ℝ≥0∞)⁻¹)^(n+3) = ENNReal.ofReal (((2 : ℝ)⁻¹)^(n+3)) := by
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hcast,← ENNReal.ofReal_mul (by positivity),mul_comm t,
    show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by simp only [Nat.cast_add,Nat.cast_one],Real.exp_nat_mul]
  congr 1
  simp only [x,div_eq_mul_inv,mul_pow]
  rw [show n+3 = (n+1)+2 by omega,pow_add]
  norm_num
  ring

/-- By the geometric branch law, the exponential weight of one excursion
has the same moment as the symmetric displacement distribution. -/
theorem pairingExcursionWeight_moment (t : ℝ) (ht : |t| ≤ 1/4) :
    (∑' e, pairingExcursionWeight e*ENNReal.ofReal (Real.exp (t*(e.displacement : ℝ)))) =
      ENNReal.ofReal (pairingDisplacementMoment t) := by
  have hfirst (n : ℕ) : ((PairingExcursion.first n).displacement : ℝ) = -(n+1) := by
    simp [PairingExcursion.displacement,PairingExcursion.firstFlags,PairingExcursion.secondFlags]
  have hsecond (n : ℕ) : ((PairingExcursion.second n).displacement : ℝ) = n+1 := by
    simp [PairingExcursion.displacement,PairingExcursion.firstFlags,PairingExcursion.secondFlags]
  rw [pairingExcursion_tsum]
  simp_rw [pairingExcursionWeight_equal,pairingExcursionWeight_first,pairingExcursionWeight_second,
    hfirst,hsecond,mul_neg]
  simp_rw [← neg_mul]
  rw [pairingExcursionMoment_branch (-t) (by linarith only [(abs_le.mp ht).1]),
    pairingExcursionMoment_branch t (abs_le.mp ht).2]
  have hn (s : ℝ) : 0 ≤ (∑' n : ℕ, (Real.exp s/2)^(n+1)) :=
    tsum_nonneg (fun n => by positivity)
  simp only [PairingExcursion.displacement,PairingExcursion.firstFlags,PairingExcursion.secondFlags,
    List.length_singleton,sub_self,Int.cast_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold pairingDisplacementMoment
  rw [add_comm (∑' n : ℕ, (Real.exp t/2)^(n+1)),mul_add,
    ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2)
      (add_nonneg (mul_nonneg (by norm_num) (hn (-t))) (mul_nonneg (by norm_num) (hn t))),
    ENNReal.ofReal_add (mul_nonneg (by norm_num) (hn (-t))) (mul_nonneg (by norm_num) (hn t))]
  have hhalf : (2 : ℝ≥0∞)*2⁻¹^2 = 2⁻¹ := by
    rw [pow_two,← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
  norm_num [ENNReal.ofReal_div_of_pos,hhalf]

/-- The excursion weights have total mass one. -/
theorem pairingExcursionWeight_tsum : (∑' e, pairingExcursionWeight e) = 1 := by
  have h := pairingExcursionWeight_moment 0 (by norm_num)
  simp only [zero_mul,Real.exp_zero,ENNReal.ofReal_one,mul_one] at h
  rw [h]
  unfold pairingDisplacementMoment
  simp only [neg_zero,Real.exp_zero]
  have hs : (∑' n : ℕ, (1/2 : ℝ)^(n+1)) = 1 := by
    simp_rw [pow_succ',tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)]
    norm_num
  norm_num [hs]

end Agafonov.Algthermo.Heads
