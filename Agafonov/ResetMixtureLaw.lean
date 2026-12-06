module
public import Agafonov.BlockCapitalScore
@[expose] public section

namespace Agafonov
open scoped BigOperators Classical
noncomputable section
variable {b l M J : ℕ}

def resetMicroblock (w : Fin (M*l) → Fin b) (m : Fin M) : Fin l → Fin b :=
  fun t => w (finProdFinEquiv (m,t))

def resetBlockEquiv (b l M : ℕ) : (Fin (M*l) → Fin b) ≃ (Fin M → Fin l → Fin b) where
  toFun := resetMicroblock
  invFun v := fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv w := by
    funext i
    exact congrArg w (finProdFinEquiv.apply_symm_apply i)
  right_inv v := by funext m t; simp [resetMicroblock]

def resetMixtureMass
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b)))
    (w : Fin (M*l) → Fin b) : ℝ :=
  (∑ j : Fin J, ∏ m : Fin M,
    (β j).prob ((blockWordEquiv b l).symm (resetMicroblock w m))) / J

theorem resetMixtureMass_nonneg
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b)))
    (w : Fin (M*l) → Fin b) : 0 ≤ resetMixtureMass β w := by
  exact div_nonneg (Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun m _ =>
    (β j).nonneg _) (Nat.cast_nonneg _)

theorem reset_product_sum
    (β : LetterDistribution (Fintype.card (Fin l → Fin b))) :
    (∑ w : Fin (M*l) → Fin b, ∏ m : Fin M,
      β.prob ((blockWordEquiv b l).symm (resetMicroblock w m))) = 1 := by
  change (∑ w, ∏ m : Fin M, β.prob ((blockWordEquiv b l).symm
    (resetBlockEquiv b l M w m))) = 1
  rw [(resetBlockEquiv b l M).sum_comp
    (fun v => ∏ m : Fin M, β.prob ((blockWordEquiv b l).symm (v m)))]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (v : Fin l → Fin b) => β.prob ((blockWordEquiv b l).symm v))]
  simp only [(blockWordEquiv b l).symm.sum_comp β.prob, β.sum_eq_one,
    Finset.prod_const_one]

theorem resetMixtureMass_sum
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J) :
    (∑ w : Fin (M*l) → Fin b, resetMixtureMass β w) = 1 := by
  unfold resetMixtureMass
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [reset_product_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt hJ))

def resetMixtureLaw
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J) :
    LetterDistribution (Fintype.card (Fin (M*l) → Fin b)) where
  prob i := resetMixtureMass β (blockWordEquiv b (M*l) i)
  nonneg i := resetMixtureMass_nonneg β _
  sum_eq_one := by
    rw [(blockWordEquiv b (M*l)).sum_comp (resetMixtureMass β)]
    exact resetMixtureMass_sum β hJ

theorem resetMixtureMass_component_le
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b)))
    (j : Fin J) (w : Fin (M*l) → Fin b) :
    (∏ m : Fin M, (β j).prob ((blockWordEquiv b l).symm (resetMicroblock w m))) / J ≤
      resetMixtureMass β w := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.single_le_sum (f := fun i => ∏ m : Fin M,
    (β i).prob ((blockWordEquiv b l).symm (resetMicroblock w m)))
    (fun i _ => Finset.prod_nonneg fun m _ => (β i).nonneg _)
    (Finset.mem_univ j)

theorem resetMixtureLaw_fullSupport
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport) : (resetMixtureLaw (M := M) β hJ).FullSupport := by
  intro i
  apply lt_of_lt_of_le _ (resetMixtureMass_component_le β ⟨0,hJ⟩ _)
  exact div_pos (Finset.prod_pos fun m _ => hβ _ _) (by exact_mod_cast hJ)

theorem resetMixtureLaw_rational
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hr : ∀ j i, ∃ q : ℚ, (q : ℝ) = (β j).prob i) :
    ∀ i, ∃ q : ℚ, (q : ℝ) = (resetMixtureLaw (M := M) β hJ).prob i := by
  choose q hq using hr
  intro i
  refine ⟨(∑ j : Fin J, ∏ m : Fin M, q j ((blockWordEquiv b l).symm
    (resetMicroblock (blockWordEquiv b (M*l) i) m))) / J, ?_⟩
  simp [resetMixtureLaw, resetMixtureMass, hq]

/-- The reset mixture is realized by the existing finite-state prefix gambler,
with strictly positive rational wagers on the original alphabet. -/
theorem resetMixtureGambler_positive_rational
    (α : LetterDistribution b) (hα : α.FullSupport) (hl : 0 < l) (hM : 0 < M)
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport)
    (hr : ∀ j i, ∃ q : ℚ, (q : ℝ) = (β j).prob i) :
    let G := blockLawGambler α hα (Nat.mul_pos hM hl) (resetMixtureLaw β hJ)
      (resetMixtureLaw_fullSupport β hJ hβ)
    G.Positive ∧ G.RationalWagers := by
  exact ⟨blockLawGambler_positive _ _ _ _ _,
    blockLawGambler_rational _ _ _ _ _ (resetMixtureLaw_rational β hJ hr)⟩

end
end Agafonov
