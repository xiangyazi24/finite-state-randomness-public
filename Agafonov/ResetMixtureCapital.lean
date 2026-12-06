module
public import Agafonov.ResetMixtureLaw
@[expose] public section
namespace Agafonov
open scoped BigOperators Classical
noncomputable section
variable {b l M J : ℕ}

theorem wordMass_resetMicroblock (α : LetterDistribution b) (w : Fin (M*l) → Fin b) :
    α.wordMass (List.ofFn w) = ∏ m : Fin M, α.wordMass (List.ofFn (resetMicroblock w m)) := by
  simp only [LetterDistribution.wordMass_ofFn]
  rw [← Fintype.prod_prod_type (fun p : Fin M × Fin l => α.prob (resetMicroblock w p.1 p.2))]
  exact (finProdFinEquiv.prod_comp (fun i => α.prob (w i))).symm

theorem blockLawGambler_capital_microblocks (α : LetterDistribution b) (hα : α.FullSupport)
    (hl : 0 < l) (β : LetterDistribution (Fintype.card (Fin l → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (M : ℕ) :
    (blockLawGambler α hα hl β hβ).capital (blockPrefixStart hl) (prefixList x (M*l)) =
      (∏ m : Fin M, β.prob ((blockWordEquiv b l).symm
        (resetMicroblock (fun t : Fin (M*l) => x t) m))) /
      α.wordMass (prefixList x (M*l)) := by
  rw [blockLawGambler_capital_product, ← Fin.prod_univ_eq_prod_range]
  rw [Finset.prod_div_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro m _
    rw [show prefixList (fun j => x (↑m * l + j)) l =
      List.ofFn (resetMicroblock (fun t : Fin (M*l) => x t) m) by
        simp only [prefixList]
        congr 1; funext t; congr 1; change ↑m * l + ↑t = ↑t + l * ↑m; ac_rfl]
    exact β.blockPrefixMass_ofFn _
  · rw [show prefixList x (M*l) = List.ofFn (fun t : Fin (M*l) => x t) by rfl,
      wordMass_resetMicroblock]
    apply Finset.prod_congr rfl
    intro m _
    congr 1
    simp only [prefixList]
    congr 1; funext t; congr 1; change ↑m * l + ↑t = ↑t + l * ↑m; ac_rfl

theorem resetMixture_capital_one (α : LetterDistribution b) (hα : α.FullSupport)
    (hl : 0 < l) (hM : 0 < M)
    (β : Fin J → LetterDistribution (Fintype.card (Fin l → Fin b))) (hJ : 0 < J)
    (hβ : ∀ j, (β j).FullSupport) (j : Fin J) (x : ℕ → Fin b) :
    (blockLawGambler α hα hl (β j) (hβ j)).capital (blockPrefixStart hl)
        (prefixList x (M*l)) / J ≤
    (blockLawGambler α hα (Nat.mul_pos hM hl) (resetMixtureLaw β hJ)
      (resetMixtureLaw_fullSupport β hJ hβ)).capital (blockPrefixStart (Nat.mul_pos hM hl))
        (prefixList x (M*l)) := by
  rw [blockLawGambler_capital_microblocks,
    blockLawGambler_capital_block α hα (Nat.mul_pos hM hl) _ _ _ (prefix_length _ _)]
  rw [show prefixList x (M*l) = List.ofFn (fun t : Fin (M*l) => x t) by rfl,
    LetterDistribution.blockPrefixMass_ofFn]
  change (_ / _ / (J : ℝ)) ≤ resetMixtureMass β _ / _
  simp only [Equiv.apply_symm_apply]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (resetMixtureMass_component_le β j _)
    (α.wordMass_nonneg _)

end
end Agafonov
