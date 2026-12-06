module
public import Agafonov.FiniteKLSupport
public import Agafonov.BlockEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Finite-alphabet mutual information

For finite random variables, mutual information is the relative entropy of the
joint law with respect to the product of its marginals. This is the corrected
orientation of the identity in Huang–Lutz–Mayordomo–Stull, *Asymptotic
divergences and strong dichotomy*, Section II, Eq. (4), PDF p. 3, lines 351–359.
The proof permits zero-probability coordinates: the marginal identities imply
that the product of the marginals is positive wherever the joint law is positive.
-/

namespace Agafonov

open scoped BigOperators ENNReal

noncomputable section

/-- Reindex the finite product alphabet by a single finite type. -/
noncomputable def pairFinEquiv (b c : ℕ) :
    (Fin b × Fin c) ≃ Fin (Fintype.card (Fin b × Fin c)) :=
  Fintype.equivFin (Fin b × Fin c)

/-- The product of two finite probability laws, indexed by the reindexed product alphabet. -/
noncomputable def pairProductLaw {b c : ℕ}
    (α : LetterDistribution b) (β : LetterDistribution c) :
    LetterDistribution (Fintype.card (Fin b × Fin c)) where
  prob i :=
    α.prob ((pairFinEquiv b c).symm i).1 *
      β.prob ((pairFinEquiv b c).symm i).2
  nonneg i := mul_nonneg
    (α.nonneg ((pairFinEquiv b c).symm i).1)
    (β.nonneg ((pairFinEquiv b c).symm i).2)
  sum_eq_one := by
    classical
    rw [(pairFinEquiv b c).symm.sum_comp
      (fun p : Fin b × Fin c => α.prob p.1 * β.prob p.2)]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, β.sum_eq_one, mul_one, α.sum_eq_one]

private theorem pair_left_marginal_pos {b c : ℕ}
    (α : LetterDistribution b)
    (Γ : LetterDistribution (Fintype.card (Fin b × Fin c)))
    (hα : ∀ a : Fin b,
      α.prob a = ∑ d : Fin c, Γ.prob ((pairFinEquiv b c) (a, d)))
    (a : Fin b) (d : Fin c)
    (hp : 0 < Γ.prob ((pairFinEquiv b c) (a, d))) :
    0 < α.prob a := by
  rw [hα a]
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum
      (f := fun e : Fin c => Γ.prob ((pairFinEquiv b c) (a, e)))
      (s := Finset.univ)
      (fun e _ => Γ.nonneg ((pairFinEquiv b c) (a, e)))
      (Finset.mem_univ d))

private theorem pair_right_marginal_pos {b c : ℕ}
    (β : LetterDistribution c)
    (Γ : LetterDistribution (Fintype.card (Fin b × Fin c)))
    (hβ : ∀ d : Fin c,
      β.prob d = ∑ a : Fin b, Γ.prob ((pairFinEquiv b c) (a, d)))
    (a : Fin b) (d : Fin c)
    (hp : 0 < Γ.prob ((pairFinEquiv b c) (a, d))) :
    0 < β.prob d := by
  rw [hβ d]
  exact lt_of_lt_of_le hp
    (Finset.single_le_sum
      (f := fun e : Fin b => Γ.prob ((pairFinEquiv b c) (e, d)))
      (s := Finset.univ)
      (fun e _ => Γ.nonneg ((pairFinEquiv b c) (e, d)))
      (Finset.mem_univ a))

private theorem pair_product_positive_of_joint_positive {b c : ℕ}
    (α : LetterDistribution b) (β : LetterDistribution c)
    (Γ : LetterDistribution (Fintype.card (Fin b × Fin c)))
    (hα : ∀ a : Fin b,
      α.prob a = ∑ d : Fin c, Γ.prob ((pairFinEquiv b c) (a, d)))
    (hβ : ∀ d : Fin c,
      β.prob d = ∑ a : Fin b, Γ.prob ((pairFinEquiv b c) (a, d)))
    (p : Fin b × Fin c)
    (hp : 0 < Γ.prob ((pairFinEquiv b c) p)) :
    0 < (pairProductLaw α β).prob ((pairFinEquiv b c) p) := by
  rcases p with ⟨a, d⟩
  have ha : 0 < α.prob a := pair_left_marginal_pos α Γ hα a d hp
  have hd : 0 < β.prob d := pair_right_marginal_pos β Γ hβ a d hp
  simpa only [pairProductLaw, Equiv.symm_apply_apply] using mul_pos ha hd

private theorem pair_joint_log_sum_identity {b c : ℕ}
    (α : LetterDistribution b) (β : LetterDistribution c)
    (Γ : LetterDistribution (Fintype.card (Fin b × Fin c)))
    (hα : ∀ a : Fin b,
      α.prob a = ∑ d : Fin c, Γ.prob ((pairFinEquiv b c) (a, d)))
    (hβ : ∀ d : Fin c,
      β.prob d = ∑ a : Fin b, Γ.prob ((pairFinEquiv b c) (a, d))) :
    (∑ i : Fin (Fintype.card (Fin b × Fin c)),
      Γ.prob i * Real.log (Γ.prob i / (pairProductLaw α β).prob i)) =
      (∑ i : Fin (Fintype.card (Fin b × Fin c)),
        Γ.prob i * Real.log (Γ.prob i)) -
      (∑ a : Fin b, α.prob a * Real.log (α.prob a)) -
      (∑ d : Fin c, β.prob d * Real.log (β.prob d)) := by
  classical
  have hpoint (p : Fin b × Fin c) :
      Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p) /
            (α.prob p.1 * β.prob p.2)) =
        Γ.prob (pairFinEquiv b c p) *
            Real.log (Γ.prob (pairFinEquiv b c p)) -
          Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1) -
          Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2) := by
    by_cases hp0 : Γ.prob (pairFinEquiv b c p) = 0
    · simp [hp0]
    · have hp : 0 < Γ.prob (pairFinEquiv b c p) :=
        lt_of_le_of_ne (Γ.nonneg (pairFinEquiv b c p)) (Ne.symm hp0)
      have ha : 0 < α.prob p.1 :=
        pair_left_marginal_pos α Γ hα p.1 p.2 hp
      have hb : 0 < β.prob p.2 :=
        pair_right_marginal_pos β Γ hβ p.1 p.2 hp
      rw [Real.log_div hp0
          (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)),
        Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
      ring

  have hpair_reindex :
      (∑ i : Fin (Fintype.card (Fin b × Fin c)),
        Γ.prob i * Real.log (Γ.prob i / (pairProductLaw α β).prob i)) =
      ∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p) /
            (α.prob p.1 * β.prob p.2)) := by
    simpa only [pairProductLaw, Equiv.apply_symm_apply] using
      (pairFinEquiv b c).symm.sum_comp
        (fun p : Fin b × Fin c =>
          Γ.prob (pairFinEquiv b c p) *
            Real.log (Γ.prob (pairFinEquiv b c p) /
              (α.prob p.1 * β.prob p.2)))

  have hΓcross :
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p))) =
      ∑ i : Fin (Fintype.card (Fin b × Fin c)),
        Γ.prob i * Real.log (Γ.prob i) := by
    rw [(pairFinEquiv b c).sum_comp
      (fun i : Fin (Fintype.card (Fin b × Fin c)) =>
        Γ.prob i * Real.log (Γ.prob i))]

  have hαcross :
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1)) =
      ∑ a : Fin b, α.prob a * Real.log (α.prob a) := by
    calc
      _ = ∑ a : Fin b, ∑ d : Fin c,
          Γ.prob (pairFinEquiv b c (a, d)) * Real.log (α.prob a) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : Fin b,
          (∑ d : Fin c, Γ.prob (pairFinEquiv b c (a, d))) *
            Real.log (α.prob a) := by
        simp_rw [← Finset.sum_mul]
      _ = _ := by
        simp_rw [hα]

  have hβcross :
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2)) =
      ∑ d : Fin c, β.prob d * Real.log (β.prob d) := by
    calc
      _ = ∑ d : Fin c, ∑ a : Fin b,
          Γ.prob (pairFinEquiv b c (a, d)) * Real.log (β.prob d) := by
        rw [Fintype.sum_prod_type_right]
      _ = ∑ d : Fin c,
          (∑ a : Fin b, Γ.prob (pairFinEquiv b c (a, d))) *
            Real.log (β.prob d) := by
        simp_rw [← Finset.sum_mul]
      _ = _ := by
        simp_rw [hβ]

  have hpair :
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p) /
            (α.prob p.1 * β.prob p.2))) =
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p))) -
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1)) -
      (∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2)) := by
    calc
      _ = ∑ p : Fin b × Fin c,
          (Γ.prob (pairFinEquiv b c p) *
              Real.log (Γ.prob (pairFinEquiv b c p)) -
            Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1) -
            Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2)) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hpoint p
      _ = (∑ p : Fin b × Fin c,
            (Γ.prob (pairFinEquiv b c p) *
              Real.log (Γ.prob (pairFinEquiv b c p)) -
            Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1))) -
          (∑ p : Fin b × Fin c,
            Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2)) := by
        simp only [Finset.sum_sub_distrib]
      _ = _ := by
        simp only [Finset.sum_sub_distrib]

  calc
    _ = ∑ p : Fin b × Fin c,
        Γ.prob (pairFinEquiv b c p) *
          Real.log (Γ.prob (pairFinEquiv b c p) /
            (α.prob p.1 * β.prob p.2)) := hpair_reindex
    _ = (∑ p : Fin b × Fin c,
          Γ.prob (pairFinEquiv b c p) *
            Real.log (Γ.prob (pairFinEquiv b c p))) -
        (∑ p : Fin b × Fin c,
          Γ.prob (pairFinEquiv b c p) * Real.log (α.prob p.1)) -
        (∑ p : Fin b × Fin c,
          Γ.prob (pairFinEquiv b c p) * Real.log (β.prob p.2)) := hpair
    _ = _ := by
      rw [hΓcross, hαcross, hβcross]

/-- The joint-to-product relative entropy is the mutual information:
the sum of the marginal entropies minus the joint entropy. This is the
zero-safe finite-alphabet form of the corrected identity in ADSD, Section II,
Eq. (4), PDF p. 3, lines 351–359. -/
theorem klBits_joint_eq_entropy_identity {b c : ℕ}
    (α : LetterDistribution b) (β : LetterDistribution c)
    (Γ : LetterDistribution (Fintype.card (Fin b × Fin c)))
    (hα : ∀ a : Fin b,
      α.prob a = ∑ d : Fin c, Γ.prob ((pairFinEquiv b c) (a, d)))
    (hβ : ∀ d : Fin c,
      β.prob d = ∑ a : Fin b, Γ.prob ((pairFinEquiv b c) (a, d))) :
    Γ.klBits (pairProductLaw α β) =
      ENNReal.ofReal
        (α.entropyBits + β.entropyBits - Γ.entropyBits) := by
  classical
  have hnot :
      ¬ ∃ i : Fin (Fintype.card (Fin b × Fin c)),
        0 < Γ.prob i ∧ (pairProductLaw α β).prob i = 0 := by
    rintro ⟨i, hi, hzero⟩
    let p : Fin b × Fin c := (pairFinEquiv b c).symm i
    have hp : 0 < Γ.prob (pairFinEquiv b c p) := by
      simpa [p] using hi
    have hq : 0 < (pairProductLaw α β).prob (pairFinEquiv b c p) :=
      pair_product_positive_of_joint_positive α β Γ hα hβ p hp
    have hzero' : (pairProductLaw α β).prob (pairFinEquiv b c p) = 0 := by
      simpa [p] using hzero
    exact (ne_of_gt hq) hzero'

  have hfinite : Γ.klBits (pairProductLaw α β) ≠ ∞ := by
    intro htop
    exact hnot
      ((LetterDistribution.klBits_eq_top_iff Γ (pairProductLaw α β)).mp htop)

  have hreal := LetterDistribution.klBits_finite_value
    Γ (pairProductLaw α β) hfinite
  rw [← ENNReal.ofReal_toReal hfinite, hreal]
  congr 1
  rw [pair_joint_log_sum_identity α β Γ hα hβ]
  simp only [LetterDistribution.entropyBits]
  ring

end
end Agafonov
