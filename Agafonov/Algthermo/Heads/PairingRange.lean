module
public import Agafonov.Algthermo.Heads.PairingExcursionEvents
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Almost-sure range of the regenerative pairing walk

The range estimate for the adaptive three-head separation (§5)
uses the exponential displacement moment at parameter proportional
to the inverse square root of the horizon. A union bound over pair
ranks gives a square-root scale with a logarithmic factor.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The signed walk value after the first several parsed excursions. -/
def pairingExcursionWalk (A B : ℕ → Fin 2) (n : ℕ) : ℤ :=
  ((pairingExcursionPrefix A B n).map PairingExcursion.displacement).sum

private theorem pairingRange_bad_mass {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (N : ℕ) (R t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    fairRootLaw I {z | ∃ n ≤ N, R ≤ |(pairingExcursionWalk (z ∘ a) (z ∘ b) n : ℝ)|} ≤
      ((2*(N+1) : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (4*t^2*N-t*R)) := by
  let d (z : I → Fin 2) (n : ℕ) := (pairingExcursionWalk (z ∘ a) (z ∘ b) n : ℝ)
  let E (v : Fin (N+1) × Bool) : Set (I → Fin 2) :=
    if v.2 then {z | t*R ≤ t*d z v.1.val} else {z | t*R ≤ (-t)*d z v.1.val}
  have hsub : {z | ∃ n ≤ N, R ≤ |d z n|} ⊆ ⋃ v, E v := by
    intro z hz
    obtain ⟨n,hn,hR⟩ := hz
    by_cases h : 0 ≤ d z n
    · rw [abs_of_nonneg h] at hR
      exact Set.mem_iUnion.mpr ⟨(⟨n,by omega⟩,true),
        by simpa only [E,ite_true,Set.mem_ofPred_eq] using mul_le_mul_of_nonneg_left hR ht⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hR
      exact Set.mem_iUnion.mpr ⟨(⟨n,by omega⟩,false),by
        simpa only [E,Bool.false_eq_true,ite_false,Set.mem_ofPred_eq,mul_neg,neg_mul] using
          mul_le_mul_of_nonneg_left hR ht⟩
  have hE (v : Fin (N+1) × Bool) : fairRootLaw I (E v) ≤ ENNReal.ofReal (Real.exp (4*t^2*N-t*R)) := by
    rcases v with ⟨n,e⟩
    have hn : (n.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ n.isLt
    have ht₀ : |t| ≤ 1/4 := by simpa only [abs_of_nonneg ht] using ht'
    have hmono : 4*t^2*(n.val : ℝ)-t*R ≤ 4*t^2*N-t*R :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hn (by positivity)) _
    cases e
    · have he := pairingExcursion_exp_tail a b ha hb hab n.val (t*R) (-t)
        (by simpa only [abs_neg] using ht₀)
      refine he.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      simpa only [neg_sq] using hmono
    · exact (pairingExcursion_exp_tail a b ha hb hab n.val (t*R) t ht₀).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hmono))
  calc
    _ ≤ fairRootLaw I (⋃ v, E v) := measure_mono hsub
    _ ≤ ∑ v, fairRootLaw I (E v) := measure_iUnion_fintype_le _ _
    _ ≤ _ := (Finset.sum_le_sum (fun v _ => hE v)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
        Nat.mul_comm])

/-- For almost all flag roots, all pair ranks up to the square
dyadic horizon obey the displacement range bound for all large
indices. -/
theorem pairing_ae_excursion_range {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    ∀ᵐ z ∂(fairRootLaw I), ∀ᶠ j : ℕ in atTop, ∀ n ≤ (2^j)^2,
      |(pairingExcursionWalk (z ∘ a) (z ∘ b) n : ℝ)| < 16*(j+1)*(2 : ℝ)^j := by
  let R (j : ℕ) := 16*((j : ℝ)+1)*(2 : ℝ)^j
  let E (j : ℕ) : Set (I → Fin 2) :=
    {z | ∃ n ≤ (2^j)^2, R j ≤ |(pairingExcursionWalk (z ∘ a) (z ∘ b) n : ℝ)|}
  have hdom (j : ℕ) : fairRootLaw I (E j) ≤ ENNReal.ofReal ((1/4 : ℝ)^j) := by
    let N : ℕ := (2^j)^2
    let t : ℝ := 1/(4*(2 : ℝ)^j)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht₁ : t ≤ 1/4 := by
      dsimp [t]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j); linarith)
    have hN : (N : ℝ) = ((2 : ℝ)^j)^2 := by norm_num [N]
    have he : 4*t^2*(N : ℝ)-t*R j = 1/4-4*((j : ℝ)+1) := by
      rw [hN]
      dsimp [t,R]
      field_simp
      ring
    refine (pairingRange_bad_mass a b ha hb hab N (R j) t ht.le ht₁).trans ?_
    rw [he,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hsize : ((2*(N+1) : ℕ) : ℝ) ≤ 4*(4 : ℝ)^j := by
      push_cast
      rw [hN,← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := j)
      linarith
    have hdecay : Real.exp (-4 : ℝ) ≤ 1/16 := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply (div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos (4 : ℝ)) (by norm_num)).2
      have h := Real.add_one_le_exp (1 : ℝ)
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        (show (2 : ℝ) ≤ Real.exp 1 by linarith) 4
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp ⊢
      exact hp
    have hE : Real.exp (1/4-4*((j : ℝ)+1)) =
        Real.exp (-15/4)*(Real.exp (-4))^j := by
      rw [show (1/4-4*((j : ℝ)+1)) = -15/4+(j : ℝ)*(-4) by ring,Real.exp_add,Real.exp_nat_mul]
    have hconst : Real.exp (-15/4 : ℝ) ≤ 1/4 := by
      rw [show (-15 / 4 : ℝ) = -(15 / 4) by ring,Real.exp_neg,inv_eq_one_div]
      apply (div_le_div_iff_of_pos_left (by norm_num) (Real.exp_pos (15/4 : ℝ)) (by norm_num)).2
      linarith only [Real.add_one_le_exp (15/4 : ℝ)]
    rw [hE]
    calc
      _ ≤ (4*(4 : ℝ)^j)*(1/4*(1/16 : ℝ)^j) := by gcongr
      _ = _ := by rw [show (1/4 : ℝ) = 4*(1/16) by norm_num,mul_pow]; ring
  have hs : Summable (fun j : ℕ => (1/4 : ℝ)^j) :=
    summable_geometric_of_norm_lt_one (by norm_num [Real.norm_eq_abs])
  have hfin : (∑' j : ℕ, fairRootLaw I (E j)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hdom)
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw I) hfin] with z hz
  filter_upwards [hz] with j hj n hn
  exact lt_of_not_ge (fun h => hj ⟨n,hn,h⟩)

end
end Agafonov.Algthermo.Heads
