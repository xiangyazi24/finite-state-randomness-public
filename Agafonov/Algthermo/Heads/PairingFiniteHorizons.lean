module
public import Agafonov.Algthermo.Heads.PairingDataBlock
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
@[expose] public section

/-!
# Uniform finite-horizon data multiplier bounds

The data argument of the adaptive three-head separation (§7)
uses a fixed block width at each large horizon. Its Markov bound
is uniform over all possible block starts and controller states
at that scale.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The complete leader-block width at level j. -/
def pairingGridWidth (j : ℕ) : ℕ := 4^j

/-- The physical prefix horizon at level j. -/
def pairingGridHorizon (j : ℕ) : ℕ := (pairingGridWidth j)^8

/-- For every fixed controller and positive rate, all late scales
have a small fresh-root multiplier at every possible block start. -/
theorem pairingFreshDataCapital_ae_uniform {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x ∂pairingReferenceLaw, ∀ᶠ j : ℕ in atTop, ∀ N ≤ pairingGridHorizon j,
      let c := G.run (pairedProductTape x) N
      pairingFreshDataCapital G c.1 c.2 N (pairingGridWidth j) x < Real.exp (ε*(pairingGridWidth j : ℝ)) := by
  let L := pairingGridWidth
  let U := pairingGridHorizon
  let T (j : ℕ) := Real.exp (ε*(L j : ℝ))
  let E (j : ℕ) (n : Fin (U j+1)) : Set PairingReferenceSpace :=
    {x | T j ≤ pairingFreshDataCapital G (G.run (pairedProductTape x) n.val).1
      (G.run (pairedProductTape x) n.val).2 n.val (L j) x}
  have hbound (j : ℕ) :
      pairingReferenceLaw (⋃ n, E j n) ≤ ENNReal.ofReal
        ((q : ℝ)*(2 : ℝ)^(k+1)*((L j : ℝ)^(8*(k+1)))*Real.exp (-ε*(L j : ℝ))) := by
    have hrow (n : Fin (U j+1)) : pairingReferenceLaw (E j n) ≤
        (q : ℝ≥0∞)*((U j+1 : ℕ) : ℝ≥0∞)^k*ENNReal.ofReal (1/T j) := by
      apply (pairingFreshDataCapital_actual_tail G n.val (L j) (T j) (Real.exp_pos _)).trans
      have hn : ((n.val+1 : ℕ) : ℝ≥0∞) ≤ ((U j+1 : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ n.isLt))
      gcongr
    have hsum := (measure_iUnion_fintype_le pairingReferenceLaw (E j)).trans
      (Finset.sum_le_sum (fun n _ => hrow n))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    apply hsum.trans
    have ht : 1/T j = Real.exp (-ε*(L j : ℝ)) := by
      dsimp only [T]
      rw [one_div,← Real.exp_neg,neg_mul]
    rw [ht]
    have hU : ((U j+1 : ℕ) : ℝ) ≤ 2*(L j : ℝ)^8 := by
      have hL : (1 : ℝ) ≤ (L j : ℝ) := by
        exact_mod_cast (show 1 ≤ L j from Nat.pow_pos (by decide : 0 < 4))
      push_cast [U,pairingGridHorizon]
      linarith only [one_le_pow₀ hL (n := 8)]
    have hreal :
        ((U j+1 : ℕ) : ℝ)*((q : ℝ)*((U j+1 : ℕ) : ℝ)^k) ≤
          (q : ℝ)*(2 : ℝ)^(k+1)*(L j : ℝ)^(8*(k+1)) := by
      calc
        _ ≤ (2*(L j : ℝ)^8)*((q : ℝ)*(2*(L j : ℝ)^8)^k) := by gcongr
        _ = _ := by
          rw [mul_pow,← pow_mul,show 8*(k+1) = 8+8*k by omega,
            pow_add (L j : ℝ) 8 (8*k),pow_succ (2 : ℝ) k]
          ring
    have hcoe := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hreal (Real.exp_nonneg (-ε*(L j : ℝ))))
    calc
      _ = ENNReal.ofReal (((U j+1 : ℕ) : ℝ)*((q : ℝ)*((U j+1 : ℕ) : ℝ)^k)*
          Real.exp (-ε*(L j : ℝ))) := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
        ac_rfl
      _ ≤ _ := hcoe
  let r := Real.exp (-ε)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hε)
  have hs₀ : Summable (fun n : ℕ => (q : ℝ)*(2 : ℝ)^(k+1)*(n : ℝ)^(8*(k+1))*r^n) := by
    have H := (summable_pow_mul_geometric_of_norm_lt_one (8*(k+1)) hr).mul_left
      ((q : ℝ)*(2 : ℝ)^(k+1))
    simpa only [mul_assoc] using H
  have hL : Function.Injective L := (show StrictMono L from
    fun _ _ hij => Nat.pow_lt_pow_right (by decide : 1 < 4) hij).injective
  have hs := hs₀.comp_injective hL
  have hs' : Summable (fun j : ℕ => (q : ℝ)*(2 : ℝ)^(k+1)*(L j : ℝ)^(8*(k+1))*
      Real.exp (-ε*(L j : ℝ))) := by
    apply hs.congr
    intro j
    simp only [Function.comp_apply,r,← Real.exp_nat_mul,mul_comm (-ε)]
  have hfin : (∑' j, pairingReferenceLaw (⋃ n, E j n)) ≠ ∞ :=
    ne_top_of_le_ne_top hs'.tsum_ofReal_ne_top (tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem (μ := pairingReferenceLaw) hfin] with x hx
  filter_upwards [hx] with j hj N hn
  exact lt_of_not_ge (fun he => hj (Set.mem_iUnion.mpr ⟨⟨N,Nat.lt_succ_of_le hn⟩,he⟩))

end
end Agafonov.Algthermo.Heads
