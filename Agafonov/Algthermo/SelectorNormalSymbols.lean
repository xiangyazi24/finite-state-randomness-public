import Agafonov.Algthermo.SelectorCycleDiscrepancy
import Agafonov.NormalityDimension

/-!
# Normal inputs of full adaptive dimension

Full adaptive dimension implies ordinary normality at every positive
head count. Adaptive randomness implies full dimension by comparison
of subunit gales with normalized capital. Both input classes therefore
inherit the bounded discrepancy of balanced selectors.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- The ordinary normality of a full adaptive-dimension input holds
at every positive head count. The oblivious embedding and head deletion
avoid any need for an adaptive state-balance criterion. -/
theorem selectorDimensionNormal_isNormal {b h : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h) (x : ℕ → Fin b)
    (hx : DimensionNormal h x) :
    IsNormal x := by
  change adim h {x} = 1 at hx
  have hmono (k : ℕ) : dimH (k + 1) {x} ≤ dimH 1 {x} := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
        exact (dimH_succ_le (h := k + 1) hb (by omega) {x}).trans ih
  have hhead : dimH h {x} ≤ dimH 1 {x} := by
    cases h with
    | zero => exact (Nat.lt_irrefl 0 hh).elim
    | succ k => exact hmono k
  have hlow : (1 : ℝ) ≤ dimH 1 {x} := by
    calc
      1 = adim h {x} := hx.symm
      _ ≤ dimH h {x} := adim_le_dimH hb hh {x}
      _ ≤ dimH 1 {x} := hhead
  have heq : dimH 1 {x} = 1 :=
    le_antisymm (dimH_le_one (h := 1) hb (by decide) {x}) hlow
  rw [dimH_one_eq_finiteStateDimension hb x] at heq
  exact (finiteStateDimension_uniform_eq_one_iff_normal hb x).mp heq

/-- No successful normalized adaptive gambler implies full dimension
at the same positive head count. -/
theorem selectorAdaptiveRandom_dimensionNormal {b h : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h) (x : ℕ → Fin b)
    (hx : AdaptiveRandom h x) :
    DimensionNormal h x := by
  change adim h {x} = 1
  apply le_antisymm (adim_le_one hb hh {x})
  unfold adim
  have hnonempty : (adaptiveSuccessParameters h {x}).Nonempty :=
    ⟨2, adaptiveParameters_above_one hb hh {x} (by norm_num)⟩
  apply le_csInf hnonempty
  intro s hs
  by_cases hle : 1 ≤ s
  · exact hle
  · exfalso
    obtain ⟨_, _, q, _, G, c, hc, hsuccess⟩ := hs
    have hS : Success (G.gale c s) x := hsuccess x (by simp)
    have hcpos : 0 < c := by
      rcases eq_or_lt_of_le hc with he | hp
      · subst c
        obtain ⟨n, hn⟩ := hS 1
        have hz : G.gale 0 s (prefixList x n) = 0 := by
          unfold AdaptiveMultiheadGambler.gale AdaptiveMultiheadGambler.finiteCapital
          rw [zero_mul, mul_zero]
        rw [hz] at hn
        norm_num at hn
      · exact hp
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hbound (n : ℕ) : G.gale c s (prefixList x n) ≤
        c * G.finiteNormalizedCapital (prefixList x n) := by
      have hscale : (b : ℝ) ^ ((s - 1) * (n : ℝ)) ≤ 1 := by
        have he : (s - 1) * (n : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hle))) (Nat.cast_nonneg _)
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hbR he
      simp only [AdaptiveMultiheadGambler.gale, AdaptiveMultiheadGambler.finiteCapital,
        Fintype.card_fin, prefix_length]
      exact (mul_le_mul_of_nonneg_right hscale
        (mul_nonneg hc (G.finiteNormalizedCapital_nonneg _))).trans_eq (one_mul _)
    have hwin : Success G.finiteNormalizedCapital x := by
      intro M
      obtain ⟨n, hn⟩ := hS (c * M)
      exact ⟨n, le_of_mul_le_mul_left (hn.trans (hbound n)) hcpos⟩
    exact hx q G hwin

/-- A random adaptive input at any positive head count is normal. -/
theorem selectorAdaptiveRandom_isNormal {b h : ℕ}
    (hb : 2 ≤ b) (hh : 0 < h) (x : ℕ → Fin b)
    (hx : AdaptiveRandom h x) :
    IsNormal x :=
  selectorDimensionNormal_isNormal hb hh x
    (selectorAdaptiveRandom_dimensionNormal hb hh x hx)

/-- Cycle balance supplies the bounded discrepancy required by
the same-head replay construction on every proper full-dimension input. -/
theorem selectorBalanced_dimensionDiscrepancy {q h : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S)
    (hh : 0 < h) (x : ℕ → Fin 2) (hx : DimensionNormal h x)
    (hp : PositiveDensity (selectorPhysicalFlag S x)) :
    BoundedDiscrepancy (selectorPhysicalFlag S x) :=
  selectorBalance_implies_normalDiscrepancy S hbalance x
    (selectorDimensionNormal_isNormal (by decide) hh x hx) hp

/-- The same discrepancy conclusion holds for adaptive randomness. -/
theorem selectorBalanced_randomDiscrepancy {q h : ℕ}
    (S : Selector (Fin 2) (Fin q)) (hbalance : SelectorCycleBalance S)
    (hh : 0 < h) (x : ℕ → Fin 2) (hx : AdaptiveRandom h x)
    (hp : PositiveDensity (selectorPhysicalFlag S x)) :
    BoundedDiscrepancy (selectorPhysicalFlag S x) :=
  selectorBalance_implies_normalDiscrepancy S hbalance x
    (selectorAdaptiveRandom_isNormal (by decide) hh x hx) hp

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectorDimensionNormal_isNormal
#print axioms Agafonov.Algthermo.selectorAdaptiveRandom_dimensionNormal
#print axioms Agafonov.Algthermo.selectorAdaptiveRandom_isNormal
#print axioms Agafonov.Algthermo.selectorBalanced_dimensionDiscrepancy
#print axioms Agafonov.Algthermo.selectorBalanced_randomDiscrepancy
