module
public import Agafonov.Algthermo.Heads.SelectorBlockUnion
public import Agafonov.Algthermo.Heads.SelectorPhaseGrid
@[expose] public section

/-!
# Summable noncontact block failures

The finite configuration union in the unbalanced selector proof
(§3.9.2) has polynomial size in the selected-pair cutoff. The
logarithmic-square block threshold makes the resulting failure
probabilities summable at any positive capital rate.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

private theorem selectorBlockUnion_summable (q r k ℓ c : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Summable (fun b : ℕ =>
      let R := flagBlockStart b
      let j := copyPhase R
      let U : ℕ := 2^(j+c)
      let p := selectorPhaseBudget j
      ((U : ℝ)+1)^2*(2*(p : ℝ)+1)*(q : ℝ)^2*(r : ℝ)*
        ((ℓ : ℝ)+U+1)^k*Real.exp (-γ*(flagBlockLength R : ℝ))) := by
  let C : ℝ := ((2 : ℝ)^c+1)^2*33*(q : ℝ)^2*(r : ℝ)*((ℓ : ℝ)+2^c+1)^k
  apply Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((flagBlock_tail_summable (2+4+k) γ hγ).mul_left C)
  intro b
  let R := flagBlockStart b
  let j := copyPhase R
  let U : ℕ := 2^(j+c)
  let p := selectorPhaseBudget j
  let x : ℝ := (R : ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) R]
  have hpow : (2 : ℝ)^j ≤ x := by
    change (2 : ℝ)^(copyPhase R) ≤ (R : ℝ)+1
    exact_mod_cast (copyPhase_bounds R).1
  have hU : (U : ℝ) ≤ (2 : ℝ)^c*x := by
    dsimp [U]
    rw [Nat.cast_pow,Nat.cast_two,pow_add,mul_comm ((2 : ℝ)^j)]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hU' : (U : ℝ)+1 ≤ ((2 : ℝ)^c+1)*x := by nlinarith only [hU,hx]
  have hp : 2*(p : ℝ)+1 ≤ 33*x^4 := by
    have hj : j < R+1 := Nat.lt_two_pow_self.trans_le (copyPhase_bounds R).1
    have hjR : (j : ℝ)+1 ≤ 2*x := by
      have H : (j : ℝ)+1 ≤ (R : ℝ)+1 := by exact_mod_cast Nat.succ_le_of_lt hj
      dsimp [x]
      linarith
    have H := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (j : ℝ)+1) hjR 4
    have hx₄ : 1 ≤ x^4 := one_le_pow₀ hx
    unfold p selectorPhaseBudget
    push_cast
    rw [mul_pow] at H
    norm_num at H
    linarith only [H,hx₄]
  have hlong : (ℓ : ℝ)+U+1 ≤ ((ℓ : ℝ)+2^c+1)*x := by
    have H := mul_le_mul_of_nonneg_left hx (show 0 ≤ (ℓ : ℝ)+1 by positivity)
    nlinarith only [hU,H]
  change ((U : ℝ)+1)^2*(2*(p : ℝ)+1)*(q : ℝ)^2*(r : ℝ)*
    ((ℓ : ℝ)+U+1)^k*Real.exp (-γ*(flagBlockLength R : ℝ)) ≤
      C*(x^(2+4+k)*Real.exp (-γ*(flagBlockLength R : ℝ)))
  calc
    _ ≤ (((2 : ℝ)^c+1)*x)^2*(33*x^4)*(q : ℝ)^2*(r : ℝ)*
      (((ℓ : ℝ)+2^c+1)*x)^k*Real.exp (-γ*(flagBlockLength R : ℝ)) := by gcongr
    _ = _ := by unfold C; rw [mul_pow,mul_pow,pow_add,pow_add]; ring

private def selectorRegularBlockBad {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (initial : List (Fin 2))
    (c : ℕ) (γ : ℝ) (b : ℕ) : Set (SelectorCopyRoots → Fin 2) :=
  let R := flagBlockStart b
  let j := copyPhase R
  let U : ℕ := 2^(j+c)
  let p := selectorPhaseBudget j
  let T := Real.exp (γ*(flagBlockLength R : ℝ))
  {x | selectorPhaseRegular j b ∧ ∃ τ N m, τ ≤ N ∧ N ≤ U ∧ m ≤ 2*p ∧
    ∃ midEntry endEntry state pos, (∀ i, pos i ≤ initial.length+U) ∧
      x ∈ selectorBlockExcess S s midEntry endEntry G state pos selectorCycleLag initial
        (selectorPhaseLag j) R p τ N m T}

private theorem selectorBlockCoefficient (U p q r k ℓ : ℕ) (z : ℝ) :
    ((U+1 : ℕ) : ℝ≥0∞)^2*((2*p+1 : ℕ) : ℝ≥0∞)*(q : ℝ≥0∞)^2*
      (r : ℝ≥0∞)*((ℓ+U+1 : ℕ) : ℝ≥0∞)^k*ENNReal.ofReal z =
      ENNReal.ofReal (((U : ℝ)+1)^2*(2*(p : ℝ)+1)*(q : ℝ)^2*(r : ℝ)*
        ((ℓ : ℝ)+U+1)^k*z) := by
  let K : ℕ := (U+1)^2*(2*p+1)*q^2*r*(ℓ+U+1)^k
  have hK : (K : ℝ) = ((U : ℝ)+1)^2*(2*(p : ℝ)+1)*(q : ℝ)^2*(r : ℝ)*
      ((ℓ : ℝ)+U+1)^k := by
    dsimp [K]
    push_cast
    rfl
  rw [← hK, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp only [K,Nat.cast_mul,Nat.cast_pow]

private theorem selectorRegularBlockBad_tail {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (initial : List (Fin 2))
    (c : ℕ) (γ : ℝ) (b : ℕ) :
    let R := flagBlockStart b
    let j := copyPhase R
    let U : ℕ := 2^(j+c)
    let p := selectorPhaseBudget j
    fairRootLaw SelectorCopyRoots (selectorRegularBlockBad S s G initial c γ b) ≤ ENNReal.ofReal
      (((U : ℝ)+1)^2*(2*(p : ℝ)+1)*(q : ℝ)^2*(r : ℝ)*
        ((initial.length : ℝ)+U+1)^k*Real.exp (-γ*(flagBlockLength R : ℝ))) := by
  intro R j U p
  by_cases hreg : selectorPhaseRegular j b
  · obtain ⟨he,hspace,hflat⟩ := selectorPhaseRegular_flat j b hreg
    let a : ℕ := 2^j-1
    have hp : 0 < p := by unfold p selectorPhaseBudget; positivity
    have hlag : p < selectorCycleLag a := by
      rw [he]
      have h₀ : 0 < j := by
        have H := (flagBlockStart_strictMono.monotone (Nat.zero_le b))
        change 2 ≤ R at H
        have H' := (copyPhase_bounds R).2
        by_contra! hj
        have hj0 : j = 0 := by omega
        change R+1 < 2^(j+1) at H'
        rw [hj0] at H'
        omega
      unfold p selectorPhaseBudget selectorPhaseLag
      exact Nat.pow_lt_pow_right (by omega) (by decide)
    have H := selectorBlockExcess_tail S s G selectorCycleLag initial a R p U hp hlag
      hspace hflat (Real.exp (γ*(flagBlockLength R : ℝ))) (Real.exp_pos _)
    have hT : 1/Real.exp (γ*(flagBlockLength R : ℝ)) =
        Real.exp (-γ*(flagBlockLength R : ℝ)) := by rw [neg_mul,Real.exp_neg,one_div]
    rw [he] at H
    have hsub : selectorRegularBlockBad S s G initial c γ b ⊆
        {x | ∃ τ N m, τ ≤ N ∧ N ≤ U ∧ m ≤ 2*p ∧
          ∃ midEntry endEntry state pos, (∀ i, pos i ≤ initial.length+U) ∧
            x ∈ selectorBlockExcess S s midEntry endEntry G state pos selectorCycleLag initial
              (selectorPhaseLag j) R p τ N m (Real.exp (γ*(flagBlockLength R : ℝ)))} := by
      intro x hx
      exact hx.2
    refine (measure_mono hsub).trans (H.trans_eq ?_)
    rw [hT]
    exact selectorBlockCoefficient U p q r k initial.length _
  · have he : selectorRegularBlockBad S s G initial c γ b = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hreg h.1)
    rw [he,measure_empty]
    exact zero_le

/-- For each fixed gambler and horizon multiplier, almost every
source eventually avoids every large noncontact multiplier in
regular blocks. -/
theorem selectorBlock_ae_no_excess {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (initial : List (Fin 2))
    (c : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∀ᵐ x ∂fairRootLaw SelectorCopyRoots, ∀ᶠ b : ℕ in atTop,
      let R := flagBlockStart b
      let j := copyPhase R
      let U : ℕ := 2^(j+c)
      let p := selectorPhaseBudget j
      let T := Real.exp (γ*(flagBlockLength R : ℝ))
      selectorPhaseRegular j b → ∀ τ N m, τ ≤ N → N ≤ U → m ≤ 2*p →
      ∀ midEntry endEntry state pos, (∀ i, pos i ≤ initial.length+U) →
        x ∉ selectorBlockExcess S s midEntry endEntry G state pos selectorCycleLag initial
          (selectorPhaseLag j) R p τ N m T := by
  let Bad := selectorRegularBlockBad S s G initial c γ
  have hs := selectorBlockUnion_summable q r k initial.length c γ hγ
  have hn : (∑' b, fairRootLaw SelectorCopyRoots (Bad b)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum (selectorRegularBlockBad_tail S s G initial c γ))
  filter_upwards [ae_eventually_notMem (μ := fairRootLaw SelectorCopyRoots) hn] with x hx
  filter_upwards [hx] with b hb
  intro R j U p T hreg τ N m hτ hN hm midEntry endEntry state pos hpos he
  exact hb ⟨hreg,τ,N,m,hτ,hN,hm,midEntry,endEntry,state,pos,hpos,he⟩

end
end Agafonov.Algthermo.Heads
