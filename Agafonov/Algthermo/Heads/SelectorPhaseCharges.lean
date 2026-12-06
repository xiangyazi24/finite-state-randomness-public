module
public import Agafonov.Algthermo.Heads.SelectorPhaseBounds
public import Agafonov.Algthermo.Heads.SelectorPhaseEdges
public import Agafonov.Algthermo.Heads.PhaseLengthSums
@[expose] public section

/-!
# Physical length of exceptional selector blocks

The bad-block count in the unbalanced selector proof (§3.9.3)
must be converted to physical length. The logarithmic gap bound
charges the longest physical block, and the larger rank lag
keeps the resulting phase coefficient small.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped BigOperators Classical

noncomputable section

/-- A block in a sufficiently large phase spans at most twice
its selected length times the uniform physical gap bound. -/
theorem selectorCycleGrid_length_le {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (x : SelectorCopyRoots → Fin 2) (b j D : ℕ)
    (hj : copyPhase (flagBlockStart b) = j) (hsmall : (j+1)^2 ≤ 2^j)
    (hgap : ∀ r ≤ 2^(j+4),
      selectorPosition S (S.run S.start initial) selectorCycleLag x (r+1) ≤
        selectorPosition S (S.run S.start initial) selectorCycleLag x r+D*(j+1)) :
    selectorCycleGridTime S initial x (b+1)-selectorCycleGridTime S initial x b ≤
      2*D*(j+1)^3 := by
  let R := flagBlockStart b
  let P := selectorPosition S (S.run S.start initial) selectorCycleLag x
  have hR := (copyPhase_bounds R).2
  rw [hj] at hR
  have hcut : 2*R+2*(j+1)^2 ≤ 2^(j+4) := by
    have H₁ : (2 : ℕ)^(j+1) = 2^j*2 := pow_succ _ _
    have H₂ : (2 : ℕ)^(j+4) = 2^j*16 := by rw [pow_add]; rfl
    omega
  have ht : P (2*R+2*(j+1)^2) ≤ P (2*R)+(2*(j+1)^2)*(D*(j+1)) :=
    selectorPosition_span P (2*R) (2*(j+1)^2) (D*(j+1)) (fun i hi =>
      hgap _ ((Nat.add_le_add_left hi.le _).trans hcut))
  have H : 2*R+2*(j+1)^2 = 2*flagBlockStart (b+1) := by
    rw [flagBlockStart,flagBlockLength,hj]
    unfold R
    ring
  rw [H] at ht
  change (initial.length+P (2*flagBlockStart (b+1)))-(initial.length+P (2*R)) ≤ _
  rw [Nat.add_sub_add_left]
  have he : (2*(j+1)^2)*(D*(j+1)) = 2*D*(j+1)^3 := by ring
  omega

private theorem selectorPhaseRegular_near_count_of_global {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : SelectorCopyRoots → Fin 2) (j a m D : ℕ) (hD : 0 < D)
    (hphase : ∀ b < m, copyPhase (flagBlockStart (a+b)) = j)
    (hP : ∀ i, ∃ n, selectorCopyAtRank S (S.run S.start initial) selectorCycleLag x i n)
    (hgap : ∀ i ≤ 2^(j+4),
      selectorPosition S (S.run S.start initial) selectorCycleLag x (i+1) ≤
        selectorPosition S (S.run S.start initial) selectorCycleLag x i+D*(j+1))
    (hEnd : a+m ≤ 2^(j+1))
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ s L b : ℕ, s+L ≤ 2^(j+1) → b ≤ selectorPhaseDelayBound D j →
      (((Finset.Ico s (s+L)).filter (fun k => x ∈
        selectorLagRow S (S.run S.start initial) selectorCycleLag (selectorPhaseLagStart j)
          (selectorPhaseRegular j) (selectorPhaseLag j) b (4*selectorPhaseReadWidth D j) k)).card : ℝ) ≤
        p*(L : ℝ)+e) :
    (((Finset.range m).filter (fun b => selectorPhaseRegular j (a+b) ∧
      ¬ selectorCycleBlockGood S initial G x (a+b))).card : ℝ) ≤
      (k : ℝ)*(p*(m : ℝ)+
        ((selectorPhaseDelayBound D j/(2*selectorPhaseReadWidth D j)+1 : ℕ) : ℝ)*e) := by
  exact selectorPhaseRegular_near_count S initial G x j a m D hD hphase hP hgap p e hp he
    (fun u v z _ hu hz => hlocal u v z (hu.trans hEnd) hz)

/-- A phase's exceptional physical length is bounded by a
vanishing multiple of its selected-grid length plus a fixed
polynomial in the phase number. -/
theorem selectorPhase_exceptionCharge {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (initial : List (Fin 2)) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : SelectorCopyRoots → Fin 2) (j a m D : ℕ) (hD : 0 < D)
    (A : ℝ) (hA : 0 ≤ A)
    (hphase : ∀ b < m, copyPhase (flagBlockStart (a+b)) = j)
    (hsmall : (j+1)^2 ≤ 2^j)
    (hP : ∀ r, ∃ n, selectorCopyAtRank S (S.run S.start initial) selectorCycleLag x r n)
    (hgap : ∀ r ≤ 2^(j+4),
      selectorPosition S (S.run S.start initial) selectorCycleLag x (r+1) ≤
        selectorPosition S (S.run S.start initial) selectorCycleLag x r+D*(j+1))
    (hlocal : ∀ b L z : ℕ, b+L ≤ 2^(j+1) → z ≤ selectorPhaseDelayBound D j →
      let κ := (q : ℝ)*(4*selectorPhaseReadWidth D j : ℕ)*
        (A/Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1))
      (((Finset.Ico b (b+L)).filter (fun i => x ∈
        selectorLagRow S (S.run S.start initial) selectorCycleLag (selectorPhaseLagStart j)
          (selectorPhaseRegular j) (selectorPhaseLag j) z (4*selectorPhaseReadWidth D j) i)).card : ℝ) ≤
        2*κ*(L : ℝ)+(selectorPhaseStride j : ℝ)*(8*((j : ℝ)+1)+1)) :
    let F := selectorCycleGridTime S initial x
    let L := (flagBlockStart (a+m) : ℝ)-flagBlockStart a
    (∑ b ∈ Finset.range m, if ¬ selectorCycleBlockGood S initial G x (a+b)
      then ((F (a+b+1)-F (a+b) : ℕ) : ℝ) else 0) ≤
      (32*(k : ℝ)*(q : ℝ)*(D : ℝ)^2*A/((j : ℝ)+1))*L+
        (2*(D : ℝ)*(5+27*(k : ℝ)*(2*(D : ℝ)+1)))*((j : ℝ)+1)^33 := by
  intro F L
  by_cases hm : m = 0
  · subst m
    simp only [Nat.add_zero,Finset.range_zero,Finset.sum_empty,L,sub_self,mul_zero,zero_add]
    positivity
  let X : ℝ := (j : ℝ)+1
  let h (b : ℕ) := F (a+b+1)-F (a+b)
  let I := Finset.range m
  let Good := selectorCycleBlockGood S initial G x
  let Bad := I.filter (fun i => ¬ Good (a+i))
  let Near := I.filter (fun i => selectorPhaseRegular j (a+i) ∧ ¬ Good (a+i))
  let Edge := I.filter (fun i => ¬ selectorPhaseRegular j (a+i))
  let κ := (q : ℝ)*(4*selectorPhaseReadWidth D j : ℕ)*
    (A/Real.sqrt (((2*selectorPhaseLag j : ℕ) : ℝ)+1))
  let e := (selectorPhaseStride j : ℝ)*(8*X+1)
  let M := selectorPhaseDelayBound D j
  let W := selectorPhaseReadWidth D j
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hR (b : ℕ) (hb : b < m) : flagBlockStart (a+b) < 2^(j+1) := by
    have H := (copyPhase_bounds (flagBlockStart (a+b))).2
    rw [hphase b hb] at H
    omega
  have hbound : a+m ≤ 2^(j+1) := by
    have H := (flagBlockStart_strictMono.id_le (a+(m-1))).trans_lt (hR (m-1) (by omega))
    change a+(m-1) < 2^(j+1) at H
    omega
  have hL (b : ℕ) (hb : b < m) : flagBlockLength (flagBlockStart (a+b)) = (j+1)^2 := by
    unfold flagBlockLength
    rw [hphase b hb]
  have hw (b : ℕ) (hb : b ∈ I) : (h b : ℝ) ≤ 2*(D : ℝ)*X^3 := by
    have HH := selectorCycleGrid_length_le S initial x (a+b) j D
      (hphase b (Finset.mem_range.mp hb)) hsmall hgap
    change h b ≤ 2*D*(j+1)^3 at HH
    unfold X
    exact_mod_cast HH
  have hκ₀ : 0 ≤ κ := by
    unfold κ
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg hA (Real.sqrt_nonneg _))
  have he₀ : 0 ≤ e := by
    unfold e
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hX])
  have hNear : (Near.card : ℝ) ≤ (k : ℝ)*(2*κ*(m : ℝ)+((M/(2*W)+1 : ℕ) : ℝ)*e) :=
    selectorPhaseRegular_near_count_of_global S initial G x j a m D hD hphase hP hgap hbound
      (2*κ) e (mul_nonneg (by norm_num) hκ₀) he₀ hlocal
  have hEdge : (Edge.card : ℝ) ≤ 5*X^14 := by
    have H := selectorPhaseIrregular_card j a m hphase
    apply (Nat.cast_le.mpr H).trans
    unfold selectorPhaseLag selectorPhaseBudget
    push_cast
    have H₁ : 1 ≤ X^14 := one_le_pow₀ hX
    have H₂ : X^4 ≤ X^14 := pow_le_pow_right₀ hX (by decide)
    change 2*X^14+1+X^4 ≤ 5*X^14
    linarith only [H₁,H₂]
  have hsub : Bad ⊆ Edge∪Near := by
    intro i hi
    obtain ⟨hr,hbad⟩ := Finset.mem_filter.mp hi
    by_cases hi : selectorPhaseRegular j (a+i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hi,hbad⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hi⟩)
  have hcard : (Bad.card : ℝ) ≤ (Edge.card : ℝ)+Near.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcoeff : 2*κ ≤ 16*(q : ℝ)*(D : ℝ)*A/X^2 := selectorPhaseBand_coefficient q D j A hA
  have hech : e ≤ 27*X^15 := by
    have H : (selectorPhaseStride j : ℝ) ≤ 3*X^14 := by
      unfold selectorPhaseStride selectorPhaseLag X
      push_cast
      nlinarith only [one_le_pow₀ hX (n := 14)]
    unfold e
    calc
      _ ≤ (3*X^14)*(9*X) := mul_le_mul H (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hbuck : ((M/(2*W)+1 : ℕ) : ℝ) ≤ (2*(D : ℝ)+1)*X^15 := by
    have H : ((M/(2*W)+1 : ℕ) : ℝ) ≤ (M : ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_self M (2*W)) 1
    apply H.trans
    unfold M selectorPhaseDelayBound selectorPhaseLag X
    push_cast
    change 2*X^14*((D : ℝ)*X)+1 ≤ (2*(D : ℝ)+1)*X^15
    nlinarith only [one_le_pow₀ hX (n := 15)]
  have hcost : ((M/(2*W)+1 : ℕ) : ℝ)*e ≤ 27*(2*(D : ℝ)+1)*X^30 := by
    calc
      _ ≤ ((2*(D : ℝ)+1)*X^15)*(27*X^15) := mul_le_mul hbuck hech he₀ (by positivity)
      _ = _ := by ring
  have hLsum : L = (m : ℝ)*X^2 := by
    rw [show L = (flagBlockStart (a+m) : ℝ)-flagBlockStart a from rfl,← flagGrid_interval_length]
    have H (b : ℕ) (hb : b ∈ I) : (flagBlockLength (flagBlockStart (a+b)) : ℝ) = X^2 := by
      rw [hL b (Finset.mem_range.mp hb),Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    calc
      _ = ∑ _b ∈ Finset.range m, X^2 := Finset.sum_congr rfl (fun b hb => H b hb)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  change (∑ b ∈ I, if ¬ Good (a+b) then (h b : ℝ) else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ b ∈ Bad, (h b : ℝ)) ≤ _
  calc
    _ ≤ (Bad.card : ℝ)*(2*(D : ℝ)*X^3) := by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum (fun i hi => hw i (Finset.mem_filter.mp hi).1)
    _ ≤ (5*X^14+(k : ℝ)*(16*(q : ℝ)*(D : ℝ)*A/X^2*(m : ℝ)+
        27*(2*(D : ℝ)+1)*X^30))*(2*(D : ℝ)*X^3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hcard.trans (add_le_add hEdge (hNear.trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)) hcost)
          (Nat.cast_nonneg _))))
    _ ≤ _ := by
      rw [hLsum]
      change _ ≤ (32*(k : ℝ)*(q : ℝ)*(D : ℝ)^2*A/X)*((m : ℝ)*X^2)+
        (2*(D : ℝ)*(5+27*(k : ℝ)*(2*(D : ℝ)+1)))*X^33
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 17 ≤ 33))
        (show 0 ≤ 2*(D : ℝ)*5 by positivity)
      calc
        _ = (32*(k : ℝ)*(q : ℝ)*(D : ℝ)^2*A/X)*((m : ℝ)*X^2)+
            2*(D : ℝ)*5*X^17+2*(D : ℝ)*27*(k : ℝ)*(2*(D : ℝ)+1)*X^33 := by
          field_simp [hX₀.ne']; ring
        _ ≤ _ := by nlinarith only [H]

end
end Agafonov.Algthermo.Heads
