module
public import Agafonov.Algthermo.StorageGibbs.MatchingObservations
public import Agafonov.Algthermo.StorageGibbs.SmallWordMass
@[expose] public section

/-!
# Fixed-cut convergence for matching hidden Markov laws

At a sufficiently late cut the centered observations contribute an
arbitrarily small uniform error. The reachable observations after
that fixed cut have limits by the reverse cylinder comparison in
*Gibbs-generic likelihood ratios*, §4.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo Filter MeasureTheory Topology
open scoped BigOperators Matrix

noncomputable section

/-- A sequence with arbitrarily accurate convergent approximations
after finite cuts is convergent. -/
theorem tendsto_of_convergent_tailApprox (f : ℕ → ℝ)
    (h : ∀ ε > 0, ∃ (m : ℕ) (g : ℕ → ℝ) (l : ℝ), Tendsto g atTop (𝓝 l) ∧
      ∀ n, |f (m+n) - g n| ≤ ε) : ∃ l, Tendsto f atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m,g,l,hg,hcomp⟩ := h (ε/8) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.eventually (Metric.ball_mem_nhds l (show 0 < ε/8 by positivity)))
  refine ⟨m+N,fun i hi j hj => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ j by omega)
  have hi' := hN i (by omega : N ≤ i)
  have hj' := hN j (by omega : N ≤ j)
  change dist (g i) l < ε/8 at hi'
  change dist (g j) l < ε/8 at hj'
  have hd₁ : dist (f (m+i)) (g i) ≤ ε/8 := by simpa only [Real.dist_eq] using hcomp i
  have hd₂ : dist (f (m+j)) (g j) ≤ ε/8 := by simpa only [Real.dist_eq] using hcomp j
  have htriangle := dist_triangle (f (m+i)) (g i) (f (m+j))
  have hgi := dist_triangle (g i) l (f (m+j))
  have hgj := dist_triangle l (g j) (f (m+j))
  rw [dist_comm l (g j), dist_comm (g j) (f (m+j))] at hgj
  linarith only [htriangle,hgi,hgj,hd₁,hd₂,hi',hj',hε]

private theorem reachable_ratio_tendsto {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (π : Fin d → ℝ)
    (P : List (Fin b) → ℝ) (hP : ∀ w, 0 < P w) (hMatch : ∀ w, emissionMass M π w = P w)
    (hrev : ∀ u (z : ℕ → Fin b), ∃ l : ℝ, 0 < l ∧ Tendsto
      (fun n : ℕ => P (u++prefixList z n) / P (prefixList z n)) atTop (𝓝 l))
    (u : List (Fin b)) (z : ℕ → Fin b)
    {f : Module.Dual ℝ (futureSpace M)} (hf : f ∈ reachableObservations M π) :
    ∃ l, Tendsto (fun n => f (futureVector M (prefixList z n)) / P (u++prefixList z n)) atTop (𝓝 l) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨v,rfl⟩
    obtain ⟨lu,hlu,hu⟩ := hrev u z
    obtain ⟨lv,_,hv⟩ := hrev v z
    refine ⟨lv/lu,(hv.div hu hlu.ne').congr (fun n => ?_)⟩
    change P (v++prefixList z n) / P (prefixList z n) /
      (P (u++prefixList z n) / P (prefixList z n)) =
      rowObservation (π ᵥ* emissionProduct M v) (futureColumn M (prefixList z n)) /
        P (u++prefixList z n)
    rw [emissionRow_mul_future, hMatch]
    field_simp [(hP (prefixList z n)).ne', (hP (u ++ prefixList z n)).ne']
  · exact ⟨0,by simpa only [LinearMap.zero_apply, zero_div] using tendsto_const_nhds⟩
  · rintro a c _ _ ⟨l,hl⟩ ⟨m,hm⟩
    exact ⟨l+m,by simpa only [LinearMap.add_apply, add_div] using hl.add hm⟩
  · rintro c a _ ⟨l,hl⟩
    exact ⟨c*l,by simpa only [LinearMap.smul_apply, smul_eq_mul, mul_div_assoc] using hl.const_mul c⟩

/-- A positive stationary mixture bounds every future column uniformly in the word. -/
theorem futureColumn_norm_le {b d : ℕ}
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (π : Fin d → ℝ) (hπ : ∀ i, 0 < π i) (P : List (Fin b) → ℝ) (hP : ∀ w, 0 < P w)
    (hMatch : ∀ w, emissionMass M π w = P w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖futureVector M w‖ ≤ C * P w := by
  let C := ∑ i, 1 / π i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hπ i).le
  refine ⟨C,hC,fun w => ?_⟩
  change ‖futureColumn M w‖ ≤ C * P w
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (hP w).le)).mpr
  intro i
  have hn (j : Fin d) : 0 ≤ futureColumn M w j := by
    rw [← stateEmissionMass_eq_coordinate]
    exact Finset.sum_nonneg fun q _ => emissionProduct_nonnegative M hM w j q
  have hi : π i * futureColumn M w i ≤ P w := by
    rw [← hMatch, emissionMass_dot]
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hπ j).le (hn j)) (Finset.mem_univ i)
  have hi' : futureColumn M w i ≤ (1/π i) * P w := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (hπ i), mul_comm]
    exact hi
  rw [Real.norm_eq_abs, abs_of_nonneg (hn i)]
  have hCi : 1/π i ≤ C := Finset.single_le_sum (f := fun j => (1:ℝ)/π j)
    (fun j _ => div_nonneg zero_le_one (hπ j).le) (Finset.mem_univ i)
  exact hi'.trans (mul_le_mul_of_nonneg_right hCi (hP w).le)

/-- Every matching-state likelihood ratio converges along a generic tape
once continuous reverse cylinder limits are available. -/
theorem matchingLikelihood_tendsto {b d : ℕ} {μ : Measure (ℕ → Fin b)} {x : ℕ → Fin b}
    (hb : 0 < b) (hx : CylinderGeneric μ x)
    (D : ℝ) (hD : 1 ≤ D) (hP : ∀ w, 0 < cylinderProbability μ w)
    (hP₁ : ∀ w, cylinderProbability μ w ≤ 1)
    (hQB : ∀ u v, cylinderProbability μ u * cylinderProbability μ v / D ≤
      cylinderProbability μ (u++v))
    (hrev : ∀ u (z : ℕ → Fin b), ∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ =>
      cylinderProbability μ (u++prefixList z n) / cylinderProbability μ (prefixList z n)) atTop (𝓝 l))
    (M : Fin b → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ a i j, 0 ≤ M a i j)
    (hS : hiddenTransition M ∈ Matrix.rowStochastic ℝ (Fin d))
    (π : Fin d → ℝ) (hπ : ∀ i, 0 < π i) (hπ₁ : ∑ i, π i = 1)
    (hMatch : ∀ w, emissionMass M π w = cylinderProbability μ w) (i : Fin d) :
    ∃ l, Tendsto (fun n => stateEmissionMass M i (prefixList x n) /
      cylinderProbability μ (prefixList x n)) atTop (𝓝 l) := by
  let P := cylinderProbability μ
  let Q (w : List (Fin b)) := ‖centeredWordOperator M π w‖
  have hQsum : Tendsto (fun n : ℕ => ∑ w : Fin n → Fin b, Q (List.ofFn w)) atTop (𝓝 0) :=
    centeredWordNorm_sum_tendsto_zero M hM hS π hπ hπ₁ (fun w => by rw [hMatch]; exact hP w)
  have hsmall : 0 < 1 / (4*D) :=
    div_pos zero_lt_one (mul_pos (by norm_num) (zero_lt_one.trans_le hD))
  obtain ⟨k,hk,hs⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hQsum.eventually (gt_mem_nhds hsmall))).exists
  have hSub (u v : List (Fin b)) : Q (u++v) ≤ Q u * Q v := by
    unfold Q
    rw [centeredWordOperator_append]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  obtain ⟨c,hc,hdecay⟩ :=
    smallWordMass_genericDecay hb hx D hD hP hP₁ hQB Q
      (fun w => (centeredWordOperator M π w).opNorm_nonneg) hSub k hk hs.le
  obtain ⟨pr,hpr⟩ := exists_centeredProjection M π
  obtain ⟨C,hC,hCN⟩ := futureColumn_norm_le M hM π hπ P hP hMatch
  have hExp : Tendsto (fun n : ℕ => D*‖pr‖*C*Real.exp (-c*n)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
    simpa only [neg_mul, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat).const_mul (D*‖pr‖*C)
  apply tendsto_of_convergent_tailApprox
  intro ε hε
  obtain ⟨m,hm,hmε⟩ := (hdecay.and (hExp.eventually (gt_mem_nhds hε))).exists
  let u := prefixList x m
  let z := tapeShift m x
  let a : Module.Dual ℝ (futureSpace M) :=
    (LinearMap.proj i).comp ((emissionProduct M u).mulVecLin.comp (futureSpace M).subtype)
  let g := removeCentered M pr a
  obtain ⟨l,hl⟩ := reachable_ratio_tendsto M π P hP hMatch hrev u z (removeCentered_mem M pr hpr a)
  refine ⟨m,_,l,hl,fun n => ?_⟩
  let v := prefixList z n
  have huv : prefixList x (m+n) = u++v := prefix_add x m n
  rw [huv]
  have he : stateEmissionMass M i (u++v) = a (futureVector M v) := by
    rw [stateEmissionMass_eq_coordinate, ← futureColumn_mulVec]
    rfl
  rw [he, ← sub_div]
  have hea : a (futureVector M v) - g (futureVector M v) =
      ((centeredWordOperator M π u) (pr (futureVector M v))).val i := by
    simp only [g,removeCentered,LinearMap.sub_apply,LinearMap.comp_apply,sub_sub_cancel]
    rfl
  rw [hea, abs_div, abs_of_pos (hP _)]
  have hEntry : |((centeredWordOperator M π u) (pr (futureVector M v))).val i| ≤
      Q u * (‖pr‖ * (C * P v)) := by
    calc
      _ ≤ ‖(centeredWordOperator M π u) (pr (futureVector M v))‖ := norm_le_pi_norm _ _
      _ ≤ Q u * ‖pr (futureVector M v)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Q u * (‖pr‖ * (C * P v)) := by
        exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm pr _).trans (mul_le_mul_of_nonneg_left (hCN v) pr.opNorm_nonneg))
          (centeredWordOperator M π u).opNorm_nonneg
  apply (div_le_iff₀ (hP _)).mpr
  calc
    _ ≤ Q u * (‖pr‖ * (C * P v)) := hEntry
    _ ≤ (Real.exp (-c*m) * P u) * (‖pr‖ * (C * P v)) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg pr.opNorm_nonneg (mul_nonneg hC (hP v).le))
    _ = (D*‖pr‖*C*Real.exp (-c*m)) * (P u*P v/D) := by
      field_simp [ne_of_gt (zero_lt_one.trans_le hD)]
    _ ≤ ε * P (u++v) :=
      mul_le_mul hmε.le (hQB u v)
        (div_nonneg (mul_nonneg (hP u).le (hP v).le) (zero_le_one.trans hD)) hε.le

end

end Agafonov.Algthermo.StorageGibbs
