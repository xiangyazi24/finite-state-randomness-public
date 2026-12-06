module
public import Agafonov.Algthermo.Heads.BlindFiniteExperiment
public import Agafonov.Algthermo.Heads.BlindUniformDraws
public import Agafonov.MatrixNormality.UniformWordConcentration
@[expose] public section

/-!
# Centered target fluctuation in the blind stage

For the restricted blind separator (§2.5), the emitted sign
minus its pre-read mean has zero conditional sum and absolute
value at most two. Multiplying by a bounded pre-read test
coefficient gives the finite-word concentration bound.
-/

namespace Agafonov.Algthermo.Heads

open Agafonov Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

def blindCenteredStep {d : ℕ} (k : ℕ) (choice : List (Fin 2) → Option (Fin 2))
    (coeff : List (Fin 2) → ℝ) (s : List (Fin 2) × ℝ) (a : Fin (2*d)) : List (Fin 2) × ℝ :=
  let b := blindNoisyStep choice s.1 (blindUniformDraw k a)
  let V := bitSign b-blindNoisySignMean ((k : ℝ)/d) (choice s.1)
  (s.1++[b],s.2+coeff s.1*V)

/-- Emitted target and centered score in order of the primitive
draws. The score at a step sees only the earlier emitted letters
when computing its mean and coefficient. -/
def blindCenteredTrace {d : ℕ} (k : ℕ) (choice : List (Fin 2) → Option (Fin 2))
    (coeff : List (Fin 2) → ℝ) (v : List (Fin (2*d))) : List (Fin 2) × ℝ :=
  v.foldl (blindCenteredStep k choice coeff) ([],0)

/-- The centered trace emits the same causal word used in the
finite guarded likelihood. Its accumulated score is the sum of
the actual centered increments on that word's earlier prefixes. -/
theorem blindCenteredTrace_eq_emit {d : ℕ} (k : ℕ) (choice : List (Fin 2) → Option (Fin 2))
    (coeff : List (Fin 2) → ℝ) (v : ℕ → Fin (2*d)) (n : ℕ) :
    let draw := fun i => blindUniformDraw k (v i)
    let word := causalEmitWord (blindNoisyStep choice) draw
    let reward (i : ℕ) := coeff (word i)*(bitSign (blindNoisyStep choice (word i) (draw i))-
      blindNoisySignMean ((k : ℝ)/d) (choice (word i)))
    blindCenteredTrace k choice coeff (prefixList v n) = (word n,∑ i ∈ Finset.range n, reward i) := by
  intro draw word reward
  induction n with
  | zero => simp [blindCenteredTrace,prefix_zero,word,causalEmitWord]
  | succ n ih =>
    rw [AdaptiveMultiheadGambler.prefixList_snoc']
    unfold blindCenteredTrace
    rw [List.foldl_append]
    change blindCenteredStep k choice coeff (blindCenteredTrace k choice coeff (prefixList v n)) (v n) = _
    rw [ih,Finset.sum_range_succ]
    rfl

private theorem blindSign_abs (a : Fin 2) : |bitSign a| = 1 := by
  fin_cases a <;> norm_num [bitSign]

private theorem blindNoisyMean_abs_le {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (s : Option (Fin 2)) :
    |blindNoisySignMean ((k : ℝ)/d) s| ≤ 1 := by
  cases s with
  | none => norm_num [blindNoisySignMean]
  | some a =>
      have hp : 0 ≤ (k : ℝ)/(d : ℝ) := by positivity
      simp only [blindNoisySignMean,Option.elim_some,abs_mul,abs_of_nonneg hp,blindSign_abs,mul_one]
      exact (div_le_one (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr hk)

/-- A bounded coefficient test on the actual noisy target
obeys the centered upper tail under uniform primitive draws. -/
theorem blindCenteredTrace_upper_tail {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (choice : List (Fin 2) → Option (Fin 2)) (coeff : List (Fin 2) → ℝ)
    (hcoeff : ∀ u, |coeff u| ≤ 1) (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b) :
    wordProb (q := 2*d) n (fun v => b < (blindCenteredTrace k choice coeff (List.ofFn v)).2) ≤
      Real.exp (-b^2/(8*(n : ℝ))) := by
  let D (u : List (Fin (2*d))) := (blindCenteredTrace k choice coeff u).2
  have hsnoc (u : List (Fin (2*d))) (a : Fin (2*d)) :
      D (u++[a]) = D u+coeff (blindCenteredTrace k choice coeff u).1*
        (bitSign (blindNoisyStep choice (blindCenteredTrace k choice coeff u).1 (blindUniformDraw k a))-
          blindNoisySignMean ((k : ℝ)/d) (choice (blindCenteredTrace k choice coeff u).1)) := by
    unfold D blindCenteredTrace
    rw [List.foldl_append]
    rfl
  have hD : IsWordSupermartingale D := by
    intro u
    simp_rw [hsnoc]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,blindUniformDraw_centered hd hk,mul_zero,add_zero]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_rfl
  have hinc (u : List (Fin (2*d))) (a : Fin (2*d)) : |D (u++[a])-D u| ≤ 2 := by
    rw [hsnoc,add_sub_cancel_left,abs_mul]
    refine (mul_le_mul_of_nonneg_right (hcoeff _) (abs_nonneg _)).trans ?_
    rw [one_mul]
    have H := abs_sub_le (bitSign (blindNoisyStep choice (blindCenteredTrace k choice coeff u).1
      (blindUniformDraw k a))) 0 (blindNoisySignMean ((k : ℝ)/d) (choice (blindCenteredTrace k choice coeff u).1))
    simp only [sub_zero,zero_sub,abs_neg,blindSign_abs] at H
    exact H.trans (by linarith only [blindNoisyMean_abs_le hd hk (choice (blindCenteredTrace k choice coeff u).1)])
  have H := wordSupermartingale_azuma (Nat.mul_pos (by decide : 0 < 2) hd) D hD (fun _ => 2)
    (fun _ => by norm_num) hinc n hn b hb
  have hsum : (2 : ℝ)*(∑ _i ∈ Finset.range n, (2 : ℝ)^2) = 8*(n : ℝ) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  have hD₀ : D [] = 0 := rfl
  rw [hD₀,hsum] at H
  simpa only [D,sub_zero] using H

private theorem blindCenteredTrace_neg {d : ℕ} (k : ℕ) (choice : List (Fin 2) → Option (Fin 2))
    (coeff : List (Fin 2) → ℝ) (v : List (Fin (2*d))) :
    (blindCenteredTrace k choice (fun u => -coeff u) v).2 =
      -(blindCenteredTrace k choice coeff v).2 := by
  have H (u : List (Fin 2)) (r : ℝ) :
      v.foldl (blindCenteredStep k choice (fun u => -coeff u)) (u,-r) =
        ((v.foldl (blindCenteredStep k choice coeff) (u,r)).1,
          -(v.foldl (blindCenteredStep k choice coeff) (u,r)).2) := by
    induction v generalizing u r with
    | nil => rfl
    | cons a v ih =>
      simp only [List.foldl_cons,blindCenteredStep,neg_mul]
      rw [show -r + -(coeff u*(bitSign (blindNoisyStep choice u (blindUniformDraw k a))-
        blindNoisySignMean ((k : ℝ)/d) (choice u))) =
        -(r+coeff u*(bitSign (blindNoisyStep choice u (blindUniformDraw k a))-
        blindNoisySignMean ((k : ℝ)/d) (choice u))) by ring]
      exact ih _ _
  simpa only [blindCenteredTrace,neg_zero] using congrArg Prod.snd (H [] 0)

/-- A uniformly sampled finite primitive vector has a centered
maximal tail over all of its prefixes. -/
theorem blindCenteredTrace_max_tail {d k : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (choice : List (Fin 2) → Option (Fin 2)) (coeff : List (Fin 2) → ℝ)
    (hcoeff : ∀ u, |coeff u| ≤ 1) (L : ℕ) (b : ℝ) (hb : 0 < b) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    finiteUniformLaw (Fin L → Fin (2*d)) {v | ∃ n ≤ L,
      b < |(blindCenteredTrace k choice coeff ((List.ofFn v).take n)).2|} ≤
      (2*(L+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (Real.exp (-b^2/(8*(L : ℝ)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  let μ := finiteUniformLaw (Fin L → Fin (2*d))
  let Q := ENNReal.ofReal (Real.exp (-b^2/(8*(L : ℝ))))
  let E (n : Fin (L+1)) : Set (Fin L → Fin (2*d)) :=
    {v | b < |(blindCenteredTrace k choice coeff ((List.ofFn v).take n.val)).2|}
  have hrow (f : List (Fin 2) → ℝ) (hf : ∀ u, |f u| ≤ 1) (n : ℕ) (hn : n ≤ L) :
      μ {v | b < (blindCenteredTrace k choice f ((List.ofFn v).take n)).2} ≤ Q := by
    by_cases hz : n = 0
    · subst n
      have he : {v : Fin L → Fin (2*d) | b < (blindCenteredTrace k choice f ((List.ofFn v).take 0)).2} = ∅ := by
        ext v
        simp [blindCenteredTrace,hb.not_gt]
      rw [he,measure_empty]
      exact zero_le
    · let addr (i : Fin n) : Fin L := ⟨i.val,i.isLt.trans_le hn⟩
      let read (v : Fin L → Fin (2*d)) (i : Fin n) := v (addr i)
      have haddr : Function.Injective addr := by
        intro i j he
        apply Fin.ext
        exact congrArg (fun q : Fin L => q.val) he
      have hr := finiteUniform_vector_projection (A := Fin (2*d)) addr haddr
      have he (v : Fin L → Fin (2*d)) : (List.ofFn v).take n = List.ofFn (read v) := by
        apply List.ext_getElem
        · simp [List.length_take,min_eq_left hn]
        · intro i hi₀ hi₁
          simp [List.getElem_take,read,addr]
      have hset : {v : Fin L → Fin (2*d) | b < (blindCenteredTrace k choice f ((List.ofFn v).take n)).2} =
        read ⁻¹' {v | b < (blindCenteredTrace k choice f (List.ofFn v)).2} := by ext v; simp only [Set.mem_ofPred_eq,Set.mem_preimage,he]
      rw [hset,← Measure.map_apply hr.measurable (Set.toFinite _).measurableSet,hr.map_eq,
        finiteUniform_wordProb (by omega)]
      apply ENNReal.ofReal_le_ofReal
      refine (blindCenteredTrace_upper_tail hd hk choice f hf n (by omega) b hb).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)))
  have he (n : Fin (L+1)) : μ (E n) ≤ Q+Q := by
    let A := {v : Fin L → Fin (2*d) | b < (blindCenteredTrace k choice coeff ((List.ofFn v).take n.val)).2}
    let B := {v : Fin L → Fin (2*d) | b < (blindCenteredTrace k choice (fun u => -coeff u) ((List.ofFn v).take n.val)).2}
    have hsub : E n ⊆ A∪B := by
      intro v hv
      change b < |(blindCenteredTrace k choice coeff ((List.ofFn v).take n.val)).2| at hv
      rcases le_or_gt 0 (blindCenteredTrace k choice coeff ((List.ofFn v).take n.val)).2 with hp|hp
      · exact Or.inl (by simpa only [A,Set.mem_ofPred_eq,abs_of_nonneg hp] using hv)
      · exact Or.inr (by simpa only [B,Set.mem_ofPred_eq,blindCenteredTrace_neg,abs_of_neg hp] using hv)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      (hrow coeff hcoeff n.val (Nat.le_of_lt_succ n.isLt))
      (hrow (fun u => -coeff u) (fun u => by simpa only [abs_neg] using hcoeff u) n.val (Nat.le_of_lt_succ n.isLt))))
  have hsub : {v : Fin L → Fin (2*d) | ∃ n ≤ L, b < |(blindCenteredTrace k choice coeff ((List.ofFn v).take n)).2|} ⊆ ⋃ n, E n := by
    rintro v ⟨n,hn,hv⟩
    exact Set.mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le hn⟩,hv⟩
  calc
    _ ≤ ∑ n, μ (E n) := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _n : Fin (L+1), (Q+Q) := Finset.sum_le_sum (fun i _ => he i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← two_mul Q]
      change (↑(L+1 : ℕ) : ℝ≥0∞)*(2*Q) = 2*(↑(L+1 : ℕ) : ℝ≥0∞)*Q
      ac_rfl

end
end Agafonov.Algthermo.Heads
