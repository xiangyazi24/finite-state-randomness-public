module
public import Agafonov.Algthermo.Heads.FlagCountTail
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
@[expose] public section

/-!
# Upper tails for finite rows with bounded conditional hits

In the selector-cycle lag argument (§3.9.3), hit indicators can
depend on earlier indicators. If the next hit has mass at most a
fixed fraction of each earlier pattern, its base-two moment is
bounded by the usual product of one-step bounds.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Event of a specified history of membership in the hit sets. -/
def hitPattern {Ω : Type*} (E : ℕ → Set Ω) {n : ℕ} (w : Fin n → Bool) : Set Ω :=
  {x | ∀ i : Fin n, x ∈ E i.val ↔ w i = true}

private theorem hitPattern_snoc {Ω : Type*} (E : ℕ → Set Ω)
    {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    hitPattern E (Fin.snoc w b) = hitPattern E w ∩ (if b then E n else (E n)ᶜ) := by
  ext x
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using h i.castSucc
    · have H := h (Fin.last n)
      cases b <;> simpa using H
  · rintro ⟨h,he⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases b <;> simpa using he
    · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using h j

/-- A finite history of measurable events is measurable. -/
theorem measurableSet_hitPattern {Ω : Type*} [MeasurableSpace Ω] (E : ℕ → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) {n : ℕ} (w : Fin n → Bool) :
    MeasurableSet (hitPattern E w) := by
  have he : hitPattern E w = ⋂ i : Fin n, if w i then E i.val else (E i.val)ᶜ := by
    ext x
    simp only [hitPattern,Set.mem_ofPred_eq,Set.mem_iInter]
    apply forall_congr'
    intro i
    cases w i <;> simp
  rw [he]
  exact MeasurableSet.iInter (fun i => by
    cases h : w i
    · simpa only [h,Bool.false_eq_true,ite_false] using (hE i.val).compl
    · simpa only [h,ite_true] using hE i.val)

private theorem bandHitCount_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    bandHitCount (Fin.snoc w b) = bandHitCount w+b.toNat := by
  have he {N : ℕ} (v : Fin N → Bool) : bandHitCount v = ∑ i, (v i).toNat := by
    rw [bandHitCount,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases v i <;> rfl
  rw [he,he,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

private theorem hitPattern_mass_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i)) {n : ℕ} (w : Fin n → Bool) :
    μ (hitPattern E w ∩ (E n)ᶜ)+μ (hitPattern E w ∩ E n) = μ (hitPattern E w) := by
  have hdisj : Disjoint (hitPattern E w ∩ (E n)ᶜ) (hitPattern E w ∩ E n) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
  rw [← measure_union hdisj ((measurableSet_hitPattern E hE w).inter (hE n))]
  congr 1
  ext x
  simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
  constructor
  · exact fun h => h.elim And.left And.left
  · intro h
    by_cases hx : x ∈ E n
    · exact Or.inr ⟨h,hx⟩
    · exact Or.inl ⟨h,hx⟩

private theorem conditionalHitCount_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (p : ℝ≥0∞) (hrow : ∀ n (w : Fin n → Bool),
      μ (hitPattern E w ∩ E n) ≤ μ (hitPattern E w)*p) (n : ℕ) :
    (∑ w : Fin n → Bool, μ (hitPattern E w)*(2 : ℝ≥0∞)^bandHitCount w) ≤ (1+p)^n := by
  induction n with
  | zero =>
    have he (w : Fin 0 → Bool) : hitPattern E w = Set.univ := by
      ext x
      simp [hitPattern]
    have hc (w : Fin 0 → Bool) : bandHitCount w = 0 := by simp [bandHitCount]
    simp only [he,hc,measure_univ,pow_zero,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,pow_zero,one_nsmul,le_refl]
  | succ n ih =>
    let F (w : Fin (n+1) → Bool) := μ (hitPattern E w)*(2 : ℝ≥0∞)^bandHitCount w
    change (∑ w, F w) ≤ _
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F,Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ w : Fin n → Bool, ∑ b : Bool, F (Fin.snoc w b)) ≤ _
    calc
      _ ≤ ∑ w : Fin n → Bool, (μ (hitPattern E w)*(2 : ℝ≥0∞)^bandHitCount w)*(1+p) := by
        apply Finset.sum_le_sum
        intro w _
        rw [Fintype.sum_bool]
        simp only [F,hitPattern_snoc,bandHitCount_snoc,Bool.false_eq_true,ite_false,ite_true,
          Bool.toNat_false,Bool.toNat_true,Nat.add_zero,pow_succ]
        calc
          _ = (μ (hitPattern E w ∩ (E n)ᶜ)+μ (hitPattern E w ∩ E n)+
              μ (hitPattern E w ∩ E n))*(2 : ℝ≥0∞)^bandHitCount w := by
            rw [add_mul,add_mul]
            ring
          _ ≤ _ := by
            rw [hitPattern_mass_split μ E hE,mul_add,mul_one]
            calc
              _ ≤ (μ (hitPattern E w)+μ (hitPattern E w)*p)*(2 : ℝ≥0∞)^bandHitCount w :=
                by
                  have H := hrow n w
                  gcongr
              _ = _ := by rw [add_mul]; ac_rfl
      _ ≤ _ := by rw [← Finset.sum_mul,pow_succ]; gcongr

private theorem conditionalHitCount_negativeMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hrow : ∀ n (w : Fin n → Bool),
      μ (hitPattern E w)*ENNReal.ofReal p ≤ μ (hitPattern E w ∩ E n)) (n : ℕ) :
    (∑ w : Fin n → Bool, (μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w) ≤ (1-p/2)^n := by
  induction n with
  | zero =>
    have he (w : Fin 0 → Bool) : hitPattern E w = Set.univ := by ext x; simp [hitPattern]
    have hc (w : Fin 0 → Bool) : bandHitCount w = 0 := by simp [bandHitCount]
    simp only [he,hc,measure_univ,ENNReal.toReal_one,pow_zero,mul_one,Finset.sum_const,
      Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul,le_refl]
  | succ n ih =>
    let F (w : Fin (n+1) → Bool) := (μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w
    change (∑ w, F w) ≤ _
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp F,Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ w : Fin n → Bool, ∑ b : Bool, F (Fin.snoc w b)) ≤ _
    calc
      _ ≤ ∑ w : Fin n → Bool, ((μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w)*(1-p/2) := by
        apply Finset.sum_le_sum
        intro w _
        have H := congrArg ENNReal.toReal (hitPattern_mass_split μ E hE w)
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at H
        have H' := ENNReal.toReal_mono (measure_ne_top _ _) (hrow n w)
        rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at H'
        rw [Fintype.sum_bool]
        simp only [F,hitPattern_snoc,bandHitCount_snoc,Bool.false_eq_true,ite_false,ite_true,
          Bool.toNat_false,Bool.toNat_true,Nat.add_zero,pow_succ]
        have H'' := mul_le_mul_of_nonneg_right H' (show 0 ≤ (1/2 : ℝ)^bandHitCount w by positivity)
        have He := congrArg (fun a : ℝ => a*(1/2 : ℝ)^bandHitCount w) H
        nlinarith only [H'',He]
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith only [hp₁])

/-- A uniform lower conditional chance of a rejoining trial
gives an exponential lower-tail bound on the trial count. -/
theorem conditionalHitCount_lower_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (p : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hrow : ∀ n (w : Fin n → Bool),
      μ (hitPattern E w)*ENNReal.ofReal p ≤ μ (hitPattern E w ∩ E n)) (n K : ℕ) :
    μ {x | bandHitCount (fun i : Fin n => decide (x ∈ E i.val)) ≤ K} ≤
      ENNReal.ofReal ((1-p/2)^n*2^K) := by
  let B := (Finset.univ : Finset (Fin n → Bool)).filter (fun w => bandHitCount w ≤ K)
  have he : {x | bandHitCount (fun i : Fin n => decide (x ∈ E i.val)) ≤ K} = ⋃ w ∈ B, hitPattern E w := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,hitPattern,B,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact fun h => ⟨_,h,fun _ => by simp⟩
    · rintro ⟨w,hw,hx⟩
      have H : (fun i : Fin n => decide (x ∈ E i.val)) = w := by
        funext i
        cases hw' : w i <;> simp_all
      rwa [H]
  have hreal : (∑ w ∈ B, (μ (hitPattern E w)).toReal) ≤ (1-p/2)^n*2^K := by
    calc
      _ ≤ ∑ w ∈ B, (μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w*2^K := by
        apply Finset.sum_le_sum
        intro w hw
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_filter.mp hw).2
        have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w by positivity)
        convert h using 1
        rw [mul_assoc,← mul_pow,show ((1/2 : ℝ)*2) = 1 by norm_num,one_pow,mul_one]
      _ ≤ (∑ w : Fin n → Bool, (μ (hitPattern E w)).toReal*(1/2 : ℝ)^bandHitCount w)*2^K := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (conditionalHitCount_negativeMoment μ E hE p hp hp₁ hrow n) (by positivity)
  rw [he]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have H := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)] at H
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using H

/-- With the conditional pattern bound, the probability of at
least the prescribed number of hits has the exponential moment
bound times the reciprocal power at the threshold. -/
theorem conditionalHitCount_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (p : ℝ≥0∞) (hrow : ∀ n (w : Fin n → Bool),
      μ (hitPattern E w ∩ E n) ≤ μ (hitPattern E w)*p) (n K : ℕ) :
    μ {x | K ≤ bandHitCount (fun i : Fin n => decide (x ∈ E i.val))} ≤
      (1+p)^n*((2 : ℝ≥0∞)⁻¹)^K := by
  let W := (Finset.univ : Finset (Fin n → Bool)).filter (fun w => K ≤ bandHitCount w)
  have he : {x | K ≤ bandHitCount (fun i : Fin n => decide (x ∈ E i.val))} =
      ⋃ w ∈ W, hitPattern E w := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,hitPattern,W,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨(fun i => decide (x ∈ E i.val)),h,fun i => by simp⟩
    · rintro ⟨v,hv,h⟩
      have H : (fun i : Fin n => decide (x ∈ E i.val)) = v := by
        funext i
        cases hv' : v i <;> simp_all
      rwa [H]
  rw [he]
  calc
    _ ≤ ∑ w ∈ W, μ (hitPattern E w) := measure_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ W, μ (hitPattern E w)*(2 : ℝ≥0∞)^bandHitCount w*((2 : ℝ≥0∞)⁻¹)^K := by
      apply Finset.sum_le_sum
      intro w hw
      have h := (Finset.mem_filter.mp hw).2
      calc
        _ = μ (hitPattern E w)*(2 : ℝ≥0∞)^K*((2 : ℝ≥0∞)⁻¹)^K := by
          rw [mul_assoc,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,mul_one]
        _ ≤ _ := by
          gcongr
          norm_num
    _ ≤ ∑ w, μ (hitPattern E w)*(2 : ℝ≥0∞)^bandHitCount w*((2 : ℝ≥0∞)⁻¹)^K :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have H := conditionalHitCount_moment μ E hE p hrow n
      gcongr

/-- The same conditional row bound gives a tail of two to the
negative excess beyond twice the row mean bound. -/
theorem conditionalHitCount_tail_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (p : ℝ) (hp : 0 ≤ p) (hrow : ∀ n (w : Fin n → Bool),
      μ (hitPattern E w ∩ E n) ≤ μ (hitPattern E w)*ENNReal.ofReal p) (n : ℕ) (t : ℝ) :
    μ {x | 2*p*n+t ≤ (bandHitCount (fun i : Fin n => decide (x ∈ E i.val)) : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ)^(-t)) := by
  let K := ⌈(2*p*n+t : ℝ)⌉₊
  have hK : 2*p*(n : ℝ)+t ≤ (K : ℝ) := Nat.le_ceil _
  have he : {x | 2*p*n+t ≤ (bandHitCount (fun i : Fin n => decide (x ∈ E i.val)) : ℝ)} =
      {x | K ≤ bandHitCount (fun i : Fin n => decide (x ∈ E i.val))} := by
    ext x
    let D := bandHitCount (fun i : Fin n => decide (x ∈ E i.val))
    change 2*p*(n : ℝ)+t ≤ (D : ℝ) ↔ K ≤ D
    exact (show K ≤ D ↔ 2*p*(n : ℝ)+t ≤ (D : ℝ) from Nat.ceil_le).symm
  rw [he]
  apply (conditionalHitCount_tail μ E hE (ENNReal.ofReal p) hrow n K).trans
  have h₁ : 1+p ≤ (2 : ℝ)^(2*p) := by
    have hl : (1/2 : ℝ) ≤ Real.log 2 := by
      have H := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1/2 : ℝ))
      rw [one_div,Real.log_inv] at H
      linarith
    calc
      _ ≤ Real.exp p := by simpa only [add_comm p 1] using Real.add_one_le_exp p
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hl hp])
  have hR : (1+p)^n*(2 : ℝ)^(-(K : ℝ)) ≤ (2 : ℝ)^(-t) := by
    calc
      _ ≤ ((2 : ℝ)^(2*p))^n*(2 : ℝ)^(-(K : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
      _ = (2 : ℝ)^(2*p*n-(K : ℝ)) := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),sub_eq_add_neg]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hconvert : (1+ENNReal.ofReal p)^n*((2 : ℝ≥0∞)⁻¹)^K =
      ENNReal.ofReal ((1+p)^n*(2 : ℝ)^(-(K : ℝ))) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by norm_num) hp,ENNReal.ofReal_one,
      Real.rpow_neg (by norm_num),Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,ENNReal.inv_pow]
  rw [hconvert]
  exact ENNReal.ofReal_le_ofReal hR

/-- A row indexed by a finite type and the same row indexed by
its natural interval count the same hits. -/
theorem bandHitCount_decide_eq_range (P : ℕ → Prop) (n : ℕ) :
    bandHitCount (fun i : Fin n => decide (P i.val)) =
      ((Finset.range n).filter P).card := by
  unfold bandHitCount
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,
      decide_eq_true_eq.mp (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro i hi
    obtain ⟨hin,hP⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i,Finset.mem_range.mp hin⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true hP⟩,rfl⟩

end
end Agafonov.Algthermo.Heads
