module
public import Agafonov.Algthermo.Heads.SelectorClockBands
public import Agafonov.Algthermo.Heads.SelectorFreeDrift
@[expose] public section

/-!
# Uniform physical duration range for the paired free clocks

The relative-duration bands in *Selection-based multi-head
Kamae–Weiss* (§3.14.12) require only square-root-scale physical
range. Each local marginal is a uniform four-letter free walk.
Both marked clocks have the same underlying retained drift.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

/-- A finite test of either paired clock has the uniform four-letter
word bound, without any conditioning on the shared letters. -/
theorem selectorPairedWord_test_le {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (s : Fin q × Fin 2)
    (p : Bool) (n : ℕ) (P : List (Fin 2 × Fin 2) → Prop) :
    fairRootLaw SelectorPairedRoots {x | P (selectorPairedWord R s p x n)} ≤
      ENNReal.ofReal (Agafonov.wordProb (q := 4) n (fun w => P (List.ofFn (finProdFinEquiv.symm ∘ w)))) := by
  let W := (Finset.univ : Finset (Fin n → Fin 4)).filter (fun w => P (List.ofFn (finProdFinEquiv.symm ∘ w)))
  let word (w : Fin n → Fin 4) : List (Fin 2 × Fin 2) := List.ofFn ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm ∘ w)
  let C (w : Fin n → Fin 4) := {x : SelectorPairedRoots → Fin 2 | selectorPairedWord R s p x n = word w}
  have hcap : {x : SelectorPairedRoots → Fin 2 | P (selectorPairedWord R s p x n)} ⊆ ⋃ w ∈ W, C w := by
    intro x hx
    let u := selectorPairedWord R s p x n
    have hu : u.length = n := causalPairWord_length _ _ _ _
    let w (i : Fin n) : Fin 4 := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (u[i.val]'(hu.symm ▸ i.isLt))
    have hw : word w = u := by
      apply List.ext_getElem (by simp only [word,List.length_ofFn,hu])
      intro i _ _
      simp only [word,List.getElem_ofFn,Function.comp_apply,w,Equiv.symm_apply_apply]
    refine Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change P (word w)
      rw [hw]
      exact hx
    · change u = word w
      exact hw.symm
  have hmass (w : Fin n → Fin 4) : fairRootLaw SelectorPairedRoots (C w) = ((2 : ℝ≥0∞)⁻¹)^(2*n) := by
    have he : C w = {x | ∀ i, x (selectorPairedHistoryQueries R s p (word w) i) = causalPairQueryValues (word w) i} := by
      ext x
      change selectorPairedWord R s p x n = word w ↔ _
      have hn : (word w).length = n := List.length_ofFn
      rw [← hn,selectorPairedHistory_iff]
      rfl
    rw [he,fairRoot_injective_mass _ _ (selectorPairedHistory_injective R s p (word w))]
    simp only [Fintype.card_sum,Fintype.card_fin,word,List.length_ofFn,two_mul]
  calc
    _ ≤ ∑ w ∈ W, fairRootLaw SelectorPairedRoots (C w) := (measure_mono hcap).trans (measure_biUnion_finset_le _ _)
    _ = (W.card : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^(2*n) := by simp only [hmass,Finset.sum_const,nsmul_eq_mul]
    _ = _ := by
      unfold Agafonov.wordProb
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_natCast,ENNReal.inv_pow]
      have H : ((2 : ℝ≥0∞)⁻¹)^2 = (4 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.inv_pow]
        norm_num
      rw [pow_mul,H]
      rfl

/-- The classwise uniform retained-drift estimate for either of the
paired clock marginals. -/
theorem selectorPairedCount_drift_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (t : Fin q × Fin 2) (ht : t ∈ C) (haccept : R.accepts t.1 = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M B : ℝ, 0 ≤ M ∧ 0 < B ∧
      ∀ s ∈ C, ∀ p : Bool, ∀ n : ℕ, 0 < n → ∀ τ σ : ℝ, 0 < τ → |σ| ≤ 1 →
        fairRootLaw SelectorPairedRoots {x | τ+2*M < σ*((selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n)} ≤
          ENNReal.ofReal (Real.exp (-τ^2/(2*(n : ℝ)*B^2))) := by
  obtain ⟨δ,hδ,M,B,hM,hB,H⟩ := selectorFreeCount_drift_tail R C hC t ht haccept
  refine ⟨δ,hδ,M,B,hM,hB,?_⟩
  intro s hs p n hn τ σ hτ hσ
  exact (selectorPairedWord_test_le R s p n (fun w => τ+2*M < σ*((selectorFreeCount R s w : ℝ)-δ*n))).trans
    (ENNReal.ofReal_le_ofReal (H s hs n hn τ σ hτ hσ))

/-- With two counts equal at completed cuts, small marginal drift
errors force a small signed physical-duration difference. -/
theorem selectorClockWords_delta_le {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (k H : ℕ) (w : SelectorClockWords)
    (hw : selectorClockWordsValid R s k H w) (δ L : ℝ) (hδ : 0 < δ)
    (h₀ : |(selectorFreeCount R s.1 w.1 : ℝ)-δ*w.1.length| ≤ L)
    (h₁ : |(selectorFreeCount R s.2 w.2 : ℝ)-δ*w.2.length| ≤ L) :
    |(selectorClockWordsDelta w : ℝ)| ≤ 2*L/δ := by
  have hc₀ := ((selectorSharedStop_iff R s.1 false k w.1).mp hw.2.2.1).2
  have hc₁ := ((selectorSharedStop_iff R s.2 true k w.2).mp hw.2.2.2).2
  have hcount₀ := (selectorFreeReadState_vertex_count R s.1 false w.1).2
  have hcount₁ := (selectorFreeReadState_vertex_count R s.2 true w.2).2
  have he : selectorFreeCount R s.1 w.1 = selectorFreeCount R s.2 w.2 := by omega
  have he' : (selectorFreeCount R s.1 w.1 : ℝ) = selectorFreeCount R s.2 w.2 := by exact_mod_cast he
  apply (le_div_iff₀ hδ).mpr
  rw [← abs_of_nonneg hδ.le,← abs_mul]
  have ha : ((selectorClockWordsDelta w : ℝ)*δ) =
      ((selectorFreeCount R s.1 w.1 : ℝ)-δ*w.1.length)-((selectorFreeCount R s.2 w.2 : ℝ)-δ*w.2.length) := by
    simp only [selectorClockWordsDelta,Int.cast_sub,Int.cast_natCast]
    rw [he']
    ring
  rw [ha]
  have ht := abs_sub_le ((selectorFreeCount R s.1 w.1 : ℝ)-δ*w.1.length) 0
    ((selectorFreeCount R s.2 w.2 : ℝ)-δ*w.2.length)
  rw [sub_zero,zero_sub,abs_neg] at ht
  exact ht.trans (by linarith only [h₀,h₁])

/-- All local retained-count errors up to a finite horizon have a
uniform tail obtained from the marginal one-time estimates. -/
theorem selectorPairedCount_max_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (δ M B τ : ℝ) (hM : 0 ≤ M) (hB : 0 < B) (hτ : 0 < τ)
    (H : ℕ) (_ : 0 < H)
    (htail : ∀ n : ℕ, 0 < n → ∀ σ : ℝ, |σ| ≤ 1 →
      fairRootLaw SelectorPairedRoots {x | τ+2*M < σ*((selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n)} ≤
        ENNReal.ofReal (Real.exp (-τ^2/(2*(n : ℝ)*B^2)))) :
    fairRootLaw SelectorPairedRoots {x | ∃ n ≤ H,
      τ+2*M < |(selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n|} ≤
      (2*(H+1) : ℕ)*ENNReal.ofReal (Real.exp (-τ^2/(2*(H : ℝ)*B^2))) := by
  let μ := fairRootLaw SelectorPairedRoots
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let E (i : Fin (H+1) × Bool) : Set (SelectorPairedRoots → Fin 2) := {x | τ+2*M <
    sign i.2*((selectorFreeCount R s (selectorPairedWord R s p x i.1.val) : ℝ)-δ*i.1.val)}
  let c := ENNReal.ofReal (Real.exp (-τ^2/(2*(H : ℝ)*B^2)))
  have hsub : {x : SelectorPairedRoots → Fin 2 | ∃ n ≤ H,
      τ+2*M < |(selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n|} ⊆ ⋃ i, E i := by
    rintro x ⟨n,hn,hx⟩
    let e := (selectorFreeCount R s (selectorPairedWord R s p x n) : ℝ)-δ*n
    by_cases he : 0 ≤ e
    · refine Set.mem_iUnion.mpr ⟨(⟨n,by omega⟩,true),?_⟩
      change τ+2*M < sign true*e
      rw [abs_of_nonneg he] at hx
      simpa only [sign,ite_true,one_mul] using hx
    · refine Set.mem_iUnion.mpr ⟨(⟨n,by omega⟩,false),?_⟩
      change τ+2*M < sign false*e
      rw [abs_of_neg (lt_of_not_ge he)] at hx
      simpa only [sign,Bool.false_eq_true,ite_false,neg_one_mul] using hx
  have hrow (i : Fin (H+1) × Bool) : μ (E i) ≤ c := by
    by_cases hn : i.1.val = 0
    · have he : E i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        change τ+2*M < sign i.2*((selectorFreeCount R s (selectorPairedWord R s p x i.1.val) : ℝ)-δ*i.1.val) at hx
        rw [hn] at hx
        have hzero : selectorFreeCount R s (selectorPairedWord R s p x 0) = 0 := rfl
        simp only [hzero,Nat.cast_zero,mul_zero,sub_zero] at hx
        linarith
      rw [he,measure_empty]
      exact zero_le
    · have hsign : |sign i.2| ≤ 1 := by cases i.2 <;> norm_num [sign]
      have hpos : 0 < i.1.val := by omega
      refine (htail i.1.val hpos (sign i.2) hsign).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hD : 0 < 2*(i.1.val : ℝ)*B^2 := by positivity
      have hd : 2*(i.1.val : ℝ)*B^2 ≤ 2*(H : ℝ)*B^2 := by
        have hle : (i.1.val : ℝ) ≤ H := by exact_mod_cast (show i.1.val ≤ H by have hi := i.1.isLt; omega)
        gcongr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg τ) hD hd
  calc
    _ ≤ μ (⋃ i, E i) := measure_mono hsub
    _ ≤ ∑' i, μ (E i) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin (H+1) × Bool, c := tsum_le_tsum hrow
    _ = _ := by
      rw [tsum_fintype]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.mul_comm,c]

/-- The entire completed signed physical range is at most the common
retained-drift scale, except for the union of the two marginal tails. -/
theorem selectorPairedClock_range_tail {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (t : Fin q × Fin 2) (ht : t ∈ C) (haccept : R.accepts t.1 = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M B : ℝ, 0 ≤ M ∧ 0 < B ∧
      ∀ s : SelectorClockControls q, s.1 ∈ C → s.2 ∈ C → ∀ H : ℕ, 0 < H → ∀ τ : ℝ, 0 < τ →
      fairRootLaw SelectorPairedRoots {x | ∃ k : ℕ, ∃ w : SelectorClockWords,
        selectorClockWordsValid R s k H w ∧ 2*(τ+2*M)/δ < |(selectorClockWordsDelta w : ℝ)| ∧
        x ∈ selectorClockWordEvent R s w} ≤
        (4*(H+1) : ℕ)*ENNReal.ofReal (Real.exp (-τ^2/(2*(H : ℝ)*B^2))) := by
  obtain ⟨δ,hδ,M,B,hM,hB,htail⟩ := selectorPairedCount_drift_tail R C hC t ht haccept
  refine ⟨δ,hδ,M,B,hM,hB,?_⟩
  intro s hs ht H hH τ hτ
  let E (p : Bool) := {x : SelectorPairedRoots → Fin 2 | ∃ n ≤ H, τ+2*M <
    |(selectorFreeCount R (if p then s.2 else s.1) (selectorPairedWord R (if p then s.2 else s.1) p x n) : ℝ)-δ*n|}
  have hsub : {x : SelectorPairedRoots → Fin 2 | ∃ k : ℕ, ∃ w : SelectorClockWords,
      selectorClockWordsValid R s k H w ∧ 2*(τ+2*M)/δ < |(selectorClockWordsDelta w : ℝ)| ∧
      x ∈ selectorClockWordEvent R s w} ⊆ E false ∪ E true := by
    rintro x ⟨k,w,hw,hdelta,hx⟩
    by_contra hn
    have h₀ : |(selectorFreeCount R s.1 w.1 : ℝ)-δ*w.1.length| ≤ τ+2*M := by
      by_contra! he
      apply hn
      left
      refine ⟨w.1.length,hw.1,?_⟩
      simpa only [Bool.false_eq_true,ite_false,hx.1] using he
    have h₁ : |(selectorFreeCount R s.2 w.2 : ℝ)-δ*w.2.length| ≤ τ+2*M := by
      by_contra! he
      apply hn
      right
      refine ⟨w.2.length,hw.2.1,?_⟩
      simpa only [ite_true,hx.2] using he
    exact (not_lt_of_ge (selectorClockWords_delta_le R s k H w hw δ (τ+2*M) hδ h₀ h₁)) hdelta
  have h₀ := selectorPairedCount_max_tail R s.1 false δ M B τ hM hB hτ H hH
    (fun n hn σ hσ => htail s.1 hs false n hn τ σ hτ hσ)
  have h₁ := selectorPairedCount_max_tail R s.2 true δ M B τ hM hB hτ H hH
    (fun n hn σ hσ => htail s.2 ht true n hn τ σ hτ hσ)
  calc
    _ ≤ fairRootLaw SelectorPairedRoots (E false ∪ E true) := measure_mono hsub
    _ ≤ fairRootLaw SelectorPairedRoots (E false)+fairRootLaw SelectorPairedRoots (E true) := measure_union_le _ _
    _ ≤ _ := by
      have hh := add_le_add h₀ h₁
      refine hh.trans_eq ?_
      push_cast
      ring

end
end Agafonov.Algthermo.Heads
