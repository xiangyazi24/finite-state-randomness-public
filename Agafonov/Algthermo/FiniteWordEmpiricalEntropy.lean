module
public import Agafonov.Algthermo.PushdownConditionalEntropy
@[expose] public section

/-! Finite sample entropy, empirical conditioning, and weighted descriptions. -/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

theorem sampleLaw_nonneg {A I : Type*}
    (S : Finset I) (obs : I → A) (a : A) :
    0 ≤ kernelSampleLaw S obs a := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem empirical_sampleLaw_sum_on {A I : Type*}
    (S : Finset I) (hS : S.Nonempty) (obs : I → A)
    (T : Finset A) (hT : ∀ i ∈ S, obs i ∈ T) :
    ∑ a ∈ T, kernelSampleLaw S obs a = 1 := by
  classical
  have hm : (S : Set I).MapsTo obs (T : Set A) := fun i hi => hT i hi
  have hc := Finset.card_eq_sum_card_fiberwise hm
  have hr : (∑ a ∈ T, ((S.filter (fun i => obs i = a)).card : ℝ)) =
      (S.card : ℝ) := by exact_mod_cast hc.symm
  unfold kernelSampleLaw
  rw [← Finset.sum_div, hr]
  exact div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')

theorem sampleLaw_sum {A I : Type*} [Fintype A]
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) :
    ∑ a, kernelSampleLaw S obs a = 1 := by
  classical
  exact empirical_sampleLaw_sum_on S hS obs Finset.univ (fun _ _ => Finset.mem_univ _)

theorem sampleLaw_support {A I : Type*}
    (S : Finset I) (obs : I → A) (a : A)
    (ha : 0 < kernelSampleLaw S obs a) :
    ∃ i ∈ S, obs i = a := by
  classical
  let J := S.filter (fun i => obs i = a)
  have hj : 0 < J.card := by
    by_cases h : 0 < J.card
    · exact h
    · have hz : J.card = 0 := by omega
      change 0 < (J.card : ℝ) / (S.card : ℝ) at ha
      rw [hz, Nat.cast_zero, zero_div] at ha
      exact (lt_irrefl _ ha).elim
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hj
  obtain ⟨hiS, hobs⟩ := Finset.mem_filter.mp hi
  exact ⟨i, hiS, hobs⟩

def empiricalSurprisal {I A : Type*}
    (S : Finset I) (obs : I → A) : ℝ := by
  classical
  exact
    (∑ i ∈ S,
      logBits ((S.card : ℝ) /
        ((S.filter (fun j => obs j = obs i)).card : ℝ))) /
      (S.card : ℝ)

private theorem empirical_law_pos_at {A I : Type*}
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) (i : I)
    (hi : i ∈ S) : 0 < kernelSampleLaw S obs (obs i) := by
  classical
  unfold kernelSampleLaw
  exact div_pos
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩))
    (Nat.cast_pos.mpr hS.card_pos)

private theorem empirical_average_log_on {A I : Type*}
    (S : Finset I) (obs : I → A) (T : Finset A)
    (hT : ∀ i ∈ S, obs i ∈ T) (v : A → ℝ) :
    (∑ i ∈ S, Real.log (v (obs i))) / (S.card : ℝ) =
      ∑ a ∈ T, kernelSampleLaw S obs a * Real.log (v a) := by
  classical
  unfold kernelSampleLaw
  calc
    _ = (∑ a ∈ T, ∑ _i ∈ S.filter (fun i => obs i = a),
        Real.log (v a)) / (S.card : ℝ) := by
      exact congrArg (fun z : ℝ => z / (S.card : ℝ))
        (Finset.sum_fiberwise_of_maps_to' hT (fun a => Real.log (v a))).symm
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

private theorem empirical_average_inverse_log {I : Type*}
    (S : Finset I) (v : I → ℝ) (hv : ∀ i ∈ S, 0 < v i) :
    (∑ i ∈ S, logBits (1 / v i)) / (S.card : ℝ) =
      -((∑ i ∈ S, Real.log (v i)) / (S.card : ℝ)) / Real.log 2 := by
  classical
  have hlog (i : I) (hi : i ∈ S) :
      logBits (1 / v i) = -Real.log (v i) / Real.log 2 := by
    unfold logBits
    rw [Real.log_div one_ne_zero (hv i hi).ne', Real.log_one, zero_sub]
  rw [Finset.sum_congr rfl hlog, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring

private theorem empirical_surprisal_average {I A : Type*}
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) :
    empiricalSurprisal S obs =
      -((∑ i ∈ S, Real.log (kernelSampleLaw S obs (obs i))) /
        (S.card : ℝ)) / Real.log 2 := by
  classical
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hlog (i : I) (hi : i ∈ S) :
      logBits ((S.card : ℝ) /
        ((S.filter (fun j => obs j = obs i)).card : ℝ)) =
      logBits (1 / kernelSampleLaw S obs (obs i)) := by
    have hc : (0 : ℝ) < (S.filter (fun j => obs j = obs i)).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)
    unfold kernelSampleLaw
    congr 1
    field_simp [hn.ne', hc.ne']
  unfold empiricalSurprisal
  rw [Finset.sum_congr rfl hlog]
  exact empirical_average_inverse_log S (fun i => kernelSampleLaw S obs (obs i))
    (empirical_law_pos_at S hS obs)

theorem empiricalSurprisal_eq_finite_entropy
    {I A : Type*} [Fintype A]
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) :
    empiricalSurprisal S obs =
      -(∑ a : A, kernelSampleLaw S obs a *
        Real.log (kernelSampleLaw S obs a)) / Real.log 2 := by
  classical
  rw [empirical_surprisal_average S hS obs,
    empirical_average_log_on S obs Finset.univ (fun _ _ => Finset.mem_univ _)
      (kernelSampleLaw S obs)]

private theorem empirical_surprisal_le_score {I A : Type*}
    (S : Finset I) (hS : S.Nonempty) (obs : I → A)
    (T : Finset A) (hT : ∀ i ∈ S, obs i ∈ T)
    (v : A → ℝ) (hv : ∀ a, 0 ≤ v a)
    (hvsum : ∑ a ∈ T, v a ≤ 1)
    (score : I → ℝ) (hscore : ∀ i ∈ S, 0 < score i)
    (hrow : ∀ i ∈ S, score i ≤ v (obs i)) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S, logBits (1 / score i)) / (S.card : ℝ) := by
  classical
  let p (a : A) := kernelSampleLaw S obs a
  have hp (a : A) : 0 ≤ p a := sampleLaw_nonneg S obs a
  have hs (a : A) (ha : 0 < p a) : 0 < v a := by
    obtain ⟨i, hi, he⟩ := sampleLaw_support S obs a ha
    rw [← he]
    exact (hscore i hi).trans_le (hrow i hi)
  have hpSum : ∑ a ∈ T, p a = 1 :=
    empirical_sampleLaw_sum_on S hS obs T hT
  have hpoint (a : A) :
      p a * Real.log (v a) ≤ p a * Real.log (p a) + (v a - p a) := by
    have hg := Agafonov.gibbsGap_nonneg (hp a) (hv a) (hs a)
    have hd : p a - v a ≤ p a * (Real.log (p a) - Real.log (v a)) :=
      sub_nonneg.mp hg
    calc
      _ = p a * Real.log (p a) + (v a - p a) +
          (p a - v a - p a * (Real.log (p a) - Real.log (v a))) := by ring
      _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hd)
  have hg : (∑ a ∈ T, p a * Real.log (v a)) ≤
      ∑ a ∈ T, p a * Real.log (p a) := by
    calc
      _ ≤ ∑ a ∈ T, (p a * Real.log (p a) + (v a - p a)) :=
        Finset.sum_le_sum (fun a _ => hpoint a)
      _ = (∑ a ∈ T, p a * Real.log (p a)) + ((∑ a ∈ T, v a) - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpSum]
      _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hvsum)
  have hb : (∑ i ∈ S, Real.log (score i)) / (S.card : ℝ) ≤
      (∑ i ∈ S, Real.log (p (obs i))) / (S.card : ℝ) := by
    calc
      _ ≤ (∑ i ∈ S, Real.log (v (obs i))) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum (fun i hi => Real.log_le_log (hscore i hi) (hrow i hi)))
          (Nat.cast_nonneg _)
      _ = ∑ a ∈ T, p a * Real.log (v a) :=
        empirical_average_log_on S obs T hT v
      _ ≤ ∑ a ∈ T, p a * Real.log (p a) := hg
      _ = _ := (empirical_average_log_on S obs T hT p).symm
  rw [empirical_surprisal_average S hS obs, empirical_average_inverse_log S score hscore]
  exact div_le_div_of_nonneg_right (neg_le_neg hb) (Real.log_nonneg (by norm_num))

theorem empiricalSurprisal_le_description_cost
    {I A D : Type*} [Fintype D]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (description : I → D)
    (decode : D → Option A) (weight : D → ℝ)
    (hweight : ∀ d, 0 ≤ weight d)
    (hsum : ∑ d : D, weight d ≤ 1)
    (hdecode : ∀ i ∈ S,
      decode (description i) = some (obs i))
    (hpos : ∀ i ∈ S, 0 < weight (description i)) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S, logBits (1/weight (description i))) /
        (S.card : ℝ) := by
  classical
  let T := S.image obs
  let v (a : A) := ∑ d ∈ (Finset.univ : Finset D).filter (fun d => decode d = some a),
    weight d
  have hT (i : I) (hi : i ∈ S) : obs i ∈ T := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hv (a : A) : 0 ≤ v a := Finset.sum_nonneg (fun d _ => hweight d)
  have hrow (i : I) (hi : i ∈ S) : weight (description i) ≤ v (obs i) :=
    Finset.single_le_sum (fun d _ => hweight d)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdecode i hi⟩)
  have hinj : Set.InjOn (some : A → Option A) (T : Set A) := by
    intro a _ b _ hab
    exact Option.some.inj hab
  have hvsum : ∑ a ∈ T, v a ≤ 1 := by
    calc
      (∑ a ∈ T, v a) =
          ∑ b ∈ T.image (some : A → Option A),
            ∑ d ∈ (Finset.univ : Finset D).filter (fun d => decode d = b), weight d := by
        unfold v
        rw [Finset.sum_image hinj]
      _ = ∑ d ∈ (Finset.univ : Finset D).filter
          (fun d => decode d ∈ T.image (some : A → Option A)), weight d :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ ≤ ∑ d : D, weight d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => hweight d)
      _ ≤ 1 := hsum
  exact empirical_surprisal_le_score S hS obs T hT v hv hvsum
    (fun i => weight (description i)) hpos hrow

theorem sampleKernel_entropy_label_bound
    {A C D I : Type*} [Fintype A] [Fintype C]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (state : I → C) (label : I → D)
    (K : C → D → A → ℝ)
    (hK : ∀ c d a, 0 ≤ K c d a)
    (hKsum : ∀ c d, ∑ a : A, K c d a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < K (state i) (label i) (obs i)) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S,
        logBits (1/K (state i) (label i) (obs i))) /
          (S.card : ℝ) +
        logBits (Fintype.card C : ℝ) +
        empiricalSurprisal S label := by
  classical
  let T := S.image label
  let p (d : D) := kernelSampleLaw S label d
  let U := (Finset.univ : Finset C) ×ˢ T
  let st (i : I) := (state i, label i)
  let wt (c : C × D) := p c.2 / (Fintype.card C : ℝ)
  let L (c : C × D) (a : A) := K c.1 c.2 a
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hcNat : 0 < Fintype.card C := by
    obtain ⟨i, _⟩ := hS
    exact Fintype.card_pos_iff.mpr ⟨state i⟩
  have hc : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr hcNat
  have hT (i : I) (hi : i ∈ S) : label i ∈ T := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hpSum : ∑ d ∈ T, p d = 1 := empirical_sampleLaw_sum_on S hS label T hT
  have hwSum : ∑ c ∈ U, wt c ≤ 1 := by
    apply le_of_eq
    unfold U wt
    rw [Finset.sum_product]
    simp only [← Finset.sum_div, hpSum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact div_self hc.ne'
  have hst (i : I) (hi : i ∈ S) : st i ∈ U :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hT i hi⟩
  have hwn (c : C × D) : 0 ≤ wt c :=
    div_nonneg (sampleLaw_nonneg S label c.2) hc.le
  have hpPos (i : I) (hi : i ∈ S) : 0 < p (label i) :=
    empirical_law_pos_at S hS label i hi
  have hwPos (i : I) (hi : i ∈ S) : 0 < wt (st i) :=
    div_pos (hpPos i hi) hc
  have h := sampleKernel_entropy_le_weighted S hS obs st U wt L hst
    (fun c _ => hwn c) hwSum (fun c a => hK c.1 c.2 a)
    (fun c => hKsum c.1 c.2)
    (fun i hi => mul_pos (hwPos i hi) (hpos i hi))
  rw [← empiricalSurprisal_eq_finite_entropy S hS obs] at h
  have hlogs :
      (∑ i ∈ S, Real.log (wt (st i) * L (st i) (obs i))) =
        (∑ i ∈ S, Real.log (K (state i) (label i) (obs i))) +
        (∑ i ∈ S, Real.log (p (label i))) -
        (S.card : ℝ) * Real.log (Fintype.card C : ℝ) := by
    calc
      _ = ∑ i ∈ S, (Real.log (K (state i) (label i) (obs i)) +
          Real.log (p (label i)) - Real.log (Fintype.card C : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        change Real.log ((p (label i) / (Fintype.card C : ℝ)) *
          K (state i) (label i) (obs i)) = _
        rw [Real.log_mul (div_pos (hpPos i hi) hc).ne' (hpos i hi).ne',
          Real.log_div (hpPos i hi).ne' hc.ne']
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine h.trans_eq ?_
  rw [hlogs, empirical_average_inverse_log S
    (fun i => K (state i) (label i) (obs i)) hpos,
    empirical_surprisal_average S hS label]
  change -((∑ i ∈ S, Real.log (K (state i) (label i) (obs i))) +
      (∑ i ∈ S, Real.log (kernelSampleLaw S label (label i))) -
      (S.card : ℝ) * Real.log (Fintype.card C : ℝ)) /
      (S.card : ℝ) / Real.log 2 = _
  unfold logBits
  field_simp [hn.ne', (show Real.log (2 : ℝ) ≠ 0 from (Real.log_pos (by norm_num)).ne')]
  ring

private theorem empirical_rangeWordCount {A : Type*} [DecidableEq A] [BEq A] [LawfulBEq A]
    (f : ℕ → A) (N : ℕ) (a : A) :
    ((List.range N).map f).count a =
      ((Finset.range N).filter fun i => f i = a).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    have hnot : N ∉ (Finset.range N).filter (fun i => f i = a) := by simp
    by_cases he : f N = a <;> simp [he, hnot, Nat.add_comm]

-- Require lawful Boolean equality so that List.count counts the actual equality fibers.
theorem empiricalSurprisal_range_eq_list_count
    {A : Type*} [DecidableEq A] [BEq A] [LawfulBEq A] (f : ℕ → A) (N : ℕ) :
    empiricalSurprisal (Finset.range N) f =
      (∑ i ∈ Finset.range N,
        logBits ((N : ℝ) /
          (((List.range N).map f).count (f i) : ℝ))) /
        (N : ℝ) := by
  classical
  unfold empiricalSurprisal
  rw [Finset.card_range]
  apply congrArg (fun z : ℝ => z / (N : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  rw [@empirical_rangeWordCount A (Classical.decEq A) _ _ f N (f i)]

theorem segmentEntropy_eq_empiricalSurprisal
    (G : PushdownGambler) (w : Word) (k N : ℕ) :
    segmentEntropy G w k N =
      empiricalSurprisal (Finset.range N) (consumedSegment G w k) := by
  exact (empiricalSurprisal_range_eq_list_count (consumedSegment G w k) N).symm

private theorem empirical_surprisal_injective {I A B : Type*}
    (S : Finset I) (obs : I → A) (f : A → B) (hf : Function.Injective f) :
    empiricalSurprisal S (fun i => f (obs i)) = empiricalSurprisal S obs := by
  classical
  have he (i : I) : S.filter (fun j => f (obs j) = f (obs i)) =
      S.filter (fun j => obs j = obs i) := by
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hh⟩
      exact ⟨hj, hf hh⟩
    · rintro ⟨hj, hh⟩
      exact ⟨hj, congrArg f hh⟩
  unfold empiricalSurprisal
  simp only [he]

private theorem empirical_aligned_law (x : Tape) (k N : ℕ) (hN : 1 ≤ N)
    (a : Fin (Fintype.card (Fin k → Bit))) :
    kernelSampleLaw (Finset.range N)
      (fun i => (blockWordEquiv 2 k).symm (fun j : Fin k => x (i*k+j.val))) a =
      (empiricalBlockLaw x k (N-1)).prob a := by
  classical
  let e := blockWordEquiv 2 k
  let obs : ℕ → Fin (Fintype.card (Fin k → Bit)) :=
    fun i => e.symm (fun j : Fin k => x (i*k+j.val))
  have hinj : Function.Injective (fun u : Fin k → Bit => List.ofFn u) := by
    intro u v h
    exact List.ofFn_inj.mp h
  have hcount :
      stepBlockCount x (List.ofFn (e a)) k 0 N =
        ((Finset.range N).filter (fun i => obs i = a)).card := by
    unfold stepBlockCount
    calc
      _ = ∑ i ∈ Finset.range N, if obs i = a then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have he : prefixList (fun j => x (i*k+j)) k = List.ofFn (e a) ↔
            obs i = a := by
          change List.ofFn (fun j : Fin k => x (i*k+j.val)) = List.ofFn (e a) ↔
            e.symm (fun j : Fin k => x (i*k+j.val)) = a
          constructor
          · intro h
            rw [hinj h,Equiv.symm_apply_apply]
          · intro h
            exact congrArg List.ofFn ((e.apply_symm_apply _).symm.trans (congrArg e h))
        simp only [blockIndicator,Nat.zero_add,List.length_ofFn]
        by_cases h : obs i = a
        · simp [he.mpr h,h]
        · have hn : prefixList (fun j => x (i*k+j)) k ≠ List.ofFn (e a) :=
            fun h' => h (he.mp h')
          simp [hn,h]
      _ = _ := Finset.sum_boole _ _
  change kernelSampleLaw (Finset.range N) obs a =
    (empiricalBlockLaw x k (N-1)).prob a
  unfold kernelSampleLaw
  dsimp only [empiricalBlockLaw]
  rw [Finset.card_range]
  have hindex : N-1+1 = N := Nat.sub_add_cancel hN
  refine congrArg₂ (fun u v : ℝ => u / v) ?_ ?_
  · rw [hindex,hcount]
    congr
  · exact_mod_cast hindex.symm

theorem alignedEntropy_eq_empiricalSurprisal
    (w : Word) (k N : ℕ) (hN : 1 ≤ N) :
    alignedEntropy w k N =
      empiricalSurprisal (Finset.range N)
        (fun i => fun j : Fin k => (w[i*k+j.val]?).getD 0) := by
  classical
  let x : Tape := fun i => (w[i]?).getD 0
  let e := blockWordEquiv 2 k
  let obs : ℕ → Fin (Fintype.card (Fin k → Bit)) :=
    fun i => e.symm (fun j : Fin k => x (i*k+j.val))
  have hs : (Finset.range N).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hlaw (a : Fin (Fintype.card (Fin k → Bit))) :
      kernelSampleLaw (Finset.range N) obs a =
        (empiricalBlockLaw x k (N-1)).prob a :=
    empirical_aligned_law x k N hN a
  have he := empiricalSurprisal_eq_finite_entropy (Finset.range N) hs obs
  simp_rw [hlaw] at he
  calc
    alignedEntropy w k N = empiricalSurprisal (Finset.range N) obs := he.symm
    _ = _ := empirical_surprisal_injective (Finset.range N)
      (fun i => fun j : Fin k => x (i*k+j.val)) e.symm e.symm.injective

-- The block-entropy estimate pushdown_entropy_le_segmentEntropy is already proved.

end
end Agafonov.Algthermo.Storage.FiniteWordPieces
