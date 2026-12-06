module
public import Agafonov.Algthermo.PushdownBlockEntropy
public import Agafonov.Algthermo.PushdownSlices
@[expose] public section

/-! Empirical block and segment costs as grouped finite logarithmic sums. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators

noncomputable section

theorem sampleLaw_nonneg {A I : Type*} (S : Finset I) (obs : I → A) (a : A) :
    0 ≤ kernelSampleLaw S obs a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sampleLaw_sum {A I : Type*} [Fintype A] (S : Finset I)
    (hS : S.Nonempty) (obs : I → A) : ∑ a, kernelSampleLaw S obs a = 1 := by
  classical
  have hm : (S : Set I).MapsTo obs (Finset.univ : Finset A) :=
    fun _ _ => Finset.mem_univ _
  have hc := Finset.card_eq_sum_card_fiberwise hm
  have hr : (∑ a : A, ((S.filter (fun i => obs i = a)).card : ℝ)) =
      (S.card : ℝ) := by exact_mod_cast hc.symm
  unfold kernelSampleLaw
  rw [← Finset.sum_div, hr]
  exact div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')

theorem sampleLaw_support {A I : Type*}
    (S : Finset I) (obs : I → A) (a : A)
    (ha : 0 < kernelSampleLaw S obs a) : ∃ i ∈ S, obs i = a := by
  classical
  let J := S.filter (fun i => obs i = a)
  have hJ : 0 < J.card := by
    by_contra! h
    have hh : J.card = 0 := by omega
    change 0 < (J.card : ℝ) / (S.card : ℝ) at ha
    rw [hh, Nat.cast_zero, zero_div] at ha
    exact (lt_irrefl _ ha)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hJ
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

/-- The average surprisal of a uniformly chosen observation. -/
def empiricalSurprisal {I A : Type*} (S : Finset I) (obs : I → A) : ℝ := by
  classical
  exact (∑ i ∈ S, logBits ((S.card : ℝ) /
    ((S.filter (fun j => obs j = obs i)).card : ℝ))) / (S.card : ℝ)

private theorem sample_average {A I : Type*} [Fintype A]
    (S : Finset I) (obs : I → A) (v : A → ℝ) :
    (∑ i ∈ S, v (obs i)) / (S.card : ℝ) =
      ∑ a, kernelSampleLaw S obs a * v a := by
  classical
  unfold kernelSampleLaw
  calc
    _ = (∑ a : A, ∑ _i ∈ S.filter (fun i => obs i = a), v a) / (S.card : ℝ) := by
      rw [Finset.sum_fiberwise' S obs]
    _ = _ := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

theorem empiricalSurprisal_eq_finite_entropy
    {I A : Type*} [Fintype A]
    (S : Finset I) (obs : I → A) :
    empiricalSurprisal S obs =
      -(∑ a : A, kernelSampleLaw S obs a *
        Real.log (kernelSampleLaw S obs a)) / Real.log 2 := by
  classical
  unfold empiricalSurprisal
  have point (i : I) : logBits ((S.card : ℝ) /
      ((S.filter (fun j => obs j = obs i)).card : ℝ)) =
      logBits ((kernelSampleLaw S obs (obs i))⁻¹) := by
    congr 1
    simp [kernelSampleLaw, inv_div]
  simp_rw [point]
  rw [sample_average S obs (fun a => logBits ((kernelSampleLaw S obs a)⁻¹))]
  simp only [logBits, Real.log_inv, ← mul_div_assoc, mul_neg,
    Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

theorem empiricalSurprisal_le_of_subprobability
    {I A : Type*} [Fintype A] (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (v : A → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hvs : ∑ a, v a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < v (obs i)) :
    empiricalSurprisal S obs ≤ (∑ i ∈ S, logBits (1 / v (obs i))) / (S.card : ℝ) := by
  have hsup (a : A) (ha : 0 < kernelSampleLaw S obs a) : 0 < v a := by
    obtain ⟨i, hi, e⟩ := sampleLaw_support S obs a ha
    simpa only [e] using hpos i hi
  have H := logScore_le_empirical (kernelSampleLaw S obs) v
    (sampleLaw_nonneg S obs) hv (sampleLaw_sum S hS obs) hvs hsup
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  rw [empiricalSurprisal_eq_finite_entropy]
  rw [sample_average S obs (fun a => logBits (1 / v a))]
  simp only [logBits, one_div, Real.log_inv, ← mul_div_assoc, mul_neg,
    Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  simpa only [neg_div] using div_le_div_of_nonneg_right (neg_le_neg H) hlog

private theorem logBits_mul_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBits (x * y) = logBits x + logBits y := by
  simp only [logBits, Real.log_mul hx.ne' hy.ne', add_div]

private theorem logBits_div_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logBits (x / y) = logBits x - logBits y := by
  simp only [logBits, Real.log_div hx.ne' hy.ne', sub_div]

private theorem logBits_one_div {x : ℝ} :
    logBits (1 / x) = -logBits x := by
  simp only [logBits, one_div, Real.log_inv, neg_div]

/-- A finite subprobability code bounds empirical surprisal even if only the
observed subset of the decoded label type is finite. -/
theorem empiricalSurprisal_le_description_cost
    {I A D : Type*} [Fintype D]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (description : I → D)
    (decode : D → Option A) (weight : D → ℝ)
    (hweight : ∀ d, 0 ≤ weight d)
    (hsum : ∑ d : D, weight d ≤ 1)
    (hdecode : ∀ i ∈ S, decode (description i) = some (obs i))
    (hpos : ∀ i ∈ S, 0 < weight (description i)) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S, logBits (1 / weight (description i))) / (S.card : ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let L := S.image obs
  let B := {a // a ∈ L}
  have hL (i : I) (hi : i ∈ S) : obs i ∈ L := Finset.mem_image_of_mem obs hi
  let obs' (i : I) : B := if hi : i ∈ S then ⟨obs i, hL i hi⟩ else ⟨obs i₀, hL i₀ hi₀⟩
  let V (b : B) (d : D) : ℝ := if decode d = some b.val then weight d else 0
  let v (b : B) : ℝ := ∑ d : D, V b d
  have hv (b : B) : 0 ≤ v b := by
    apply Finset.sum_nonneg
    intro d _
    exact ite_nonneg (hweight d) le_rfl
  have hcol (d : D) : (∑ b : B, V b d) ≤ weight d := by
    by_cases h : ∃ b : B, decode d = some b.val
    · obtain ⟨b, hb⟩ := h
      rw [Finset.sum_eq_single b]
      · simp [V, hb]
      · intro q _ hq
        have hne : ¬ decode d = some q.val := by
          intro he
          exact hq (Subtype.ext (Option.some.inj (he.symm.trans hb)))
        simp [V, hne]
      · intro hfalse
        exact False.elim (hfalse (Finset.mem_univ _))
    · have E : ∀ b : B, V b d = 0 := by
        intro b
        exact ite_eq_right (fun he => h ⟨b, he⟩)
      simpa [E] using hweight d
  have hvs : ∑ b : B, v b ≤ 1 := by
    dsimp only [v]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun d _ => hcol d)).trans hsum
  have hrow (i : I) (hi : i ∈ S) : weight (description i) ≤ v (obs' i) := by
    have hh : V (obs' i) (description i) = weight (description i) := by
      simp [V, obs', hi, hdecode i hi]
    have h := Finset.single_le_sum (f := V (obs' i))
      (fun d _ => ite_nonneg (hweight d) le_rfl) (Finset.mem_univ (description i))
    simpa only [hh] using h
  have H := empiricalSurprisal_le_of_subprobability S ⟨i₀, hi₀⟩ obs' v hv hvs
    (fun i hi => (hpos i hi).trans_le (hrow i hi))
  have E : empiricalSurprisal S obs' = empiricalSurprisal S obs := by
    unfold empiricalSurprisal
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg logBits
    congr 2
    apply congrArg Finset.card
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter]
    by_cases hj : j ∈ S
    · simp only [hj, true_and, obs', dite_eq_left hj, dite_eq_left hi]
      exact ⟨fun hh => congrArg Subtype.val hh, fun hh => Subtype.ext hh⟩
    · simp [hj]
  rw [← E]
  apply H.trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  simp only [logBits_one_div]
  apply neg_le_neg
  exact div_le_div_of_nonneg_right (Real.log_le_log (hpos i hi) (hrow i hi))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- Mix over the observed distribution of labels and uniformly over states.
The label type need not be finite. -/
theorem sampleKernel_entropy_label_bound
    {A C D I : Type*} [Fintype A] [Fintype C]
    (S : Finset I) (hS : S.Nonempty)
    (obs : I → A) (state : I → C) (label : I → D)
    (K : C → D → A → ℝ)
    (hK : ∀ c d a, 0 ≤ K c d a)
    (hKsum : ∀ c d, ∑ a : A, K c d a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < K (state i) (label i) (obs i)) :
    empiricalSurprisal S obs ≤
      (∑ i ∈ S, logBits (1 / K (state i) (label i) (obs i))) /
          (S.card : ℝ) +
        logBits (Fintype.card C : ℝ) +
        empiricalSurprisal S label := by
  classical
  let R : ℝ := S.card
  let F : ℝ := Fintype.card C
  have hR : 0 < R := Nat.cast_pos.mpr hS.card_pos
  have hF : 0 < F := by
    obtain ⟨i, _⟩ := hS
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨state i⟩)
  have hRF := mul_pos hR hF
  let v (a : A) := (∑ j ∈ S, ∑ c : C, K c (label j) a) / (R * F)
  have hv (a : A) : 0 ≤ v a :=
    div_nonneg (Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun c _ => hK c (label j) a))) hRF.le
  have hvs : ∑ a, v a ≤ 1 := by
    simp only [v, ← Finset.sum_div]
    apply (div_le_iff₀ hRF).2
    rw [one_mul, Finset.sum_comm]
    calc
      _ ≤ ∑ _j ∈ S, F := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.sum_comm]
        exact (Finset.sum_le_sum (fun c _ => hKsum c (label j))).trans_eq (by simp [F])
      _ = R * F := by simp [R, nsmul_eq_mul]
  have hrow (i : I) (hi : i ∈ S) :
      let J := S.filter (fun j => label j = label i)
      0 < ((J.card : ℝ) * K (state i) (label i) (obs i)) / (R * F) ∧
      ((J.card : ℝ) * K (state i) (label i) (obs i)) / (R * F) ≤ v (obs i) := by
    intro J
    have hc : 0 < (J.card : ℝ) := by
      apply Nat.cast_pos.mpr
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    refine ⟨div_pos (mul_pos hc (hpos i hi)) hRF, div_le_div_of_nonneg_right ?_ hRF.le⟩
    calc
      _ = ∑ _j ∈ J, K (state i) (label i) (obs i) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, ∑ c : C, K c (label j) (obs i) := by
        apply Finset.sum_le_sum
        intro j hj
        have he : label j = label i := (Finset.mem_filter.mp hj).2
        rw [← he]
        apply Finset.single_le_sum (f := fun c => K c (label j) (obs i))
          (fun c _ => hK c (label j) (obs i)) (Finset.mem_univ (state i))
      _ ≤ ∑ j ∈ S, ∑ c : C, K c (label j) (obs i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => Finset.sum_nonneg (fun c _ => hK c (label j) (obs i)))
  have H := empiricalSurprisal_le_of_subprobability S hS obs v hv hvs
    (fun i hi => (hrow i hi).1.trans_le (hrow i hi).2)
  have point (i : I) (hi : i ∈ S) :
      logBits (1 / v (obs i)) ≤
        logBits (1 / K (state i) (label i) (obs i)) + logBits F +
          logBits (R / ((S.filter (fun j => label j = label i)).card : ℝ)) := by
    let J := S.filter (fun j => label j = label i)
    have hc : 0 < (J.card : ℝ) := by
      apply Nat.cast_pos.mpr
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hk := hpos i hi
    have hlow := (hrow i hi).1
    have hle := (hrow i hi).2
    have hm := div_le_div_of_nonneg_right (Real.log_le_log hlow hle)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    change logBits ((J.card : ℝ) * K (state i) (label i) (obs i) / (R * F)) ≤
      logBits (v (obs i)) at hm
    change logBits (1 / v (obs i)) ≤ _ + logBits (R / (J.card : ℝ))
    rw [logBits_div_of_pos (mul_pos hc hk) hRF,
      logBits_mul_of_pos hc hk, logBits_mul_of_pos hR hF] at hm
    rw [logBits_one_div, logBits_one_div, logBits_div_of_pos hR hc]
    linarith
  apply H.trans
  calc
    _ ≤ (∑ i ∈ S, (logBits (1 / K (state i) (label i) (obs i)) +
        logBits F + logBits (R / ((S.filter (fun j => label j = label i)).card : ℝ)))) / R :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum point) hR.le
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, add_div, add_div]
      change _ / R + (R * logBits F) / R + empiricalSurprisal S label = _
      rw [mul_comm R, mul_div_cancel_right₀ _ hR.ne']

theorem empiricalSurprisal_range_eq_list_count
    {A : Type*} [BEq A] [LawfulBEq A] (f : ℕ → A) (N : ℕ) :
    empiricalSurprisal (Finset.range N) f =
      (∑ i ∈ Finset.range N,
        logBits ((N : ℝ) / (((List.range N).map f).count (f i) : ℝ))) / (N : ℝ) := by
  classical
  unfold empiricalSurprisal
  simp only [Finset.card_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg logBits
  congr 2
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  let p : ℕ → Bool := fun j => f j == f i
  have hc := List.toFinset_card_of_nodup ((List.nodup_range (n := N)).filter p)
  rw [List.toFinset_filter, List.toFinset_range] at hc
  calc
    _ = ((Finset.range N).filter (fun j => p j = true)).card := by
      apply congrArg Finset.card
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter, p, beq_iff_eq]
    _ = _ := hc

theorem segmentEntropy_eq_empiricalSurprisal
    (G : PushdownGambler) (w : Word) (k N : ℕ) :
    segmentEntropy G w k N =
      empiricalSurprisal (Finset.range N) (consumedSegment G w k) := by
  unfold segmentEntropy
  rw [empiricalSurprisal_range_eq_list_count]

theorem alignedEntropy_eq_empiricalSurprisal
    (w : Word) (k N : ℕ) (hN : 1 ≤ N) :
    alignedEntropy w k N =
      empiricalSurprisal (Finset.range N)
        (fun i => fun j : Fin k => (w[i*k+j.val]?).getD 0) := by
  classical
  let x : Tape := fun i => (w[i]?).getD 0
  let obs (i : ℕ) (j : Fin k) : Bit := x (i*k+j.val)
  have hcount (b : Fin k → Bit) :
      stepBlockCount x (List.ofFn b) k 0 N =
        ((Finset.range N).filter (fun i => obs i = b)).card := by
    unfold stepBlockCount
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [blockIndicator, prefixList, obs, List.ofFn_injective.eq_iff]
  have hN' : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hv (i : Fin (Fintype.card (Fin k → Bit))) :
      (empiricalBlockLaw x k (N-1)).prob i =
        kernelSampleLaw (Finset.range N) obs (blockWordEquiv 2 k i) := by
    dsimp only [empiricalBlockLaw]
    rw [hN', hcount]
    simp only [kernelSampleLaw, Finset.card_range]
    have e : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN'
    rw [e]
    congr 2
    apply congrArg Finset.card
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter]
  change (empiricalBlockLaw x k (N-1)).entropyBits = empiricalSurprisal (Finset.range N) obs
  rw [empiricalSurprisal_eq_finite_entropy]
  unfold LetterDistribution.entropyBits
  simp_rw [hv]
  rw [(blockWordEquiv 2 k).sum_comp (fun a =>
    kernelSampleLaw (Finset.range N) obs a * Real.log (kernelSampleLaw (Finset.range N) obs a))]

/-- Entropy is bounded by wager cost, a finite-control header, and the entropy
of the stack segments that the blocks consume. -/
theorem pushdown_empiricalEntropy_le_segmentEntropy
    (G : PushdownGambler) (k N : ℕ) (w : Word)
    (hN : 1 ≤ N) (hw : w.length = N * k)
    (hpos : 0 < G.wordMass w) :
    alignedEntropy w k N ≤
      logBits (1 / G.wordMass w) / (N : ℝ) +
        logBits (G.states : ℝ) + segmentEntropy G w k N := by
  classical
  let x : Tape := fun i => (w[i]?).getD 0
  have hprefix : prefixList x (N*k) = w := by
    apply List.ext_getElem
    · simpa [prefixList] using hw.symm
    · intro i hi hj
      simp [prefixList, x, List.getElem?_eq_getElem hj]
  let block (i : ℕ) (j : Fin k) := x (i*k+j.val)
  let state (i : ℕ) := (pushdownReadConfig G w (i*k)).state
  let label := consumedSegment G w k
  let K := pushdownBlockKernel G (k := k)
  let v (i : ℕ) : ℝ := K (state i) (label i) (block i)
  have hdefined := defined_of_wordMass_pos G w hpos
  have hprod := pushdownBlockKernel_product_mass G x k N (hprefix ▸ hdefined)
  change G.wordMass (prefixList x (N*k)) =
    ∏ i ∈ Finset.range N, pushdownBlockKernel G
      (pushdownReadConfig G (prefixList x (N*k)) (i*k)).state
      (consumedSegment G (prefixList x (N*k)) k i) (block i) at hprod
  rw [hprefix] at hprod
  change G.wordMass w = ∏ i ∈ Finset.range N, v i at hprod
  have hv (i : ℕ) : 0 ≤ v i := pushdownBlockKernel_nonneg G _ _ _
  have hvi (i : ℕ) (hi : i ∈ Finset.range N) : 0 < v i := by
    have hne : v i ≠ 0 := by
      intro h
      rw [hprod, Finset.prod_eq_zero hi h] at hpos
      exact (lt_irrefl _ hpos)
    exact lt_of_le_of_ne (hv i) hne.symm
  have hbound := sampleKernel_entropy_label_bound (Finset.range N)
    ⟨0, Finset.mem_range.mpr (by omega)⟩ block state label K
    (fun q σ b => pushdownBlockKernel_nonneg G q σ b)
    (fun q σ => pushdownBlockKernel_sum G q σ k) hvi
  have hcost :
      (∑ i ∈ Finset.range N, logBits (1 / v i)) = logBits (1 / G.wordMass w) := by
    simp only [logBits, one_div, Real.log_inv, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [← Real.log_prod (fun i hi => (hvi i hi).ne'), ← hprod]
  rw [alignedEntropy_eq_empiricalSurprisal w k N hN, segmentEntropy_eq_empiricalSurprisal]
  change empiricalSurprisal (Finset.range N) block ≤ _
  change empiricalSurprisal (Finset.range N) block ≤
    (∑ i ∈ Finset.range N, logBits (1 / v i)) / ((Finset.range N).card : ℝ) +
      logBits (Fintype.card (Fin G.states) : ℝ) +
        empiricalSurprisal (Finset.range N) label at hbound
  simpa only [hcost, Finset.card_range, Fintype.card_fin] using hbound

end
end Agafonov.Algthermo.Storage
