import Agafonov.Algthermo.PushdownBlockEntropy

/-! Empirical conditioning for the local probability kernels of pushdown blocks. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators
noncomputable section

/-- Mixing a family of subprobabilities with an empirical prior pays the
observed prior score, rather than the logarithm of the support size. -/
theorem sampleKernel_entropy_le_weighted {A C I : Type*} [Fintype A]
    (S : Finset I) (hS : S.Nonempty) (obs : I → A) (state : I → C)
    (T : Finset C) (weight : C → ℝ) (K : C → A → ℝ)
    (hstate : ∀ i ∈ S, state i ∈ T)
    (hw : ∀ c ∈ T, 0 ≤ weight c)
    (hwSum : ∑ c ∈ T, weight c ≤ 1)
    (hK : ∀ c a, 0 ≤ K c a)
    (hKSum : ∀ c, ∑ a, K c a ≤ 1)
    (hpos : ∀ i ∈ S, 0 < weight (state i) * K (state i) (obs i)) :
    -(∑ a, kernelSampleLaw S obs a * Real.log (kernelSampleLaw S obs a)) /
        Real.log 2 ≤
      -(∑ i ∈ S, Real.log (weight (state i) * K (state i) (obs i))) /
        (S.card : ℝ) / Real.log 2 := by
  classical
  let v (a : A) := ∑ c ∈ T, weight c * K c a
  let p (a : A) := kernelSampleLaw S obs a
  have hcount : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hp (a : A) : 0 ≤ p a := div_nonneg (Nat.cast_nonneg _) hcount.le
  have hv (a : A) : 0 ≤ v a :=
    Finset.sum_nonneg fun c hc => mul_nonneg (hw c hc) (hK c a)
  have hpsum : ∑ a, p a = 1 := by
    have hm : (S : Set I).MapsTo obs (Finset.univ : Finset A) :=
      fun _ _ => Finset.mem_univ _
    have hc := Finset.card_eq_sum_card_fiberwise hm
    have hr : (∑ a : A, ((S.filter (fun i => obs i = a)).card : ℝ)) =
        (S.card : ℝ) := by exact_mod_cast hc.symm
    simp only [p, kernelSampleLaw, ← Finset.sum_div, hr]
    exact div_self hcount.ne'
  have hvsum : ∑ a, v a ≤ 1 := by
    unfold v
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ c ∈ T, weight c * 1 :=
        Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hKSum c) (hw c hc)
      _ ≤ _ := by simpa only [mul_one] using hwSum
  have hrow (i : I) (hi : i ∈ S) : weight (state i) * K (state i) (obs i) ≤ v (obs i) :=
    Finset.single_le_sum (fun c hc => mul_nonneg (hw c hc) (hK c _)) (hstate i hi)
  have hs (a : A) (ha : 0 < p a) : 0 < v a := by
    have hn : 0 < (S.filter (fun i => obs i = a)).card := by
      have hreal : (0 : ℝ) < (S.filter (fun i => obs i = a)).card := by
        change 0 < ((S.filter (fun i => obs i = a)).card : ℝ) / (S.card : ℝ) at ha
        simpa only [zero_mul] using (lt_div_iff₀ hcount).mp ha
      exact_mod_cast hreal
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
    obtain ⟨hiS, he⟩ := Finset.mem_filter.mp hi
    rw [← he]
    exact (hpos i hiS).trans_le (hrow i hiS)
  have hg := logScore_le_empirical p v hp hv hpsum hvsum hs
  have havg : (∑ i ∈ S, Real.log (v (obs i))) / (S.card : ℝ) =
      ∑ a, p a * Real.log (v a) := by
    unfold p kernelSampleLaw
    calc
      _ = (∑ a : A, ∑ _i ∈ S.filter (fun i => obs i = a), Real.log (v a)) /
          (S.card : ℝ) := by rw [Finset.sum_fiberwise' S obs]
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hb :
      (∑ i ∈ S, Real.log (weight (state i) * K (state i) (obs i)))/(S.card : ℝ) ≤
        ∑ a, p a * Real.log (p a) := by
    calc
      _ ≤ (∑ i ∈ S, Real.log (v (obs i)))/(S.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi =>
          Real.log_le_log (hpos i hi) (hrow i hi)) hcount.le
      _ ≤ _ := havg.trans_le hg
  exact div_le_div_of_nonneg_right (by simpa only [neg_div] using neg_le_neg hb) (Real.log_nonneg (by norm_num))


private theorem pushdownBlockLaw_prob (x : Tape) (k N : ℕ) (hN : 1 ≤ N)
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

private theorem rangeWordCount {A : Type*} [DecidableEq A] [BEq A] [LawfulBEq A]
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

/-- The local kernels bound block entropy by the empirical cost of the
consumed segment, the start state, and one copy of the wager cost. -/
theorem pushdown_entropy_le_segmentEntropy (G : PushdownGambler)
    (k N : ℕ) (w : Word) (hN : 1 ≤ N) (hw : w.length = N*k)
    (hmass : 0 < G.wordMass w) :
    alignedEntropy w k N ≤
      logBits (1 / G.wordMass w) / N + logBits G.states + segmentEntropy G w k N := by
  classical
  let x : Tape := fun i => (w[i]?).getD 0
  have hrepr : prefixList x (N*k) = w := by
    apply List.ext_getElem
    · rw [prefix_length, hw]
    · intro i _ hi
      simp [prefixList, x]
      rw [getElem?_pos w i hi]
      rfl
  let S := Finset.range N
  let seg (i : ℕ) := consumedSegment G w k i
  let T := S.image seg
  let counts (σ : List (Fin G.symbols)) := ((List.range N).map seg).count σ
  let prior (σ : List (Fin G.symbols)) : ℝ := (counts σ : ℝ) / N
  let States := Fin G.states
  let C := (Finset.univ : Finset States) ×ˢ T
  let state (i : ℕ) : States × List (Fin G.symbols) :=
    ((pushdownReadConfig G w (i*k)).state, seg i)
  let weight (c : States × List (Fin G.symbols)) : ℝ := prior c.2 / G.states
  let e := blockWordEquiv 2 k
  let obs (i : ℕ) := e.symm (fun j : Fin k => x (i*k+j.val))
  let K (c : States × List (Fin G.symbols)) (a : Fin (Fintype.card (Fin k → Bit))) :=
    pushdownBlockKernel G c.1 c.2 (e a)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hrN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnst : 0 < G.states := Nat.zero_lt_of_lt G.start.state.isLt
  have hrst : (0 : ℝ) < G.states := Nat.cast_pos.mpr hnst
  have hstate (i : ℕ) (hi : i ∈ S) : state i ∈ C :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hcounts : (∑ σ ∈ T, counts σ) = N := by
    have hmaps : (S : Set ℕ).MapsTo seg (T : Set (List (Fin G.symbols))) :=
      fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
    calc
      (∑ σ ∈ T, counts σ) = ∑ σ ∈ T, (S.filter fun i => seg i = σ).card :=
        Finset.sum_congr rfl fun σ _ => rangeWordCount seg N σ
      _ = N := (Finset.card_eq_sum_card_fiberwise hmaps).symm.trans (Finset.card_range N)
  have hprior : ∑ σ ∈ T, prior σ = 1 := by
    unfold prior
    rw [← Finset.sum_div, ← Nat.cast_sum, hcounts, div_self hrN.ne']
  have hwSum : ∑ c ∈ C, weight c ≤ 1 := by
    apply le_of_eq
    unfold C weight
    rw [Finset.sum_product]
    simp only [← Finset.sum_div, hprior, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [mul_one]
    have hcard : Fintype.card States = G.states := Fintype.card_fin _
    rw [hcard, div_self hrst.ne']
  have hwn (c : States × List (Fin G.symbols)) : 0 ≤ weight c :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) hrN.le) hrst.le
  have hwpos (i : ℕ) (hi : i ∈ S) : 0 < weight (state i) := by
    have hc : 0 < counts (seg i) := by
      rw [show counts (seg i) = ((Finset.range N).filter fun j => seg j = seg i).card
        from rangeWordCount seg N (seg i)]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    exact div_pos (div_pos (Nat.cast_pos.mpr hc) hrN) hrst
  have hK (c : States × List (Fin G.symbols)) (a : Fin (Fintype.card (Fin k → Bit))) :
      0 ≤ K c a := pushdownBlockKernel_nonneg G c.1 c.2 (e a)
  have hKSum (c : States × List (Fin G.symbols)) : ∑ a, K c a ≤ 1 :=
    (le_of_eq (e.sum_comp (fun u : Fin k → Bit =>
      pushdownBlockKernel G c.1 c.2 u))).trans (pushdownBlockKernel_sum G c.1 c.2 k)
  have hd := defined_of_wordMass_pos G w hmass
  have hd' : G.toPushdown.control.Defined G.timing (prefixList x (N*k)) := by rw [hrepr]; exact hd
  have hprod : G.wordMass w = ∏ i ∈ S, K (state i) (obs i) := by
    have q := pushdownBlockKernel_product_mass G x k N hd'
    dsimp only at q
    rw [hrepr] at q
    simpa only [S, K, state, seg, obs, Equiv.apply_symm_apply] using q
  have hKpos (i : ℕ) (hi : i ∈ S) : 0 < K (state i) (obs i) := by
    apply lt_of_le_of_ne (hK _ _)
    intro he
    have hz : (∏ j ∈ S, K (state j) (obs j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => K (state j) (obs j)) hi he.symm
    exact hmass.ne' (hprod.trans hz)
  have h := sampleKernel_entropy_le_weighted S hs obs state C weight K hstate
    (fun c _ => hwn c) hwSum hK hKSum (fun i hi => mul_pos (hwpos i hi) (hKpos i hi))
  have hlaw (a : Fin (Fintype.card (Fin k → Bit))) :
      kernelSampleLaw S obs a = (empiricalBlockLaw x k (N-1)).prob a :=
    pushdownBlockLaw_prob x k N hN a
  simp_rw [hlaw] at h
  have hmassLog : (∑ i ∈ S, Real.log (K (state i) (obs i))) =
      Real.log (G.wordMass w) := by
    rw [← Real.log_prod (fun i hi => (hKpos i hi).ne'), ← hprod]
  have hmixLog :
      (∑ i ∈ S, Real.log (weight (state i) * K (state i) (obs i))) =
        (∑ i ∈ S, Real.log (weight (state i))) + Real.log (G.wordMass w) := by
    calc
      _ = ∑ i ∈ S, (Real.log (weight (state i)) + Real.log (K (state i) (obs i))) :=
        Finset.sum_congr rfl fun i hi => Real.log_mul (hwpos i hi).ne' (hKpos i hi).ne'
      _ = _ := by rw [Finset.sum_add_distrib, hmassLog]
  have hweightLog (i : ℕ) (hi : i ∈ S) :
      -Real.log (weight (state i)) =
        Real.log ((N : ℝ) / counts (seg i)) + Real.log (G.states : ℝ) := by
    have hc : (0 : ℝ) < counts (seg i) := by
      have hn : 0 < counts (seg i) := by
        rw [show counts (seg i) = ((Finset.range N).filter fun j => seg j = seg i).card
          from rangeWordCount seg N (seg i)]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
      exact Nat.cast_pos.mpr hn
    change -Real.log (((counts (seg i) : ℝ) / N) / G.states) = _
    rw [Real.log_div (div_pos hc hrN).ne' hrst.ne', Real.log_div hc.ne' hrN.ne',
      Real.log_div hrN.ne' hc.ne']
    ring
  have hweights :
      -(∑ i ∈ S, Real.log (weight (state i))) =
        (∑ i ∈ S, Real.log ((N : ℝ) / counts (seg i))) +
          (N : ℝ) * Real.log (G.states : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ = ∑ i ∈ S, (Real.log ((N : ℝ) / counts (seg i)) + Real.log (G.states : ℝ)) :=
        Finset.sum_congr rfl hweightLog
      _ = _ := by rw [Finset.sum_add_distrib]; simp [S, nsmul_eq_mul]
  rw [show S.card = N from Finset.card_range N, hmixLog, neg_add, hweights] at h
  have hden : (N : ℝ) ≠ 0 := hrN.ne'
  have habsorb :
      ((∑ i ∈ S, Real.log ((N : ℝ) / counts (seg i))) +
          (N : ℝ) * Real.log (G.states : ℝ) - Real.log (G.wordMass w)) /
          (N : ℝ) / Real.log 2 =
        logBits (1/G.wordMass w) / N + logBits G.states + segmentEntropy G w k N := by
    simp only [logBits, segmentEntropy, Real.log_div one_ne_zero hmass.ne', Real.log_one,
      zero_sub, ← Finset.sum_div, S, counts, seg]
    field_simp [hden, (show Real.log (2 : ℝ) ≠ 0 from (Real.log_pos (by norm_num)).ne')]
    ring
  change (empiricalBlockLaw x k (N-1)).entropyBits ≤ _
  exact h.trans_eq habsorb


/-- A sum of self-delimiting length charges is controlled by the number
of entries and their total length. Unused entries have length zero. -/
theorem logBits_sum_of_total_bound {I : Type*} (S : Finset I)
    (length : I → ℕ) (m : ℕ) (A : ℝ) (hcard : S.card ≤ m)
    (hA : 1 ≤ A) (hlen : (∑ i ∈ S, (length i : ℝ)) ≤ (m : ℝ) * (A-1)) :
    (∑ i ∈ S, logBits ((length i : ℝ)+1)) ≤ m * logBits A := by
  have hAp : 0 < A := zero_lt_one.trans_le hA
  let v := Real.log A + 1/A - 1
  have hlogone := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hAp)
  rw [Real.log_div one_ne_zero hAp.ne', Real.log_one, zero_sub] at hlogone
  have hv : 0 ≤ v := by
    dsimp [v]
    calc
      0 = -(Real.log A) + Real.log A := by ring
      _ ≤ (1/A-1) + Real.log A := add_le_add hlogone le_rfl
      _ = _ := by ring
  have ht (i : I) : Real.log ((length i : ℝ)+1) ≤ v + (length i : ℝ)/A := by
    have hp : (0 : ℝ) < (length i : ℝ)+1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)
    have H := Real.log_le_sub_one_of_pos (div_pos hp hAp)
    rw [Real.log_div hp.ne' hAp.ne'] at H
    calc
      _ = (Real.log ((length i : ℝ)+1) - Real.log A) + Real.log A := by ring
      _ ≤ (((length i : ℝ)+1)/A-1) + Real.log A := add_le_add H le_rfl
      _ = _ := by simp only [v, add_div]; ring
  have hc : (S.card : ℝ) ≤ m := by exact_mod_cast hcard
  have H : (∑ i ∈ S, Real.log ((length i : ℝ)+1)) ≤ m * Real.log A := by
    calc
      _ ≤ ∑ i ∈ S, (v + (length i : ℝ)/A) := Finset.sum_le_sum fun i _ => ht i
      _ = (S.card : ℝ)*v + (∑ i ∈ S, (length i : ℝ))/A := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
      _ ≤ m*v + (m*(A-1))/A :=
        add_le_add (mul_le_mul_of_nonneg_right hc hv)
          (div_le_div_of_nonneg_right hlen hAp.le)
      _ = _ := by
        dsimp [v]
        field_simp [hAp.ne']
        ring
  simp only [logBits, ← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right H (Real.log_nonneg (by norm_num))

end

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.sampleKernel_entropy_le_weighted
#print axioms Agafonov.Algthermo.Storage.pushdown_entropy_le_segmentEntropy

#print axioms Agafonov.Algthermo.Storage.logBits_sum_of_total_bound
