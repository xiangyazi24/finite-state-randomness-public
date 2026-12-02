import Agafonov.Algthermo.NullKernelBlockTests

/-!
# Ordinary normal output without biased kernels

For every admissible offset tuple, partition its centered source
statistic into disjoint progression kernels. Absence of a biased
kernel annihilates the correlation of each part with the short
mask pattern. Exact rank cutoffs and the long-window packing bound
then give ordinary normality at selected ranks.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical

noncomputable section

private theorem scalarCesaro_bounded (u : ℕ → ℝ) (C : ℝ)
    (hu : ∀ t, |u t| ≤ C) (N : ℕ) : |scalarCesaro u N| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg (u 0)).trans (hu 0)
  by_cases hN : N = 0
  · subst N
    simpa [scalarCesaro] using hC
  · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    unfold scalarCesaro
    rw [abs_div, abs_of_pos hNp]
    apply (div_le_iff₀ hNp).mpr
    calc
      _ ≤ ∑ t ∈ Finset.range N, |u t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range N, C :=
        Finset.sum_le_sum (fun t _ => hu t)
      _ = C * (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_comm _ _

/-- If no biased kernel exists, the mean correlation of any null
kernel with a bounded finite-window test converges to zero. -/
theorem nullKernel_correlation_tendsto {e : ℕ → ℕ} {h : Option ℕ}
    (hno : ¬ BiasedKernel e h) {v : ℕ → ℝ} (hv : NullKernel h v)
    (D : ℕ) (hD : 0 < D) (G : (Fin D → Bool) → ℝ)
    (B : ℝ) (hB : ∀ a, |G a| ≤ B) :
    Tendsto (scalarCesaro (fun t =>
      v t * G (fun i => Kamae1973.rangeIndicator e (t+i.val)))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hv.1
  let u (t : ℕ) := v t * G (fun i => Kamae1973.rangeIndicator e (t+i.val))
  have hbound (t : ℕ) : |u t| ≤ C * B := by
    dsimp only [u]
    rw [abs_mul]
    exact mul_le_mul (hC t) (hB _) (abs_nonneg _) ((abs_nonneg (v 0)).trans (hC 0))
  have hbounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·)
      (fun N => |scalarCesaro u N|) :=
    Filter.isBoundedUnder_of ⟨C * B, scalarCesaro_bounded u _ hbound⟩
  have hlim : limsup (fun N => |scalarCesaro u N|) atTop ≤ 0 := by
    apply le_of_not_gt
    intro H
    exact hno ⟨v, hv, D, hD, G, H⟩
  change Tendsto (scalarCesaro u) atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (hlim.trans_lt hε) hbounded)
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq, sub_zero] using hN n hn⟩

/-- Each offset test has vanishing physical mean in the absence
of biased kernels of the source order. -/
theorem selectedWindowTerm_of_noKernelBias {e : ℕ → ℕ} {h : Option ℕ}
    (hno : ¬ BiasedKernel e h) {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : AtOrder h x) {k L : ℕ}
    (w : Fin (k+1) → Fin b) (d : Fin (k+1) → Fin L) :
    Tendsto (scalarCesaro (selectedWindowTerm (Kamae1973.rangeIndicator e) x w d))
      atTop (𝓝 0) := by
  classical
  by_cases hd : StrictMono d
  · have hL : 0 < L := (d 0).isLt.pos
    let G (a : Fin L → Bool) : ℝ := if shortOffsetMatch d a then 1 else 0
    let V (s : ℕ) := progressionKernel L s (spacedBlockStatistic L s x w d)
    have hV (s : ℕ) : NullKernel h (V s) :=
      nullKernel_progressionExtension
        (nullKernel_spacedBlock hb x hx w d hd.injective L s hL le_rfl) L s hL
    have hG (a : Fin L → Bool) : |G a| ≤ 1 := by
      by_cases ha : shortOffsetMatch d a <;> simp [G, ha]
    have hpart (s : ℕ) : Tendsto
        (scalarCesaro (fun t => V s t *
          G (fun i => Kamae1973.rangeIndicator e (t+i.val)))) atTop (𝓝 0) :=
      nullKernel_correlation_tendsto hno (hV s) L hL G 1 hG
    have hvalue (s n : ℕ) :
        V s n = if n % L = s then
          centeredSourceWord w (fun i => x (n+(d i).val)) else 0 := by
      by_cases hn : n % L = s
      · have hindex : n / L * L + s = n := by
          rw [Nat.mul_comm (n / L) L, ← hn, Nat.div_add_mod]
        simp only [V, progressionKernel, if_pos hn, spacedBlockStatistic, hindex]
      · simp only [V, progressionKernel, if_neg hn]
    have hsum (n : ℕ) : (∑ s ∈ Finset.range L, V s n) =
        centeredSourceWord w (fun i => x (n+(d i).val)) := by
      rw [Finset.sum_eq_single (n % L)]
      · rw [hvalue, if_pos rfl]
      · intro s _ hs
        rw [hvalue, if_neg (Ne.symm hs)]
      · intro hbad
        exact (hbad (Finset.mem_range.mpr (Nat.mod_lt _ hL))).elim
    have hterm (n : ℕ) :
        (∑ s ∈ Finset.range L, V s n *
          G (fun i => Kamae1973.rangeIndicator e (n+i.val))) =
        selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n := by
      rw [← Finset.sum_mul, hsum]
      by_cases hm : shortOffsetMatch d
          (fun i => Kamae1973.rangeIndicator e (n+i.val))
      · simp only [G, selectedWindowTerm, if_pos hm, mul_one]
      · simp only [G, selectedWindowTerm, if_neg hm, mul_zero]
    have hmean (N : ℕ) :
        (∑ s ∈ Finset.range L, scalarCesaro (fun t => V s t *
          G (fun i => Kamae1973.rangeIndicator e (t+i.val))) N) =
        scalarCesaro (selectedWindowTerm (Kamae1973.rangeIndicator e) x w d) N := by
      unfold scalarCesaro
      rw [← Finset.sum_div, Finset.sum_comm]
      exact congrArg (fun a : ℝ => a / (N : ℝ))
        (Finset.sum_congr rfl (fun n _ => hterm n))
    simpa only [hmean, Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range L) (fun s _ => hpart s))
  · have heq : scalarCesaro (selectedWindowTerm (Kamae1973.rangeIndicator e) x w d) =
        fun _ => 0 := by
      funext N
      have hzero (t : ℕ) : selectedWindowTerm (Kamae1973.rangeIndicator e) x w d t = 0 :=
        if_neg (fun hm => hd hm.1)
      simp only [scalarCesaro, hzero, Finset.sum_const_zero, zero_div]
    rw [heq]
    exact tendsto_const_nhds

/-- Summing the finitely many offset patterns keeps the mean zero. -/
theorem selectedWindowSum_of_noKernelBias {e : ℕ → ℕ} {h : Option ℕ}
    (hno : ¬ BiasedKernel e h) {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : AtOrder h x) {k L : ℕ}
    (w : Fin (k+1) → Fin b) :
    Tendsto (scalarCesaro (fun n => ∑ d : Fin (k+1) → Fin L,
      selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n)) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (Finset.univ : Finset (Fin (k+1) → Fin L))
    (fun d _ => selectedWindowTerm_of_noKernelBias hno hb x hx w d)
  have heq (N : ℕ) :
      (∑ d : Fin (k+1) → Fin L, scalarCesaro
        (selectedWindowTerm (Kamae1973.rangeIndicator e) x w d) N) =
      scalarCesaro (fun n => ∑ d : Fin (k+1) → Fin L,
        selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n) N := by
    unfold scalarCesaro
    rw [← Finset.sum_div, Finset.sum_comm]
  simpa only [heq, Finset.sum_const_zero] using H

/-- Passing to the exact selector cutoff converts the physical mean
into the short selected-rank mean. -/
theorem shortSelectedRank_of_noKernelBias {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e) {h : Option ℕ}
    (hno : ¬ BiasedKernel e h) {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : AtOrder h x) {k : ℕ}
    (w : Fin (k+1) → Fin b) (L : ℕ) :
    Tendsto (fun M : ℕ => (∑ t ∈ Finset.range M,
      if e (t+k)<e t+L then selectedRankTerm e x w t else 0)/(M : ℝ))
      atTop (𝓝 0) := by
  let F (N : ℕ) : ℝ := ∑ n ∈ Finset.range N,
    ∑ d : Fin (k+1) → Fin L,
      selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n
  have hF : Tendsto (fun N : ℕ => F N/(N : ℝ)) atTop (𝓝 0) :=
    selectedWindowSum_of_noKernelBias hno hb x hx (L := L) w
  have H := selectedCutoff_tendsto he hlinear F hF
  have heq (M : ℕ) : F (e M) =
      ∑ t ∈ Finset.range M,
        if e (t+k)<e t+L then selectedRankTerm e x w t else 0 :=
    selectedWindowSum_at_cutoff (L := L) he x w M
  simpa only [heq] using H

/-- The packing bound removes the discarded long windows. -/
theorem selectedRank_centered_of_noKernelBias {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    {h : Option ℕ} (hno : ¬ BiasedKernel e h)
    {b : ℕ} (hb : 2≤b) (x : ℕ → Fin b) (hx : AtOrder h x)
    {k : ℕ} (w : Fin (k+1) → Fin b) :
    Tendsto (fun M : ℕ =>
      (∑ t ∈ Finset.range M,selectedRankTerm e x w t)/(M : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hlinear
  let B : ℝ := ((b : ℝ)^(k+1)+1)*(k : ℝ)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hquarter : 0<ε/4 := div_pos hε (by norm_num)
  obtain ⟨l,hl⟩ := exists_nat_gt (B*C/(ε/4))
  let L := max l 1
  have hL : 0<L := (Nat.zero_lt_one).trans_le (le_max_right l 1)
  have hLR : (0 : ℝ)<L := Nat.cast_pos.mpr hL
  have hLsmall : B*C/(L : ℝ)<ε/4 := by
    apply (div_lt_iff₀ hLR).2
    have hl' := (div_lt_iff₀ hquarter).1 hl
    have hle : (l : ℝ)≤L := by exact_mod_cast le_max_left l 1
    calc
      B*C < (l : ℝ)*(ε/4) := hl'
      _ ≤ (L : ℝ)*(ε/4) := mul_le_mul_of_nonneg_right hle hquarter.le
      _ = _ := mul_comm _ _
  obtain ⟨m,hm⟩ := exists_nat_gt (B/(ε/4))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp
    (shortSelectedRank_of_noKernelBias he ⟨C,hC⟩ hno hb x hx w L) (ε/2)
    (div_pos hε (by norm_num))
  refine ⟨max (max N J) (max m 1),?_⟩
  intro M hM
  have hNM : N≤M := (le_max_left N J).trans ((le_max_left _ _).trans hM)
  have hJM : J≤M := (le_max_right N J).trans ((le_max_left _ _).trans hM)
  have hmM : m≤M := (le_max_left m 1).trans ((le_max_right _ _).trans hM)
  have hMpos : 0<M := Nat.zero_lt_one.trans_le
    ((le_max_right m 1).trans ((le_max_right _ _).trans hM))
  have hMR : (0 : ℝ)<M := Nat.cast_pos.mpr hMpos
  have hMsmall : B/(M : ℝ)<ε/4 := by
    apply (div_lt_iff₀ hMR).2
    have hm' := (div_lt_iff₀ hquarter).1 hm
    have hle : (m : ℝ)≤M := by exact_mod_cast hmM
    calc
      B < (m : ℝ)*(ε/4) := hm'
      _ ≤ (M : ℝ)*(ε/4) := mul_le_mul_of_nonneg_right hle hquarter.le
      _ = _ := mul_comm _ _
  let full : ℝ := (∑ t ∈ Finset.range M,selectedRankTerm e x w t)/(M : ℝ)
  let short : ℝ := (∑ t ∈ Finset.range M,
      if e (t+k)<e t+L then selectedRankTerm e x w t else 0)/(M : ℝ)
  have hshort : |short|<ε/2 := by
    simpa only [Real.dist_eq,sub_zero,short] using hJ M hJM
  have herr : |full-short|≤B*C/(L : ℝ)+B/(M : ℝ) :=
    selectedRank_normalized_discard_le he x w L M hL hMpos C (hN M hNM)
  have herror : |full-short|<ε/2 := by
    calc
      _ ≤ _ := herr
      _ < ε/4+ε/4 := add_lt_add hLsmall hMsmall
      _ = _ := by ring
  change dist full 0<ε
  rw [Real.dist_eq,sub_zero]
  calc
    _ = |full-0| := by rw [sub_zero]
    _ ≤ |full-short|+|short-0| := abs_sub_le full short 0
    _ < ε/2+ε/2 := by rw [sub_zero]; exact add_lt_add herror hshort
    _ = ε := by ring

/-- The centered selected-rank sum yields the scaled word frequency. -/
theorem selectedWord_scaled_of_noKernelBias {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    {h : Option ℕ} (hno : ¬ BiasedKernel e h)
    {b : ℕ} (hb : 2≤b) (x : ℕ → Fin b) (hx : AtOrder h x)
    {k : ℕ} (w : Fin (k+1) → Fin b) :
    Tendsto (fun M : ℕ =>
      (b : ℝ)^(k+1)*(blockCount (x ∘ e) (List.ofFn w) M : ℝ)/(M : ℝ))
      atTop (𝓝 1) := by
  have h := selectedRank_centered_of_noKernelBias he hlinear hno hb x hx w
  simp_rw [selectedRank_sum_count] at h
  have h' := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hplus : Tendsto (fun M : ℕ =>
      ((b : ℝ)^(k+1)*(blockCount (x ∘ e) (List.ofFn w) M : ℝ)-(M : ℝ))/(M : ℝ)+1)
      atTop (𝓝 1) := by simpa only [zero_add] using h'
  apply hplus.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hn : (M : ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  rw [sub_div,div_self hn,sub_add_cancel]

/-- Absence of biased kernels gives ordinary normality of the selected tape. -/
theorem normalOutput_of_noKernelBias (e : ℕ → ℕ) (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    {h : Option ℕ} (hno : ¬ BiasedKernel e h)
    (b : ℕ) (hb : 2≤b) (x : ℕ → Fin b) (hx : AtOrder h x) :
    IsNormal (x ∘ e) := by
  apply isNormal_of_scaled_blockFrequency_tendsto
  intro v
  cases v with
  | nil =>
      have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      apply h.congr'
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hn : (M : ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
      have hc : blockCount (x ∘ e) [] M = M := by
        rw [blockCount_eq_sum]
        simp [blockIndicator]
      simp [hc,hn]
  | cons a v =>
      let w : Fin (v.length+1) → Fin b := (a::v).get
      have heq : List.ofFn w=a::v := List.ofFn_get (a::v)
      have h := selectedWord_scaled_of_noKernelBias he hlinear hno hb x hx w
      rw [heq] at h
      simpa only [List.length_cons] using h

/-- The absence-of-bias direction of the null-kernel characterization,
with the exact one-slope output convention. -/
theorem preservesOrder_of_notBiasedKernel (e : ℕ → ℕ) (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e) (h : Option ℕ)
    (hno : ¬ BiasedKernel e h) :
    PreservesOrder e h (some 1) := by
  intro b hb x hx
  change JointNormal 1 (x ∘ e)
  exact (oneSlope hb (x ∘ e)).2
    (normalOutput_of_noKernelBias e he hlinear hno b hb x hx)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.nullKernel_correlation_tendsto
#print axioms Agafonov.Algthermo.selectedWindowTerm_of_noKernelBias
#print axioms Agafonov.Algthermo.selectedWindowSum_of_noKernelBias
#print axioms Agafonov.Algthermo.shortSelectedRank_of_noKernelBias
#print axioms Agafonov.Algthermo.selectedRank_centered_of_noKernelBias
#print axioms Agafonov.Algthermo.selectedWord_scaled_of_noKernelBias
#print axioms Agafonov.Algthermo.normalOutput_of_noKernelBias
#print axioms Agafonov.Algthermo.preservesOrder_of_notBiasedKernel
