import Agafonov.Algthermo.SelectedWindowCounting
import Agafonov.NivenCounts
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Normality from affine mask orthogonality

Sum finitely many centered offset-cylinder tests at a fixed physical
window length. Linear selector growth transfers the mean from the
physical cutoff to the selected-rank cutoff. The discarded starts
have uniformly small upper density as the window length grows.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators Classical
noncomputable section

/-- Each admissible tuple gives an affine mask test; an inadmissible
tuple contributes identically zero. -/
theorem selectedWindowTerm_tendsto {z : ℕ → Bool}
    (hz : AffineOrthogonal z) {b : ℕ} (hb : 2≤b)
    (x : ℕ → Fin b) (hx : JointAll x) {k L : ℕ}
    (w : Fin (k+1) → Fin b) (d : Fin (k+1) → Fin L) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, selectedWindowTerm z x w d n)/(N : ℝ))
      atTop (𝓝 0) := by
  by_cases hd : StrictMono d
  · let test (a : Fin L → Bool) : ℝ :=
      if shortOffsetMatch d a then 1 else 0
    have h := offsetWordOrthogonality hz hb (x := x) hx d hd.injective w test
    have he : (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          centeredSourceWord w (fun i => x (n+(d i).val)) *
            test (fun j => z (n+j.val)))/(N : ℝ)) =
        fun N => (∑ n ∈ Finset.range N, selectedWindowTerm z x w d n)/(N : ℝ) := by
      funext N
      apply congrArg (fun v : ℝ => v/(N : ℝ))
      apply Finset.sum_congr rfl
      intro n _
      by_cases hm : shortOffsetMatch d (fun j => z (n+j.val))
      · simp [test,selectedWindowTerm,hm]
      · simp [test,selectedWindowTerm,hm]
    rw [he] at h
    exact h
  · have he : (fun N : ℕ =>
        (∑ n ∈ Finset.range N, selectedWindowTerm z x w d n)/(N : ℝ)) =
        fun _ => (0 : ℝ) := by
      funext N
      have hzero (n : ℕ) : selectedWindowTerm z x w d n=0 := by
        unfold selectedWindowTerm
        exact if_neg (fun h => hd h.1)
      simp only [hzero,Finset.sum_const_zero,zero_div]
    rw [he]
    exact tendsto_const_nhds

/-- The sum of all offset tests at a fixed window length has vanishing
mean along physical starts. -/
theorem selectedWindowSum_tendsto {z : ℕ → Bool}
    (hz : AffineOrthogonal z) {b : ℕ} (hb : 2≤b)
    (x : ℕ → Fin b) (hx : JointAll x) {k L : ℕ}
    (w : Fin (k+1) → Fin b) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
      ∑ d : Fin (k+1) → Fin L, selectedWindowTerm z x w d n)/(N : ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin (k+1) → Fin L))
    (fun d _ => selectedWindowTerm_tendsto hz hb x hx w d)
  have he (N : ℕ) :
      (∑ d : Fin (k+1) → Fin L,
        (∑ n ∈ Finset.range N,selectedWindowTerm z x w d n)/(N : ℝ)) =
      (∑ n ∈ Finset.range N,∑ d : Fin (k+1) → Fin L,
        selectedWindowTerm z x w d n)/(N : ℝ) := by
    rw [← Finset.sum_div,Finset.sum_comm]
  simpa only [he,Finset.sum_const_zero] using h

/-- Vanishing physical-cutoff means remain vanishing when evaluated
at a strictly increasing, linearly growing selector and normalized
by the selected count. -/
theorem selectedCutoff_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e) (F : ℕ → ℝ)
    (hF : Tendsto (fun N : ℕ => F N/(N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => F (e M)/(M : ℝ)) atTop (𝓝 0) := by
  have hcomp : Tendsto (fun M => F (e M)/(e M : ℝ)) atTop (𝓝 0) :=
    hF.comp he.tendsto_atTop
  obtain ⟨C,hC⟩ := hlinear
  have hbound : Filter.atTop.IsBoundedUnder (· ≤ ·)
      (norm ∘ fun M : ℕ => (e M : ℝ)/(M : ℝ)) := by
    refine ⟨max C 0,?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hC,Filter.eventually_ge_atTop (1 : ℕ)] with M hCM hM
    have hMpos : (0 : ℝ)<M := Nat.cast_pos.mpr (by omega)
    have hn : 0≤(e M : ℝ)/(M : ℝ) := div_nonneg (Nat.cast_nonneg _) hMpos.le
    have hupper : (e M : ℝ)/(M : ℝ)≤C := (div_le_iff₀ hMpos).2 hCM
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg hn] using
      hupper.trans (le_max_left C 0)
  have hproduct : Tendsto (fun M : ℕ =>
      (F (e M)/(e M : ℝ))*((e M : ℝ)/(M : ℝ))) atTop (𝓝 0) :=
    Filter.Tendsto.zero_mul_isBoundedUnder_le hcomp hbound
  apply hproduct.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  have hpos : 0 < M := by omega
  have hn : (M : ℝ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hepos : 0 < e M := lt_of_lt_of_le hpos (he.id_le M)
  have hne : (e M : ℝ)≠0 := by
    exact_mod_cast (Nat.ne_of_gt hepos)
  field_simp [hn,hne]

/-- Fixed-window truncated means vanish along the selected-rank axis. -/
theorem shortSelectedRank_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b : ℕ} (hb : 2≤b) (x : ℕ → Fin b) (hx : JointAll x)
    {k : ℕ} (w : Fin (k+1) → Fin b) (L : ℕ) :
    Tendsto (fun M : ℕ => (∑ t ∈ Finset.range M,
      if e (t+k)<e t+L then selectedRankTerm e x w t else 0)/(M : ℝ))
      atTop (𝓝 0) := by
  let F (N : ℕ) : ℝ := ∑ n ∈ Finset.range N,
    ∑ d : Fin (k+1) → Fin L,
      selectedWindowTerm (Kamae1973.rangeIndicator e) x w d n
  have hF : Tendsto (fun N : ℕ => F N/(N : ℝ)) atTop (𝓝 0) :=
    selectedWindowSum_tendsto hz hb x hx (L:=L) w
  have h := selectedCutoff_tendsto he hlinear F hF
  have heq (M : ℕ) : F (e M) =
      ∑ t ∈ Finset.range M,
        if e (t+k)<e t+L then selectedRankTerm e x w t else 0 :=
    selectedWindowSum_at_cutoff (L:=L) he x w M
  simpa only [heq] using h

/-- The scaled centered source-word test is uniformly bounded, with
a bound depending on the word length and alphabet, not the window. -/
theorem selectedRankTerm_abs_le {b k : ℕ}
    (e : ℕ → ℕ) (x : ℕ → Fin b) (w : Fin (k+1) → Fin b) (t : ℕ) :
    |selectedRankTerm e x w t|≤(b : ℝ)^(k+1)+1 := by
  let a : ℝ := if (fun i : Fin (k+1) => x (e (t+i.val)))=w
    then (b : ℝ)^(k+1) else 0
  have ha : 0≤a ∧ a≤(b : ℝ)^(k+1) := by
    dsimp only [a]
    split_ifs
    · exact ⟨pow_nonneg (Nat.cast_nonneg _) _,le_rfl⟩
    · exact ⟨le_rfl,pow_nonneg (Nat.cast_nonneg _) _⟩
  change |a-1|≤_
  calc
    _ ≤ |a-0|+|(0 : ℝ)-1| := abs_sub_le a 0 1
    _ = a+1 := by rw [sub_zero,abs_of_nonneg ha.1]; norm_num
    _ ≤ _ := add_le_add ha.2 (le_refl (1 : ℝ))

/-- Long starts are the only discrepancy between the complete rank
sum and its short-window part. -/
theorem selectedRank_discard_bound {e : ℕ → ℕ} (he : StrictMono e)
    {b k : ℕ} (x : ℕ → Fin b) (w : Fin (k+1) → Fin b)
    (L M : ℕ) (hL : 0<L) :
    |(∑ t ∈ Finset.range M, selectedRankTerm e x w t)-
      (∑ t ∈ Finset.range M,
        if e (t+k)<e t+L then selectedRankTerm e x w t else 0)| ≤
      ((b : ℝ)^(k+1)+1)*(k : ℝ)*(((e M/L : ℕ) : ℝ)+1) := by
  let S := (Finset.range M).filter (fun t => ¬e (t+k)<e t+L)
  let f := selectedRankTerm e x w
  let K : ℝ := (b : ℝ)^(k+1)+1
  have hsplit :
      (∑ t ∈ Finset.range M,f t) =
      (∑ t ∈ Finset.range M,if e (t+k)<e t+L then f t else 0)+
      ∑ t ∈ S,f t := by
    rw [show S=(Finset.range M).filter (fun t => ¬e (t+k)<e t+L) from rfl,
      Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs : e (t+k)<e t+L <;> simp [hs]
  have hdiff :
      (∑ t ∈ Finset.range M,f t)-
        (∑ t ∈ Finset.range M,if e (t+k)<e t+L then f t else 0) =
      ∑ t ∈ S,f t := by
    rw [hsplit,add_sub_cancel_left]
  have hK : 0≤K := by dsimp [K]; positivity
  have hcard : (S.card : ℝ)≤(k : ℝ)*(((e M/L : ℕ) : ℝ)+1) := by
    exact_mod_cast longSelectedRank_card_le he k L M hL
  change |(∑ t ∈ Finset.range M,f t)-
    (∑ t ∈ Finset.range M,if e (t+k)<e t+L then f t else 0)|≤_
  rw [hdiff]
  calc
    _ ≤ ∑ t ∈ S,|f t| := Finset.abs_sum_le_sum_abs f S
    _ ≤ ∑ _t ∈ S,K := Finset.sum_le_sum (fun t _ => selectedRankTerm_abs_le e x w t)
    _ = K*(S.card : ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ K*((k : ℝ)*(((e M/L : ℕ) : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hcard hK
    _ = _ := by dsimp only [K]; ring

/-- The normalized error is controlled by the selector growth
constant divided by the window length, plus a vanishing end term. -/
theorem selectedRank_normalized_discard_le {e : ℕ → ℕ} (he : StrictMono e)
    {b k : ℕ} (x : ℕ → Fin b) (w : Fin (k+1) → Fin b)
    (L M : ℕ) (hL : 0<L) (hM : 0<M)
    (C : ℝ) (hC : (e M : ℝ)≤C*(M : ℝ)) :
    |(∑ t ∈ Finset.range M, selectedRankTerm e x w t)/(M : ℝ)-
      (∑ t ∈ Finset.range M,
        if e (t+k)<e t+L then selectedRankTerm e x w t else 0)/(M : ℝ)| ≤
      (((b : ℝ)^(k+1)+1)*(k : ℝ))*C/(L : ℝ)+
      (((b : ℝ)^(k+1)+1)*(k : ℝ))/(M : ℝ) := by
  let B : ℝ := ((b : ℝ)^(k+1)+1)*(k : ℝ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hLR : (0 : ℝ)<L := Nat.cast_pos.mpr hL
  have hMR : (0 : ℝ)<M := Nat.cast_pos.mpr hM
  have hdiv : ((e M/L : ℕ) : ℝ)≤(e M : ℝ)/(L : ℝ) := by
    apply (le_div_iff₀ hLR).2
    exact_mod_cast Nat.div_mul_le_self (e M) L
  rw [← sub_div,abs_div,abs_of_pos hMR]
  have h := selectedRank_discard_bound he x w L M hL
  calc
    _ ≤ B*(((e M/L : ℕ) : ℝ)+1)/(M : ℝ) :=
      div_le_div_of_nonneg_right h hMR.le
    _ ≤ B*((e M : ℝ)/(L : ℝ)+1)/(M : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hdiv (le_refl (1 : ℝ))) hB) hMR.le
    _ ≤ B*(C*(M : ℝ)/(L : ℝ)+1)/(M : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (add_le_add (div_le_div_of_nonneg_right hC hLR.le) (le_refl (1 : ℝ))) hB) hMR.le
    _ = _ := by
      change B*(C*(M : ℝ)/(L : ℝ)+1)/(M : ℝ)=B*C/(L : ℝ)+B/(M : ℝ)
      field_simp [hMR.ne',hLR.ne']

/-- The full centered selected-rank mean tends to zero. First choose
the physical window length large enough for the packing penalty,
then let the selected-rank cutoff tend to infinity. -/
theorem selectedRank_centered_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b : ℕ} (hb : 2≤b) (x : ℕ → Fin b) (hx : JointAll x)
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
    (shortSelectedRank_tendsto he ⟨C,hC⟩ hz hb x hx w L) (ε/2)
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

/-- The centered selected-rank sum is exactly the scaled block
discrepancy of the output sequence. -/
theorem selectedRank_sum_count {e : ℕ → ℕ} {b k : ℕ}
    (x : ℕ → Fin b) (w : Fin (k+1) → Fin b) (M : ℕ) :
    (∑ t ∈ Finset.range M,selectedRankTerm e x w t) =
      (b : ℝ)^(k+1)*(blockCount (x ∘ e) (List.ofFn w) M : ℝ)-(M : ℝ) := by
  have ht (t : ℕ) : selectedRankTerm e x w t =
      (b : ℝ)^(k+1)*(blockIndicator (x ∘ e) (List.ofFn w) t : ℝ)-1 := by
    have hword : prefixList (fun j => (x ∘ e) (t+j)) (List.ofFn w).length =
        List.ofFn w ↔ (fun i : Fin (k+1) => x (e (t+i.val)))=w := by
      rw [List.length_ofFn]
      change List.ofFn (fun i : Fin (k+1) => x (e (t+i.val))) =
        List.ofFn w ↔ (fun i : Fin (k+1) => x (e (t+i.val))) = w
      exact List.ofFn_inj
    unfold selectedRankTerm centeredSourceWord blockIndicator
    by_cases h : (fun i : Fin (k+1) => x (e (t+i.val))) = w
    · have hv : (prefixList (fun j => (x ∘ e) (t+j)) (List.ofFn w).length ==
          List.ofFn w) = true := beq_iff_eq.mpr (hword.mpr h)
      simp only [if_pos h, if_pos hv, Nat.cast_one, mul_one]
    · have hv : ¬ (prefixList (fun j => (x ∘ e) (t+j)) (List.ofFn w).length ==
          List.ofFn w) = true :=
        fun hbe => h (hword.mp (beq_iff_eq.mp hbe))
      simp only [if_neg h, if_neg hv, Nat.cast_zero, mul_zero]
  calc
    _ = ∑ t ∈ Finset.range M,
        ((b : ℝ)^(k+1)*(blockIndicator (x ∘ e) (List.ofFn w) t : ℝ)-1) :=
      Finset.sum_congr rfl (fun t _ => ht t)
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,← blockCount_eq_sum]
      simp

/-- The scaled block frequency converges to one for every nonempty
output word represented as a finite tuple. -/
theorem selectedWord_scaled_tendsto {e : ℕ → ℕ} (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b : ℕ} (hb : 2≤b) (x : ℕ → Fin b) (hx : JointAll x)
    {k : ℕ} (w : Fin (k+1) → Fin b) :
    Tendsto (fun M : ℕ =>
      (b : ℝ)^(k+1)*(blockCount (x ∘ e) (List.ofFn w) M : ℝ)/(M : ℝ))
      atTop (𝓝 1) := by
  have h := selectedRank_centered_tendsto he hlinear hz hb x hx w
  simp_rw [selectedRank_sum_count] at h
  have h' := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hplus : Tendsto (fun M : ℕ =>
      ((b : ℝ)^(k+1)*(blockCount (x ∘ e) (List.ofFn w) M : ℝ)-(M : ℝ))/(M : ℝ)+1)
      atTop (𝓝 1) := by simpa only [zero_add] using h'
  apply hplus.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hn : (M : ℝ)≠0 := by exact_mod_cast (show M≠0 by omega)
  rw [sub_div,div_self hn,sub_add_cancel]

/-- Affine orthogonality of a linearly growing selector's mask implies
ordinary normality of every jointly affine-normal source after
selection. No affine rank-comparability or mask density limit is used. -/
theorem normalOutput_of_affineOrthogonal (e : ℕ → ℕ) (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (hz : AffineOrthogonal (Kamae1973.rangeIndicator e))
    (b : ℕ) (hb : 2≤b) (x : ℕ → Fin b) (hx : JointAll x) :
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
      have h := selectedWord_scaled_tendsto he hlinear hz hb x hx w
      rw [heq] at h
      simpa only [List.length_cons] using h

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.selectedWindowTerm_tendsto
#print axioms Agafonov.Algthermo.selectedWindowSum_tendsto
#print axioms Agafonov.Algthermo.selectedCutoff_tendsto
#print axioms Agafonov.Algthermo.shortSelectedRank_tendsto
#print axioms Agafonov.Algthermo.selectedRankTerm_abs_le
#print axioms Agafonov.Algthermo.selectedRank_discard_bound
#print axioms Agafonov.Algthermo.selectedRank_normalized_discard_le
#print axioms Agafonov.Algthermo.selectedRank_centered_tendsto
#print axioms Agafonov.Algthermo.selectedRank_sum_count
#print axioms Agafonov.Algthermo.selectedWord_scaled_tendsto
#print axioms Agafonov.Algthermo.normalOutput_of_affineOrthogonal
