module
public import Agafonov.Algthermo.Affine.WindowEntropy
@[expose] public section

/-!
# Stability of finite sample entropy under endpoint edits

An insertion increases the unnormalized sum of log fiber sizes in just one
fiber. A fiber of size `n` contributes at most `log (n + 1) + 1` nats to the
increase. Taking the difference for the context and joint partitions bounds
the change in empirical conditional entropy used in Theorem A and B0.
-/

namespace Agafonov.Algthermo.Affine

open Filter Topology
open scoped BigOperators Classical

private noncomputable def logFiberSum {I A : Type*} (S : Finset I) (x : I → A) : ℝ :=
  ∑ t ∈ S, Real.log (observationCount S x t)

private theorem count_insert {I A : Type*} [DecidableEq I]
    (S : Finset I) (x : I → A)
    {i : I} (hi : i ∉ S) (t : I) :
    observationCount (insert i S) x t = observationCount S x t + if x i = x t then 1 else 0 := by
  classical
  by_cases h : x i = x t
  · simp only [observationCount, Finset.filter_insert, ite_eq_left h]
    exact Finset.card_insert_of_notMem fun hmem => hi (Finset.mem_of_mem_filter i hmem)
  · simp [observationCount, Finset.filter_insert, h]

private theorem logFiberSum_insert_sub_bounds {I A : Type*} [DecidableEq I]
    (S : Finset I) (x : I → A) {i : I} (hi : i ∉ S) :
    0 ≤ logFiberSum (insert i S) x - logFiberSum S x ∧
      logFiberSum (insert i S) x - logFiberSum S x ≤ Real.log ((S.card : ℝ) + 1) + 1 := by
  classical
  let n := observationCount S x i
  let step := Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
  have hformula : logFiberSum (insert i S) x - logFiberSum S x =
      Real.log ((n : ℝ) + 1) + (n : ℝ) * step := by
    have hc : observationCount (insert i S) x i = n + 1 := by
      rw [count_insert S x hi i]
      simp [n]
    have hfiber : (∑ t ∈ S, (Real.log (observationCount (insert i S) x t) -
        Real.log (observationCount S x t))) = (n : ℝ) * step := by
      calc
        _ = ∑ t ∈ S, if x t = x i then step else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [count_insert S x hi t]
          by_cases heq : x t = x i
          · have hcount : observationCount S x t = observationCount S x i := by
              simp only [observationCount, heq]
            simp only [ite_eq_left heq, ite_eq_left heq.symm, hcount, Nat.cast_add, Nat.cast_one, step, n]
          · simp only [ite_eq_right heq, ite_eq_right (Ne.symm heq), add_zero, sub_self]
        _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rfl
    unfold logFiberSum
    rw [Finset.sum_insert hi, add_sub_assoc, ← Finset.sum_sub_distrib, hc, hfiber]
    simp only [Nat.cast_add, Nat.cast_one]
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hb : 0 ≤ (n : ℝ) * step ∧ (n : ℝ) * step ≤ 1 := by
    by_cases hz : n = 0
    · simp [hz]
    · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hp : 0 < (n : ℝ) + 1 := by positivity
      constructor
      · exact mul_nonneg hn.le (sub_nonneg.mpr (Real.log_le_log hn (by linarith)))
      · calc
          _ = (n : ℝ) * Real.log (((n : ℝ) + 1) / n) := by
            rw [Real.log_div hp.ne' hn.ne']
          _ ≤ (n : ℝ) * (((n : ℝ) + 1) / n - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hn)) hn.le
          _ = 1 := by
            field_simp [hn.ne']
            ring
  rw [hformula]
  refine ⟨add_nonneg hlog hb.1, add_le_add ?_ hb.2⟩
  have hcard : n ≤ S.card := Finset.card_filter_le _ _
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hcard 1)

private theorem sampleConditionalBitSum_eq_logFiberSum {I A C : Type*} (S : Finset I)
    (x : I → A) (c : I → C) : sampleConditionalBitSum S x c =
      (logFiberSum S c - logFiberSum S (fun t => (c t,x t))) / Real.log 2 := by
  simp only [sampleConditionalBitSum, logFiberSum, Real.logb, Finset.sum_sub_distrib,
    Finset.sum_div, sub_div]

/-- One insertion or deletion changes the unnormalized conditional entropy by
at most `(log (|S|+1) + 1) / log 2` bits, uniformly in both observation types. -/
theorem abs_sampleConditionalBitSum_insert_sub_le {I A C : Type*} [DecidableEq I]
    (S : Finset I) (x : I → A) (c : I → C) {i : I} (hi : i ∉ S) :
    |sampleConditionalBitSum (insert i S) x c - sampleConditionalBitSum S x c| ≤
      (Real.log ((S.card : ℝ) + 1) + 1) / Real.log 2 := by
  have hc := logFiberSum_insert_sub_bounds S c hi
  have hx := logFiberSum_insert_sub_bounds S (fun t => (c t,x t)) hi
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [sampleConditionalBitSum_eq_logFiberSum, ← sub_div, abs_div, abs_of_pos hlog]
  apply div_le_div_of_nonneg_right _ hlog.le
  exact abs_le.mpr ⟨by linarith only [hc.1, hx.2], by linarith only [hc.2, hx.1]⟩

/-- Replacing one context or outcome (or both at the same index) costs at most
twice the insertion bound. Outside that index the observations agree on the sample. -/
theorem abs_sampleConditionalBitSum_replace_le {I A C : Type*} [DecidableEq I]
    (S : Finset I) (x y : I → A) (c d : I → C) {i : I} (hi : i ∈ S)
    (hx : ∀ t ∈ S.erase i, x t = y t) (hc : ∀ t ∈ S.erase i, c t = d t) :
    |sampleConditionalBitSum S x c - sampleConditionalBitSum S y d| ≤
      2 * ((Real.log (S.card : ℝ) + 1) / Real.log 2) := by
  classical
  let T := S.erase i
  have hT : insert i T = S := Finset.insert_erase hi
  have hnot : i ∉ T := by simp [T]
  have hcard : T.card + 1 = S.card := by
    simpa only [Finset.card_insert_of_notMem hnot] using congrArg Finset.card hT
  have hsame : sampleConditionalBitSum T x c = sampleConditionalBitSum T y d := by
    apply sampleConditionalBitSum_congr
    · intro s hs t ht
      rw [hc s hs, hc t ht]
    · intro s hs t ht
      rw [hc s hs, hc t ht, hx s hs, hx t ht]
  have hleft := abs_sampleConditionalBitSum_insert_sub_le T x c hnot
  have hright := abs_sampleConditionalBitSum_insert_sub_le T y d hnot
  have hcast : (T.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hcard
  rw [hT, hcast] at hleft hright
  rw [hsame] at hleft
  calc
    _ = |(sampleConditionalBitSum S x c - sampleConditionalBitSum T y d) -
        (sampleConditionalBitSum S y d - sampleConditionalBitSum T y d)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith only [hleft, hright])

private theorem abs_sampleConditionalBitSum_union_sub_le {I A C : Type*} [DecidableEq I]
    (S E : Finset I) (x : I → A) (c : I → C) (M : ℕ) (hM : (S ∪ E).card ≤ M) :
    |sampleConditionalBitSum (S ∪ E) x c - sampleConditionalBitSum S x c| ≤
      (E.card : ℝ) * ((Real.log ((M : ℝ) + 1) + 1) / Real.log 2) := by
  classical
  let B := (Real.log ((M : ℝ) + 1) + 1) / Real.log 2
  change _ ≤ (E.card : ℝ) * B
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])
  have hB : 0 ≤ B := div_nonneg (by linarith) hlog.le
  induction E using Finset.induction_on with
  | empty => simp
  | insert i E hi ih =>
      have hu : S ∪ insert i E = insert i (S ∪ E) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert]
        exact or_left_comm
      rw [hu] at hM ⊢
      have hsize : (S ∪ E).card ≤ M :=
        (Finset.card_le_card (Finset.subset_insert i (S ∪ E))).trans hM
      have hedge : |sampleConditionalBitSum (insert i (S ∪ E)) x c -
          sampleConditionalBitSum (S ∪ E) x c| ≤ B := by
        by_cases hmem : i ∈ S ∪ E
        · simpa only [Finset.insert_eq_of_mem hmem, sub_self, abs_zero] using hB
        · refine (abs_sampleConditionalBitSum_insert_sub_le (S ∪ E) x c hmem).trans ?_
          apply div_le_div_of_nonneg_right _ hlog.le
          apply add_le_add_left
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hsize 1)
      have hind := ih hsize
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc
        _ = |(sampleConditionalBitSum (insert i (S ∪ E)) x c - sampleConditionalBitSum (S ∪ E) x c) +
            (sampleConditionalBitSum (S ∪ E) x c - sampleConditionalBitSum S x c)| := by
          congr 1
          ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hedge, hind])

/-- Two samples with the same joint and conditioning partitions on a common
subsample differ by at most one insertion bound per discarded index. -/
theorem abs_sampleConditionalBitSum_compare {I A B C D : Type*} [DecidableEq I]
    (S T U : Finset I) (hUS : U ⊆ S) (hUT : U ⊆ T)
    (x : I → A) (y : I → B) (c : I → C) (d : I → D) (M : ℕ)
    (hS : S.card ≤ M) (hT : T.card ≤ M)
    (hc : ∀ s ∈ U, ∀ t ∈ U, c s = c t ↔ d s = d t)
    (hjoint : ∀ s ∈ U, ∀ t ∈ U, (c s, x s) = (c t, x t) ↔ (d s, y s) = (d t, y t)) :
    |sampleConditionalBitSum S x c - sampleConditionalBitSum T y d| ≤
      (((S \ U).card : ℝ) + (T \ U).card) * ((Real.log ((M : ℝ) + 1) + 1) / Real.log 2) := by
  classical
  have hunion (V : Finset I) (hUV : U ⊆ V) : U ∪ (V \ U) = V := by
    ext t
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (ht | ⟨ht, _⟩)
      · exact hUV ht
      · exact ht
    · intro ht
      by_cases h : t ∈ U
      · exact Or.inl h
      · exact Or.inr ⟨ht,h⟩
  have hleft := abs_sampleConditionalBitSum_union_sub_le U (S \ U) x c M
    (by simpa only [hunion S hUS] using hS)
  have hright := abs_sampleConditionalBitSum_union_sub_le U (T \ U) y d M
    (by simpa only [hunion T hUT] using hT)
  rw [hunion S hUS, sampleConditionalBitSum_congr U x y c d hc hjoint] at hleft
  rw [hunion T hUT] at hright
  rw [add_mul]
  calc
    _ = |(sampleConditionalBitSum S x c - sampleConditionalBitSum U y d) -
        (sampleConditionalBitSum T y d - sampleConditionalBitSum U y d)| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hleft hright)

/-- With sample sizes bounded by the horizon plus a fixed shift, a fixed
number of endpoint edits has a vanishing normalized bound. -/
theorem tendsto_sampleEntropyEditBound (K B : ℕ) : Tendsto
    (fun N : ℕ => (K : ℝ) * ((Real.log ((N : ℝ) + B + 1) + 1) / Real.log 2) / N)
    atTop (𝓝 0) := by
  have htop : Tendsto (fun N : ℕ => (N : ℝ) + B + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (B : ℝ)))).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hbase := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-((B : ℝ) + 1)) 1
    one_ne_zero).comp htop
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + B + 1) / N) atTop (𝓝 0) := by
    convert hbase using 1
    ext N
    simp
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hlog.add hinv).div_const (Real.log 2)).const_mul (K : ℝ)
  simp only [zero_add, zero_div, mul_zero] at h
  convert h using 1
  ext N
  ring

/-- A positive rescaling and a vanishing additive error preserve an upper
limiting lower bound between bounded entropy sequences. -/
theorem mul_limsup_le_limsup_of_eventually_le_add (f g e : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (hf : atTop.IsBoundedUnder (· ≥ ·) f) (hg : atTop.IsBoundedUnder (· ≤ ·) g)
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ N in atTop, a * f N ≤ g N + e N) :
    a * limsup f atTop ≤ limsup g atTop := by
  by_contra! hbad
  let ε := (a * limsup f atTop - limsup g atTop) / 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  have hlo : ∃ᶠ N in atTop, limsup f atTop - ε / a < f N :=
    frequently_lt_of_lt_limsup hf.isCobounded_flip (sub_lt_self _ (div_pos hε ha))
  have hhi : ∀ᶠ N in atTop, g N < limsup g atTop + ε :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε) hg
  have hsmall : ∀ᶠ N in atTop, e N < ε := he.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN, hgN, heN, hle⟩ := (hlo.and_eventually (hhi.and (hsmall.and h))).exists
  have H := mul_lt_mul_of_pos_left hN ha
  rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at H
  dsimp only [ε] at H hgN heN
  linarith only [H, hgN, heN, hle]

end Agafonov.Algthermo.Affine
