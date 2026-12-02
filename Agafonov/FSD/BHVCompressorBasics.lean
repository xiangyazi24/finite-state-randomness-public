import Agafonov.FSD.StatementsBHV
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compression of consecutive input blocks

Finite-prefix estimates for the information-lossless compressors in Bourke,
Hitchcock and Vinodchandran (2005), Section 5 and Lemma 5.7.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The output of a concatenation is the concatenation of its two outputs,
with the second run starting where the first one ends. -/
theorem runFrom_append (C : Compressor) (q : Fin C.states) (u v : Word) :
    C.runFrom q (u ++ v) =
      (C.outputFrom q u ++ C.outputFrom (C.endStateFrom q u) v,
        C.endStateFrom (C.endStateFrom q u) v) := by
  induction u generalizing q with
  | nil => simp [Compressor.runFrom, Compressor.outputFrom, Compressor.endStateFrom]
  | cons b u ih =>
    simp [Compressor.outputFrom, Compressor.endStateFrom] at ih ⊢
    simp only [Compressor.runFrom]
    rw [ih]
    simp only [List.append_assoc]

/-- Information losslessness holds from every reachable control state. -/
theorem runFrom_injective_of_reachable (C : Compressor) (hC : C.IL)
    (v : Word) : Function.Injective (C.runFrom (C.endState v)) := by
  intro u w h
  have hout := congrArg Prod.fst h
  have hstate := congrArg Prod.snd h
  have hall : C.runFrom C.start (v ++ u) = C.runFrom C.start (v ++ w) := by
    rw [runFrom_append, runFrom_append]
    change (C.encode v ++ (C.runFrom (C.endState v) u).1,
      (C.runFrom (C.endState v) u).2) =
      (C.encode v ++ (C.runFrom (C.endState v) w).1,
        (C.runFrom (C.endState v) w).2)
    rw [hout, hstate]
  exact List.append_cancel_left (hC hall)

/-- Each output length is bounded by the number of transitions times
the maximum output length of a transition. -/
theorem outputFrom_length_le (C : Compressor) (q : Fin C.states) (w : Word) :
    (C.outputFrom q w).length ≤ C.maxOutputLength * w.length := by
  classical
  induction w generalizing q with
  | nil => simp [Compressor.outputFrom, Compressor.runFrom]
  | cons b w ih =>
    change (C.out q b ++ C.outputFrom (C.step q b) w).length ≤
      C.maxOutputLength * (w.length + 1)
    have h : (C.out q b).length ≤ C.maxOutputLength :=
      Finset.le_sup (f := fun qb : Fin C.states × Bool => (C.out qb.1 qb.2).length)
        (Finset.mem_univ (q, b))
    rw [List.length_append, Nat.mul_succ]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add (ih _) h)

/-- The block emission lengths sum to the output at the aligned horizon. -/
theorem sum_aligned_output_lengths (C : Compressor) (S : Sequence) (l m : ℕ) :
    (∑ j ∈ Finset.range m,
      (C.outputFrom (C.endState (pref S (j * l)))
        (pref (fun i => S (j * l + i)) l)).length) =
      (C.encode (pref S (m * l))).length := by
  induction m with
  | zero => simp [pref, Compressor.encode, Compressor.outputFrom, Compressor.runFrom]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    change _ = (C.encode (prefixList S (m * l + l))).length
    rw [prefix_add]
    change _ = (C.runFrom C.start
      (prefixList S (m * l) ++ prefixList (fun i => S (m * l + i)) l)).1.length
    rw [runFrom_append, List.length_append]
    rfl

/-- Every prefix compression ratio lies between zero and the maximum single-bit
output length. -/
theorem compressor_prefixRatio_bounds (C : Compressor) (S : Sequence) (n : ℕ) :
    0 ≤ C.prefixRatio S n ∧ C.prefixRatio S n ≤ C.maxOutputLength := by
  unfold Compressor.prefixRatio
  constructor
  · positivity
  · by_cases hn : n = 0
    · simp [hn]
    · have h : (C.encode (pref S n)).length ≤ C.maxOutputLength * n := by
        simpa only [Compressor.encode, pref, List.length_ofFn] using
          outputFrom_length_le C C.start (pref S n)
      exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr (by exact_mod_cast h)

/-- A positive stride gives a cofinal sequence of input horizons. -/
theorem aligned_horizons_tendsto {l : ℕ} (hl : 0 < l) :
    Tendsto (fun n : ℕ => (n + 1) * l) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨N, fun n hn => hn.trans ?_⟩
  have h := Nat.mul_le_mul_left (n + 1) hl
  rw [Nat.mul_one] at h
  exact (Nat.le_succ n).trans h

private theorem prefix_output_length_add (C : Compressor) (S : Sequence) (n t : ℕ) :
    (C.encode (pref S (n + t))).length =
      (C.encode (pref S n)).length +
        (C.outputFrom (C.endState (pref S n)) (pref (fun i => S (n + i)) t)).length := by
  change (C.encode (prefixList S (n + t))).length = _
  rw [prefix_add]
  unfold Compressor.encode Compressor.outputFrom
  rw [runFrom_append, List.length_append]
  rfl

private theorem prefixRatio_sub_le (C : Compressor) (S : Sequence) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    C.prefixRatio S n - C.prefixRatio S m ≤
        (C.maxOutputLength : ℝ) * (n - m : ℕ) / n ∧
    C.prefixRatio S m - C.prefixRatio S n ≤
        (C.maxOutputLength : ℝ) * (n - m : ℕ) / n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < (m : ℝ) + t := by positivity
  let v := (C.outputFrom (C.endState (pref S m))
    (pref (fun i => S (m + i)) t)).length
  have hv : v ≤ C.maxOutputLength * t := by
    simpa only [v, pref, List.length_ofFn] using
      outputFrom_length_le C (C.endState (pref S m)) (pref (fun i => S (m + i)) t)
  have hvR : (v : ℝ) ≤ (C.maxOutputLength : ℝ) * t := by exact_mod_cast hv
  have hiden : C.prefixRatio S (m + t) =
      ((m : ℝ) * C.prefixRatio S m + v) / ((m : ℝ) + t) := by
    unfold Compressor.prefixRatio
    rw [prefix_output_length_add]
    push_cast
    congr 1
    dsimp only [v]
    rw [mul_div_cancel₀ _ hmR.ne']
  rw [hiden, Nat.add_sub_cancel_left, Nat.cast_add]
  constructor
  · have hid :
        ((m : ℝ) * C.prefixRatio S m + v) / ((m : ℝ) + t) - C.prefixRatio S m =
          ((v : ℝ) - (t : ℝ) * C.prefixRatio S m) / ((m : ℝ) + t) := by
      field_simp
      ring
    rw [hid]
    apply div_le_div_of_nonneg_right _ hpos.le
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
      (compressor_prefixRatio_bounds C S m).1
    linarith only [hvR, h]
  · have hid :
        C.prefixRatio S m - ((m : ℝ) * C.prefixRatio S m + v) / ((m : ℝ) + t) =
          ((t : ℝ) * C.prefixRatio S m - v) / ((m : ℝ) + t) := by
      field_simp
      ring
    rw [hid]
    apply div_le_div_of_nonneg_right _ hpos.le
    have h := mul_le_mul_of_nonneg_right (compressor_prefixRatio_bounds C S m).2
      (Nat.cast_nonneg (α := ℝ) t)
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    linarith only [h, hv0]

/-- A bounded real sequence and an aligned subsequence have equal limiting rates
when every large index has a nearby aligned approximation with vanishing error. -/
theorem liminf_limsup_eq_of_aligned {f : ℕ → ℝ} {a b : ℕ → ℕ} {e : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, f (a (b n)) - e n ≤ f n ∧ f n ≤ f (a (b n)) + e n)
    (hlo : ∃ L : ℝ, ∀ n, L ≤ f n) (hhi : ∃ U : ℝ, ∀ n, f n ≤ U) :
    liminf (f ∘ a) atTop = liminf f atTop ∧
      limsup (f ∘ a) atTop = limsup f atTop := by
  obtain ⟨L, hL⟩ := hlo
  obtain ⟨U, hU⟩ := hhi
  have flo : atTop.IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall hL)
  have fhi : atTop.IsBoundedUnder (· ≤ ·) f := isBoundedUnder_of_eventually_le
    (Eventually.of_forall hU)
  have alo : atTop.IsBoundedUnder (· ≥ ·) (f ∘ a) := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (fun n => hL (a n)))
  have ahi : atTop.IsBoundedUnder (· ≤ ·) (f ∘ a) := isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun n => hU (a n)))
  constructor
  · apply le_antisymm _ (ha.liminf_le_liminf_comp
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hU)).isCobounded_flip flo)
    by_contra! hh
    obtain ⟨r, hr, hr'⟩ := exists_between hh
    have hmid : (r + liminf (f ∘ a) atTop) / 2 < liminf (f ∘ a) atTop := by linarith
    have h1 := hb.eventually (eventually_lt_of_lt_liminf hmid alo)
    have h2 := he.eventually (eventually_lt_nhds
      (show (0 : ℝ) < (liminf (f ∘ a) atTop - r) / 2 by linarith))
    have h3 : ∀ᶠ n in atTop, r ≤ f n := by
      filter_upwards [h1, h2, h] with n hn he' h'
      change _ < f (a (b n)) at hn
      linarith only [hn, he', h'.1]
    exact (not_le_of_gt hr) (le_liminf_of_le fhi.isCobounded_flip h3)
  · apply le_antisymm (ha.limsup_comp_le_limsup
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hL)).isCobounded_flip fhi) _
    by_contra! hh
    obtain ⟨r, hr, hr'⟩ := exists_between hh
    have hmid : limsup (f ∘ a) atTop < (r + limsup (f ∘ a) atTop) / 2 := by linarith
    have h1 := hb.eventually (eventually_lt_of_limsup_lt hmid ahi)
    have h2 := he.eventually (eventually_lt_nhds
      (show (0 : ℝ) < (r - limsup (f ∘ a) atTop) / 2 by linarith))
    have h3 : ∀ᶠ n in atTop, f n ≤ r := by
      filter_upwards [h1, h2, h] with n hn he' h'
      change f (a (b n)) < _ at hn
      linarith only [hn, he', h'.2]
    exact (not_le_of_gt hr') (limsup_le_of_le flo.isCobounded_flip h3)

/-- Both rates of a fixed compressor are computed at positive aligned horizons
(Bourke, Hitchcock and Vinodchandran, 2005, Lemmas 5.6 and 5.7). -/
theorem compressor_aligned_rates (C : Compressor) (S : Sequence) {l : ℕ} (hl : 0 < l) :
    liminf (fun n => C.prefixRatio S ((n + 1) * l)) atTop = C.ratio S ∧
      limsup (fun n => C.prefixRatio S ((n + 1) * l)) atTop = upperRatio C S := by
  let a (n : ℕ) := (n + 1) * l
  let b (n : ℕ) := n / l - 1
  let e (n : ℕ) := (C.maxOutputLength : ℝ) * (l : ℝ) / (n : ℝ)
  have ha : Tendsto a atTop atTop := aligned_horizons_tendsto hl
  have hb : Tendsto b atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (le_of_eq (map_div_atTop_eq_nat l hl))
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hf : ∀ᶠ n : ℕ in atTop,
      C.prefixRatio S (a (b n)) - e n ≤ C.prefixRatio S n ∧
        C.prefixRatio S n ≤ C.prefixRatio S (a (b n)) + e n := by
    filter_upwards [eventually_ge_atTop l] with n hn
    have hdiv : 0 < n / l := (Nat.le_div_iff_mul_le hl).mpr (by simpa using hn)
    have hab : a (b n) = n / l * l := by simp only [a, b, Nat.sub_add_cancel hdiv]
    have habn : a (b n) ≤ n := by rw [hab]; exact Nat.div_mul_le_self _ _
    have habpos : 0 < a (b n) := by rw [hab]; exact Nat.mul_pos hdiv hl
    have hrem : n - a (b n) ≤ l := by
      have h := Nat.mod_add_div n l
      have hmod := Nat.mod_lt n hl
      rw [hab, Nat.mul_comm (n / l)]
      omega
    have hle : (C.maxOutputLength : ℝ) * (n - a (b n) : ℕ) / n ≤ e n :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hrem) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    obtain ⟨h₁, h₂⟩ := prefixRatio_sub_le C S habpos habn
    constructor
    · linarith only [h₂, hle]
    · linarith only [h₁, hle]
  obtain ⟨hli, hls⟩ := liminf_limsup_eq_of_aligned ha hb he hf
    ⟨0, fun n => (compressor_prefixRatio_bounds C S n).1⟩
    ⟨C.maxOutputLength, fun n => (compressor_prefixRatio_bounds C S n).2⟩
  refine ⟨hli, hls.trans ?_⟩
  unfold upperRatio prefixRatio
  change _ = limsup (C.prefixRatio S ∘ fun n : ℕ => n + 1) atTop
  rw [limsup_comp, map_add_atTop_eq_nat]

/-- Bounded real samples preserve an affine inequality in both limit directions.
This is used to normalize the aligned entropy inequalities of Section 5. -/
theorem limits_le_affine {f g : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : ∃ L U : ℝ, ∀ n, L ≤ f n ∧ f n ≤ U)
    (hg : ∃ L U : ℝ, ∀ n, L ≤ g n ∧ g n ≤ U)
    (h : ∀ᶠ n in atTop, f n ≤ a * g n + b) :
    liminf f atTop ≤ a * liminf g atTop + b ∧
      limsup f atTop ≤ a * limsup g atTop + b := by
  obtain ⟨L, U, hf⟩ := hf
  obtain ⟨L', U', hg⟩ := hg
  have flo : atTop.IsBoundedUnder (· ≥ ·) f := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (fun n => (hf n).1))
  have glo : atTop.IsBoundedUnder (· ≥ ·) g := isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (fun n => (hg n).1))
  have ghi : atTop.IsBoundedUnder (· ≤ ·) g := isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun n => (hg n).2))
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hfreq : ∃ᶠ n in atTop, g n < liminf g atTop + ε / a :=
      frequently_lt_of_liminf_lt ghi.isCobounded_flip
        (lt_add_of_pos_right _ (div_pos hε ha))
    apply liminf_le_of_frequently_le _ flo
    exact (hfreq.and_eventually h).mono (fun n hn => by
      have hle := mul_le_mul_of_nonneg_left hn.1.le ha.le
      rw [mul_add, mul_div_cancel₀ _ ha.ne'] at hle
      linarith only [hn.2, hle])
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hev : ∀ᶠ n in atTop, g n < limsup g atTop + ε / a :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (div_pos hε ha)) ghi
    apply limsup_le_of_le flo.isCobounded_flip
    filter_upwards [hev, h] with n hn he
    have hle := mul_le_mul_of_nonneg_left hn.le ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at hle
    linarith only [he, hle]

/-- The lower and upper rates of a fixed compressor lie between zero and its
maximum per-transition output length (BHV, Section 5.3). -/
theorem compressor_rates_bounded (C : Compressor) (S : Sequence) :
    (0 ≤ C.ratio S ∧ C.ratio S ≤ C.maxOutputLength) ∧
    (0 ≤ upperRatio C S ∧ upperRatio C S ≤ C.maxOutputLength) := by
  let r := C.prefixRatio S
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ r n :=
    Eventually.of_forall (fun n => (compressor_prefixRatio_bounds C S n).1)
  have h1 : ∀ᶠ n : ℕ in atTop, r n ≤ C.maxOutputLength :=
    Eventually.of_forall (fun n => (compressor_prefixRatio_bounds C S n).2)
  have hlo := isBoundedUnder_of_eventually_ge h0
  have hhi := isBoundedUnder_of_eventually_le h1
  have hl := le_liminf_of_le hhi.isCobounded_flip h0
  have hu := limsup_le_of_le hlo.isCobounded_flip h1
  have hlu := liminf_le_limsup hhi hlo
  unfold upperRatio prefixRatio
  rw [limsup_nat_add]
  exact ⟨⟨hl, hlu.trans hu⟩, ⟨hl.trans hlu, hu⟩⟩

#print axioms runFrom_append
#print axioms runFrom_injective_of_reachable
#print axioms outputFrom_length_le
#print axioms sum_aligned_output_lengths
#print axioms compressor_prefixRatio_bounds
#print axioms compressor_rates_bounded
#print axioms aligned_horizons_tendsto
#print axioms liminf_limsup_eq_of_aligned
#print axioms compressor_aligned_rates
#print axioms limits_le_affine

end
end Agafonov.FSD.BHV
