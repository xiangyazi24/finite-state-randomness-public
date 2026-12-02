import Agafonov.Algthermo.AffineSelection
import Agafonov.Kamae1973.SelectorCounting
import Agafonov.RealNormality
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Fintype.EquivFin

/-!
# Affine mask tests and selected positions

The centered cylinder test at distinct affine offsets has mean zero.
On a selector's physical range, a one-letter centered test counts
exactly the corresponding selected-rank letters. A short selected
window also determines its unique ordered list of physical offsets.
-/

namespace Agafonov.Algthermo

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The centered indicator of a prescribed uniform-product source word. -/
def centeredSourceWord {b k : ℕ} (w : Fin k → Fin b)
    (a : Fin k → Fin b) : ℝ :=
  (if a = w then (b : ℝ) ^ k else 0) - 1

/-- The source-word test has zero mean under the unnormalized
uniform counting measure on all words. -/
theorem centeredSourceWord_sum {b k : ℕ} (w : Fin k → Fin b) :
    (∑ a : Fin k → Fin b, centeredSourceWord w a) = 0 := by
  classical
  simp only [centeredSourceWord, Finset.sum_sub_distrib]
  have hsingle :
      (∑ a : Fin k → Fin b,
        if a = w then (b : ℝ) ^ k else 0) = (b : ℝ) ^ k := by
    simp
  rw [hsingle]
  have hcard :
      (∑ _a : Fin k → Fin b, (1 : ℝ)) = (b : ℝ) ^ k := by
    simp
  rw [hcard]
  ring

/-- Positive unit-slope affine form of a natural offset. -/
def offsetAffineForm (d : ℕ) : AffineForm :=
  ⟨1, by decide, d⟩

theorem offsetAffineForm_cell (d n : ℕ) :
    (offsetAffineForm d).cell n = n + d := by
  change (((1 : ℤ) * (n : ℤ) + (d : ℤ)).toNat) = n + d
  rw [one_mul, ← Nat.cast_add, Int.toNat_natCast]

/-- A finite test at distinct offsets inherits centered affine
orthogonality, including families with repeated slope one. -/
theorem offsetWordOrthogonality {z : ℕ → Bool}
    (hz : AffineOrthogonal z)
    {b : ℕ} (hb : 2 ≤ b) {x : ℕ → Fin b} (hx : JointAll x)
    {k L : ℕ} (d : Fin k → Fin L) (hd : Function.Injective d)
    (w : Fin k → Fin b) (test : (Fin L → Bool) → ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N,
        centeredSourceWord w (fun i => x (n + (d i).val)) *
          test (fun j => z (n + j.val))) / (N : ℝ))
      atTop (𝓝 0) := by
  let f : Fin k → AffineForm := fun i => offsetAffineForm (d i).val
  let g : Fin L → AffineForm := fun j => offsetAffineForm j.val
  have hf : Function.Injective f := by
    intro i j heq
    apply hd
    apply Fin.ext
    have hoff := congrArg AffineForm.offset heq
    change ((d i).val : ℤ) = ((d j).val : ℤ) at hoff
    exact_mod_cast hoff
  have h := hz b hb x hx k L f g hf
      (centeredSourceWord w) test (centeredSourceWord_sum w)
  have hterm (n : ℕ) :
      centeredSourceWord w (fun i => x ((f i).cell n)) *
          test (fun j => z ((g j).cell n)) =
        centeredSourceWord w (fun i => x (n + (d i).val)) *
          test (fun j => z (n + j.val)) := by
    have hfirst :
        (fun i => x ((f i).cell n)) =
          (fun i => x (n + (d i).val)) := by
      funext i
      exact congrArg x (offsetAffineForm_cell (d i).val n)
    have hsecond :
        (fun j => z ((g j).cell n)) =
          (fun j => z (n + j.val)) := by
      funext j
      exact congrArg z (offsetAffineForm_cell j.val n)
    rw [hfirst, hsecond]
  have heq :
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          centeredSourceWord w (fun i => x ((f i).cell n)) *
            test (fun j => z ((g j).cell n))) / (N : ℝ)) =
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          centeredSourceWord w (fun i => x (n + (d i).val)) *
            test (fun j => z (n + j.val))) / (N : ℝ)) := by
    funext N
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact hterm n
  rw [heq] at h
  exact h

/-- Ordered offsets of the first k+1 selected cells when they fit
inside a length-L physical window. -/
def selectedOffsets {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (hshort : e (t + k) < e t + L) :
    Fin (k + 1) → Fin L :=
  fun i =>
    ⟨e (t + i.val) - e t, by
      have hi : t + i.val ≤ t + k := by omega
      have hlow : e t ≤ e (t + i.val) := he.monotone (by omega)
      have hhigh : e (t + i.val) ≤ e (t + k) := he.monotone hi
      omega⟩

theorem selectedOffsets_zero {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (hshort : e (t + k) < e t + L) :
    (selectedOffsets he t k L hshort 0).val = 0 := by
  simp [selectedOffsets]

theorem selectedOffsets_strictMono {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (hshort : e (t + k) < e t + L) :
    StrictMono (selectedOffsets he t k L hshort) := by
  intro i j hij
  apply Fin.lt_def.mpr
  change e (t + i.val) - e t < e (t + j.val) - e t
  have hlt : t + i.val < t + j.val := by omega
  have hstep := he hlt
  have hlow : e t ≤ e (t + i.val) := he.monotone (by omega)
  omega

theorem selectedOffsets_last {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (hshort : e (t + k) < e t + L) :
    (selectedOffsets he t k L hshort (Fin.last k)).val =
      e (t + k) - e t := by
  rfl

/-- A finite mask records exactly the selected offsets up to and
including the last requested selected cell. -/
def maskOffsetPattern {k L : ℕ}
    (d : Fin (k + 1) → Fin L) (a : Fin L → Bool) : Prop :=
  ∀ j : Fin L, j ≤ d (Fin.last k) →
    (a j = true ↔ ∃ i : Fin (k + 1), d i = j)

/-- Every genuinely short window satisfies its exact mask pattern. -/
theorem selectedOffsets_mask {e : ℕ → ℕ} (he : StrictMono e)
    (t k L : ℕ) (hshort : e (t + k) < e t + L) :
    maskOffsetPattern (selectedOffsets he t k L hshort)
      (fun j => Kamae1973.rangeIndicator e (e t + j.val)) := by
  let d := selectedOffsets he t k L hshort
  intro j hj
  have hlast : (d (Fin.last k)).val = e (t + k) - e t :=
    selectedOffsets_last he t k L hshort
  have hbase : e t ≤ e (t + k) := he.monotone (by omega)
  have hjval : j.val ≤ (d (Fin.last k)).val := hj
  have hjbound : j.val ≤ e (t + k) - e t := by omega
  constructor
  · intro hjmask
    obtain ⟨m, hm⟩ :=
      (Kamae1973.rangeIndicator_eq_true_iff e (e t + j.val)).mp hjmask
    have hlower : e t ≤ e m := by omega
    have hupper : e m ≤ e (t + k) := by omega
    have ht : t ≤ m := by
      by_cases h : t ≤ m
      · exact h
      · have hlt : m < t := Nat.lt_of_not_ge h
        have heq := he hlt
        omega
    have hk : m ≤ t + k := by
      by_cases h : m ≤ t + k
      · exact h
      · have hlt : t + k < m := Nat.lt_of_not_ge h
        have heq := he hlt
        omega
    let i : Fin (k + 1) := ⟨m - t, by omega⟩
    refine ⟨i, ?_⟩
    apply Fin.ext
    have htm : t + (m - t) = m := by omega
    change e (t + (m - t)) - e t = j.val
    rw [htm, hm]
    omega
  · rintro ⟨i, hi⟩
    apply (Kamae1973.rangeIndicator_eq_true_iff e (e t + j.val)).mpr
    refine ⟨t + i.val, ?_⟩
    have hlow : e t ≤ e (t + i.val) := he.monotone (by omega)
    have hoff : e (t + i.val) - e t = j.val := by
      simpa [d, selectedOffsets] using congrArg Fin.val hi
    omega

/-- Every selected rank before M corresponds to exactly one mask
position below e(M). -/
theorem selectedRange_filter {e : ℕ → ℕ} (he : StrictMono e)
    (M : ℕ) :
    (Finset.range (e M)).filter
        (fun n => Kamae1973.rangeIndicator e n = true) =
      (Finset.range M).image e := by
  classical
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hn, hmask⟩
    obtain ⟨j, hj⟩ := (Kamae1973.rangeIndicator_eq_true_iff e n).mp hmask
    refine ⟨j, ?_, ?_⟩
    · have : e j < e M := by simpa [hj] using hn
      exact (he.lt_iff_lt).mp this
    · exact hj
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(he.lt_iff_lt).mpr hj, ?_⟩
    exact (Kamae1973.rangeIndicator_eq_true_iff e (e j)).mpr ⟨j, rfl⟩

/-- Centered one-letter source test on the selected mask positions.
The physical cutoff is exactly the M-th selected position. -/
theorem selectedLetter_weighted_sum {b : ℕ}
    (e : ℕ → ℕ) (he : StrictMono e)
    (x : ℕ → Fin b) (a : Fin b) (M : ℕ) :
    (∑ n ∈ Finset.range (e M),
      ((if x n = a then (b : ℝ) else 0) - 1) *
        (if Kamae1973.rangeIndicator e n = true then (1 : ℝ) else 0)) =
      (b : ℝ) *
        (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ) -
          (M : ℝ) := by
  classical
  let z := Kamae1973.rangeIndicator e
  have hset := selectedRange_filter he M
  have hsum :
      (∑ j ∈ Finset.range M,
        if x (e j) = a then (b : ℝ) else 0) =
      (b : ℝ) *
        (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ) := by
    calc
      _ = ∑ j ∈ (Finset.range M).filter (fun j => x (e j) = a),
          (b : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by
        simp [nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ n ∈ (Finset.range (e M)).filter (fun n => z n = true),
          ((if x n = a then (b : ℝ) else 0) - 1) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : z n = true <;> simp [z, h]
    _ = ∑ j ∈ Finset.range M,
          ((if x (e j) = a then (b : ℝ) else 0) - 1) := by
      rw [show (Finset.range (e M)).filter (fun n => z n = true) =
        (Finset.range M).image e from hset]
      exact Finset.sum_image (fun i _ j _ hij => he.injective hij)
    _ = _ := by
      rw [Finset.sum_sub_distrib, hsum]
      simp

/-- The affine orthogonality test for one source letter is precisely
the centered count at selected physical positions. -/
theorem selectedLetter_centered_tendsto
    (e : ℕ → ℕ) (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (horth : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : JointAll x) (a : Fin b) :
    Tendsto (fun M : ℕ =>
      ((b : ℝ) *
        (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ) -
          (M : ℝ)) / (M : ℝ)) atTop (𝓝 0) := by
  classical
  let z := Kamae1973.rangeIndicator e
  let form : Fin 1 → AffineForm := fun _ => offsetAffineForm 0
  let u : (Fin 1 → Fin b) → ℝ :=
    fun y => (if y 0 = a then (b : ℝ) else 0) - 1
  let v : (Fin 1 → Bool) → ℝ :=
    fun y => if y 0 = true then (1 : ℝ) else 0
  let word : Fin 1 → Fin b := fun _ => a
  have hsource : u = centeredSourceWord word := by
    funext y
    have heq : y 0 = a ↔ y = word := by
      constructor
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        simpa [hi, word] using h
      · intro h
        simpa [word] using congrArg (fun v : Fin 1 → Fin b => v 0) h
    change ((if y 0 = a then (b : ℝ) else 0) - 1) =
      ((if y = word then (b : ℝ) ^ 1 else 0) - 1)
    by_cases hy : y 0 = a
    · have hword : y = word := heq.mp hy
      simp only [if_pos hy, if_pos hword, pow_one]
    · have hword : y ≠ word := fun hw => hy (heq.mpr hw)
      simp only [if_neg hy, if_neg hword]
  have hmean : (∑ y : Fin 1 → Fin b, u y) = 0 := by
    rw [hsource]
    exact centeredSourceWord_sum word
  have hinj : Function.Injective form := by
    intro i j _
    exact Subsingleton.elim i j
  have htest := horth b hb x hx 1 1 form form hinj u v hmean
  let F : ℕ → ℝ := fun N =>
    ∑ n ∈ Finset.range N,
      ((if x n = a then (b : ℝ) else 0) - 1) *
        (if z n = true then (1 : ℝ) else 0)
  have hterm (n : ℕ) :
      u (fun i => x ((form i).cell n)) *
          v (fun j => z ((form j).cell n)) =
      ((if x n = a then (b : ℝ) else 0) - 1) *
          (if z n = true then (1 : ℝ) else 0) := by
    simp [u, v, form, offsetAffineForm_cell]
  have heq :
      (fun N : ℕ =>
        (∑ n ∈ Finset.range N,
          u (fun i => x ((form i).cell n)) *
            v (fun j => z ((form j).cell n))) / (N : ℝ)) =
      (fun N : ℕ => F N / (N : ℝ)) := by
    funext N
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact hterm n
  rw [heq] at htest
  have hcomposition : Tendsto (fun M => F (e M) / (e M : ℝ))
      atTop (𝓝 0) := htest.comp he.tendsto_atTop
  obtain ⟨C, hC⟩ := hlinear
  have hbound :
      Filter.atTop.IsBoundedUnder (· ≤ ·)
        (norm ∘ fun M : ℕ => (e M : ℝ) / (M : ℝ)) := by
    refine ⟨max C 0, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hC, Filter.eventually_ge_atTop (1 : ℕ)] with M hCM hM
    have hm : 0 < M := by omega
    have hmr : (0 : ℝ) < M := by exact_mod_cast hm
    have hnonneg : 0 ≤ (e M : ℝ) / (M : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hmr.le
    have hupper : (e M : ℝ) / (M : ℝ) ≤ C :=
      (div_le_iff₀ hmr).2 hCM
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      using hupper.trans (le_max_left C 0)
  have hproduct :
      Tendsto (fun M : ℕ =>
        (F (e M) / (e M : ℝ)) * ((e M : ℝ) / (M : ℝ)))
        atTop (𝓝 0) :=
    Filter.Tendsto.zero_mul_isBoundedUnder_le hcomposition hbound
  have hcount (M : ℕ) :
      F (e M) = (b : ℝ) *
          (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ) -
            (M : ℝ) := by
    exact selectedLetter_weighted_sum e he x a M
  have heventual :
      ∀ᶠ M : ℕ in atTop,
        (F (e M) / (e M : ℝ)) * ((e M : ℝ) / (M : ℝ)) =
          ((b : ℝ) *
            (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ) -
              (M : ℝ)) / (M : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hpos : 0 < M := by omega
    have hMnonzero : (M : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hpos)
    have hepos : 0 < e M := lt_of_lt_of_le hpos (he.id_le M)
    have henonzero : (e M : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hepos)
    rw [hcount]
    field_simp [hMnonzero, henonzero]
  exact hproduct.congr' heventual

/-- The one-letter frequency on the selected rank axis is uniform.
The proof uses the selector's exact physical cutoff, not a density limit. -/
theorem selectedLetter_frequency
    (e : ℕ → ℕ) (he : StrictMono e)
    (hlinear : Kamae1973.HasLinearGrowth e)
    (horth : AffineOrthogonal (Kamae1973.rangeIndicator e))
    {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : JointAll x) (a : Fin b) :
    Tendsto (frequency (fun j => x (e j) = a))
      atTop (𝓝 (1 / (b : ℝ))) := by
  have hcenter :=
    selectedLetter_centered_tendsto e he hlinear horth hb x hx a
  let T : ℕ → ℝ := fun M =>
    (((Finset.range M).filter (fun j => x (e j) = a)).card : ℝ)
  have hplus :
      Tendsto (fun M : ℕ =>
        (((b : ℝ) * T M - (M : ℝ)) / (M : ℝ)) + 1)
        atTop (𝓝 1) := by
    simpa only [zero_add] using hcenter.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hscale :
      Tendsto (fun M : ℕ => (b : ℝ) * (T M / (M : ℝ)))
        atTop (𝓝 1) := by
    apply Tendsto.congr' _ hplus
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
    have hn : (M : ℝ) ≠ 0 := by
      have hm : 0 < M := by omega
      exact_mod_cast (Nat.ne_of_gt hm)
    dsimp [T]
    field_simp [hn]
    ring
  have hbnonzero : (b : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : b ≠ 0)
  have hmul :
      Tendsto (fun M : ℕ =>
        (b : ℝ)⁻¹ * ((b : ℝ) * (T M / (M : ℝ))))
        atTop (𝓝 ((b : ℝ)⁻¹)) := by
    simpa using hscale.const_mul (b : ℝ)⁻¹
  have hfinal :
      Tendsto (fun M : ℕ => T M / (M : ℝ))
        atTop (𝓝 ((b : ℝ)⁻¹)) := by
    convert hmul using 1
    funext M
    rw [← mul_assoc, inv_mul_cancel₀ hbnonzero, one_mul]
  have hfreq :
      frequency (fun j => x (e j) = a) =
        (fun M : ℕ => T M / (M : ℝ)) := by
    classical
    funext M
    dsimp only [frequency, T]
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / (M : ℝ))
    ext j
    simp only [Finset.mem_filter]
  rw [hfreq]
  simpa only [one_div] using hfinal

/-- A conditional empirical entropy contribution is nonnegative. -/
theorem conditionalBits_nonnegative {A D : Type*}
    (z : ℕ → A) (obs : ℕ → D) (N : ℕ) :
    0 ≤ conditionalBits z obs N := by
  classical
  unfold conditionalBits
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro t ht
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  let I := Finset.Icc 1 N
  have hd : 0 < (I.filter (fun u => obs u = obs t ∧ z u = z t)).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl, rfl⟩⟩
  apply (one_le_div (Nat.cast_pos.mpr hd)).2
  have hsubset :
      I.filter (fun u => obs u = obs t ∧ z u = z t) ⊆
      I.filter (fun u => obs u = obs t) := by
    intro u hu
    obtain ⟨hI, hEq⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hI, hEq.1⟩
  exact_mod_cast Finset.card_le_card hsubset

/-- The affine-past entropy of a Boolean mask cannot be negative. -/
theorem boolPastEntropy_nonnegative (z : ℕ → Bool) :
    0 ≤ pastEntropy z := by
  letI : Nonempty PastContext :=
    ⟨⟨[], 1, by decide, ∅, by simp⟩⟩
  have hlim (C : PastContext) :
      0 ≤ limsup (fun N => conditionalBits z (C.observe z N) N) atTop := by
    let f := fun N => conditionalBits z (C.observe z N) N
    change 0 ≤ limsup f atTop
    by_cases hbound : Filter.atTop.IsBoundedUnder (· ≤ ·) f
    · exact le_limsup_of_frequently_le
        (Eventually.of_forall (fun N =>
          conditionalBits_nonnegative z (C.observe z N) N)).frequently hbound
    · have hempty : {a : ℝ | ∀ᶠ N in atTop, f N ≤ a} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hbound ⟨a, ha⟩
      rw [limsup_eq, hempty, Real.sInf_empty]
  exact le_ciInf hlim


/-- Relabel a finite past observation without changing its two clock coordinates. -/
private def recodeContextObservation {A B : Type*} (e : A ≃ B)
    (o : ℕ × ℕ × List (Option A)) : ℕ × ℕ × List (Option B) :=
  (o.1, o.2.1, o.2.2.map (Option.map e))

private theorem recodeContextObservation_left {A B : Type*}
    (e : A ≃ B) (o : ℕ × ℕ × List (Option A)) :
    recodeContextObservation e.symm (recodeContextObservation e o) = o := by
  rcases o with ⟨phase, count, words⟩
  have hopt (v : Option A) :
      Option.map e.symm (Option.map e v) = v := by
    cases v with
    | none => rfl
    | some a => simp only [Option.map_some, Equiv.symm_apply_apply]
  have hwords :
      (words.map (Option.map e)).map (Option.map e.symm) = words := by
    induction words with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.map_cons, hopt, ih]
  change (phase, count,
    (words.map (Option.map e)).map (Option.map e.symm)) = (phase, count, words)
  rw [hwords]

private theorem recodeContextObservation_injective {A B : Type*}
    (e : A ≃ B) : Function.Injective (recodeContextObservation e) := by
  intro a b h
  have hback := congrArg (recodeContextObservation e.symm) h
  simpa only [recodeContextObservation_left] using hback

/-- Past-coordinate reads commute with an alphabet equivalence. -/
private theorem pastRead_recode {A B : Type*} (e : A ≃ B)
    (z : ℕ → A) (a : PastForm) (t : ℕ) :
    pastRead (e ∘ z) a t = Option.map e (pastRead z a t) := by
  let u : ℚ := a.slope * (t : ℚ) + a.offset
  change
    (if u.den = 1 ∧ 0 ≤ u ∧ u < (t : ℚ) then
      some (e (z u.num.toNat)) else none) =
    Option.map e (if u.den = 1 ∧ 0 ≤ u ∧ u < (t : ℚ) then
      some (z u.num.toNat) else none)
  by_cases h : u.den = 1 ∧ 0 ≤ u ∧ u < (t : ℚ)
  · simp only [if_pos h, Option.map_some]
  · simp only [if_neg h, Option.map_none]

/-- The complete observed past transforms by the same injective relabeling. -/
theorem pastObservation_recode {A B : Type*} (e : A ≃ B)
    (z : ℕ → A) (C : PastContext) (N t : ℕ) :
    C.observe (e ∘ z) N t =
      recodeContextObservation e (C.observe z N t) := by
  dsimp only [PastContext.observe, recodeContextObservation]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change C.forms.map (fun a => pastRead (e ∘ z) a t) =
        (C.forms.map (fun a => pastRead z a t)).map (Option.map e)
      rw [List.map_map]
      apply List.map_congr_left
      intro a _
      exact pastRead_recode e z a t

/-- Finite conditional entropy is invariant under injective relabelings
of both the sampled symbols and the conditioning observations. -/
theorem conditionalBits_injective {A B C D : Type*}
    (f : A → B) (hf : Function.Injective f)
    (g : C → D) (hg : Function.Injective g)
    (z : ℕ → A) (c : ℕ → C) (N : ℕ) :
    conditionalBits (f ∘ z) (g ∘ c) N = conditionalBits z c N := by
  classical
  unfold conditionalBits
  simp only [Function.comp_apply, hf.eq_iff, hg.eq_iff]

/-- Alphabet equivalences preserve the exact infimum of upper
empirical conditional entropy over all finite past contexts. -/
theorem pastEntropy_recode {A B : Type*} (e : A ≃ B)
    (z : ℕ → A) : pastEntropy (e ∘ z) = pastEntropy z := by
  have heq (C : PastContext) (N : ℕ) :
      conditionalBits (e ∘ z) (C.observe (e ∘ z) N) N =
        conditionalBits z (C.observe z N) N := by
    have hobs : C.observe (e ∘ z) N =
        recodeContextObservation e ∘ C.observe z N := by
      funext t
      exact pastObservation_recode e z C N t
    rw [hobs]
    exact conditionalBits_injective e e.injective
      (recodeContextObservation e) (recodeContextObservation_injective e)
      z (C.observe z N) N
  unfold pastEntropy
  simp only [heq]

/-- Affine orthogonality is likewise invariant under equivalent mask alphabets. -/
theorem affineOrthogonal_recode {A B : Type*} (e : A ≃ B)
    (z : ℕ → A) : AffineOrthogonal (e ∘ z) ↔ AffineOrthogonal z := by
  constructor
  · intro hz b hb x hx r s f g hf u v hmean
    have h := hz b hb x hx r s f g hf u
      (fun y : Fin s → B => v (fun i => e.symm (y i))) hmean
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  · intro hz b hb x hx r s f g hf u v hmean
    have h := hz b hb x hx r s f g hf u
      (fun y : Fin s → A => v (fun i => e (y i))) hmean
    simpa only [Function.comp_apply] using h

/-- Boolean past entropy is exactly the entropy of its binary Fin recoding. -/
theorem boolPastEntropy_finTwo (z : ℕ → Bool) :
    pastEntropy (finTwoEquiv.symm ∘ z) = pastEntropy z :=
  pastEntropy_recode finTwoEquiv.symm z

/-- Boolean affine orthogonality is equivalent to its binary Fin version. -/
theorem boolAffineOrthogonal_finTwo (z : ℕ → Bool) :
    AffineOrthogonal (finTwoEquiv.symm ∘ z) ↔ AffineOrthogonal z :=
  affineOrthogonal_recode finTwoEquiv.symm z

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.centeredSourceWord_sum
#print axioms Agafonov.Algthermo.offsetAffineForm_cell
#print axioms Agafonov.Algthermo.offsetWordOrthogonality
#print axioms Agafonov.Algthermo.selectedOffsets_zero
#print axioms Agafonov.Algthermo.selectedOffsets_strictMono
#print axioms Agafonov.Algthermo.selectedOffsets_last
#print axioms Agafonov.Algthermo.selectedOffsets_mask
#print axioms Agafonov.Algthermo.selectedRange_filter
#print axioms Agafonov.Algthermo.selectedLetter_weighted_sum
#print axioms Agafonov.Algthermo.selectedLetter_centered_tendsto
#print axioms Agafonov.Algthermo.selectedLetter_frequency
#print axioms Agafonov.Algthermo.conditionalBits_nonnegative
#print axioms Agafonov.Algthermo.boolPastEntropy_nonnegative

#print axioms Agafonov.Algthermo.pastObservation_recode
#print axioms Agafonov.Algthermo.conditionalBits_injective
#print axioms Agafonov.Algthermo.pastEntropy_recode
#print axioms Agafonov.Algthermo.affineOrthogonal_recode
#print axioms Agafonov.Algthermo.boolPastEntropy_finTwo
#print axioms Agafonov.Algthermo.boolAffineOrthogonal_finTwo
