module
public import Agafonov.Algthermo.ParityLikelihoodGeneric
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Genericity of concatenated template segments

At most one extra bit is inserted at each join. The number of joins
is sublinear in the total length; incomplete stages and crossing
windows are included in the discrepancy estimates.
-/

namespace Agafonov.Algthermo

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Each stage adds at most one joining bit and a template segment
whose length is at least the positive stage number. -/
def ParityLikelihoodSplice
    (y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ) : Prop :=
  U 0 = [] ∧ ∀ j,
    (d j).length ≤ 1 ∧ j+1 ≤ L j ∧
    U (j+1) = U j ++ d j ++ prefixList y (L j)

private theorem splice_length_eq
    (y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L) (j : ℕ) :
    (U (j+1)).length = (U j).length + ((d j).length + L j) := by
  rw [(h.2 j).2.2]
  simp only [List.length_append, prefix_length, Nat.add_assoc]

theorem parityLikelihood_splice_lengths_strict
    (y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L) :
    StrictMono (fun j => (U j).length) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hl := splice_length_eq y U d L h j
  have hj := (h.2 j).2.1
  omega

theorem parityLikelihood_splice_lengths_quadratic
    (y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L) :
    ∀ j, j*(j+1) ≤ 2*(U j).length := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hl := splice_length_eq y U d L h j
    have hj := (h.2 j).2.1
    have he : (j+1)*(j+1+1) = j*(j+1)+2*(j+1) := by ring
    change (j+1)*(j+1+1) ≤ 2*(U (j+1)).length
    rw [he, hl]
    omega

-- Define each tape coordinate using any cumulative word containing it.
theorem parityLikelihood_nested_tape
    (U : ℕ → ParityLikelihoodWord)
    (hmono : StrictMono (fun j => (U j).length))
    (hnest : ∀ j, ∃ v : ParityLikelihoodWord, U (j+1) = U j ++ v) :
    ∃ x : ParityLikelihoodTape,
      ∀ j, prefixList x (U j).length = U j := by
  have hlen : ∀ k, k ≤ (U k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hs : (U k).length < (U (k+1)).length :=
        hmono (Nat.lt_succ_self k)
      omega
  have happ : ∀ a b, a ≤ b → ∃ v : ParityLikelihoodWord, U b = U a ++ v := by
    intro a b
    induction b generalizing a with
    | zero =>
      intro ha
      have he : a = 0 := by omega
      subst a
      exact ⟨[], by simp⟩
    | succ b ih =>
      intro ha
      by_cases he : a = b+1
      · subst a
        exact ⟨[], by simp⟩
      · obtain ⟨v, hv⟩ := ih a (by omega)
        obtain ⟨t, ht⟩ := hnest b
        refine ⟨v ++ t, ?_⟩
        rw [ht, hv, List.append_assoc]
  have hagree (a b i : ℕ) (hab : a ≤ b) (hi : i < (U a).length) :
      (U b)[i]? = (U a)[i]? := by
    obtain ⟨v, hv⟩ := happ a b hab
    rw [hv, List.getElem?_append_left hi]
  let x : ParityLikelihoodTape := fun i => (U (i+1))[i]?.getD 0
  refine ⟨x, fun j => ?_⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (U j).length
  · have hi' : i < (U (i+1)).length := by
      have hs := hlen (i+1)
      omega
    have he : (U (i+1))[i]? = (U j)[i]? := by
      rcases le_total (i+1) j with hj | hj
      · exact (hagree (i+1) j i hj hi').symm
      · exact hagree j (i+1) i hj hi
    rw [prefixList, List.getElem?_ofFn, dite_eq_left hi]
    change some ((U (i+1))[i]?.getD 0) = (U j)[i]?
    rw [he, List.getElem?_eq_getElem hi]
    rfl
  · rw [prefixList, List.getElem?_ofFn, dite_eq_right hi]
    exact (List.getElem?_eq_none (Nat.le_of_not_gt hi)).symm

private theorem splice_prefix_congr
    (x y : ParityLikelihoodTape) (n : ℕ)
    (h : ∀ i < n, x i = y i) :
    prefixList x n = prefixList y n := by
  unfold prefixList
  apply congrArg List.ofFn
  funext i
  exact h i i.isLt

private theorem splice_prefix_coords
    (x y : ParityLikelihoodTape) (n : ℕ)
    (h : prefixList x n = prefixList y n) :
    ∀ i < n, x i = y i := by
  intro i hi
  have he := congrArg (fun v : ParityLikelihoodWord => v[i]?) h
  have hs : some (x i) = some (y i) := by
    simpa only [prefixList, List.getElem?_ofFn, dite_eq_left hi] using he
  exact Option.some.inj hs

private theorem splice_count_eq
    (x y : ParityLikelihoodTape) (w : ParityLikelihoodWord) (k : ℕ)
    (h : ∀ i < k + w.length, x i = y i) :
    blockCount x w k = blockCount y w k := by
  induction k generalizing x y with
  | zero => simp [blockCount]
  | succ k ih =>
    have hp := splice_prefix_congr x y w.length (fun i hi => h i (by omega))
    have ht := ih (fun i => x (i+1)) (fun i => y (i+1))
      (fun i hi => h (i+1) (by omega))
    rw [blockCount_succ_head, blockCount_succ_head, hp, ht]

private theorem splice_count_add_real
    (x : ParityLikelihoodTape) (w : ParityLikelihoodWord) (a b : ℕ) :
    (blockCount x w (a+b) : ℝ) =
      (blockCount x w a : ℝ) + (blockCount (tapeShift a x) w b : ℝ) := by
  unfold tapeShift
  simpa only [Nat.cast_add] using
    congrArg (fun k : ℕ => (k : ℝ)) (blockCount_add x w a b)

private theorem splice_count_error_bound
    (x : ParityLikelihoodTape) (w : ParityLikelihoodWord) (m : ℕ)
    (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    |(blockCount x w m : ℝ) - (m : ℝ)*c| ≤ (m : ℝ) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hb : (blockCount x w m : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast blockCount_le x w m
  have hb0 : 0 ≤ (blockCount x w m : ℝ) := Nat.cast_nonneg _
  have hp0 : 0 ≤ (m : ℝ)*c := mul_nonneg hm hc.1
  have hp : (m : ℝ)*c ≤ (m : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc.2 hm
  rw [abs_le]
  constructor <;> linarith only [hb, hb0, hp0, hp]

-- Only windows crossing the common cutoff can disagree.
theorem parityLikelihood_count_agreement
    (x y : ParityLikelihoodTape) (w : ParityLikelihoodWord) (m : ℕ)
    (h : ∀ i < m, x i = y i) :
    |(blockCount x w m : ℝ) - (blockCount y w m : ℝ)| ≤
      (w.length : ℝ) := by
  let k := m - w.length
  have hk : k ≤ m := Nat.sub_le _ _
  have he : blockCount x w k = blockCount y w k := by
    by_cases hwm : w.length ≤ m
    · apply splice_count_eq
      intro i hi
      exact h i (by dsimp [k] at hi; omega)
    · have hk0 : k = 0 := by dsimp [k]; omega
      simp [hk0, blockCount]
  let t := m - k
  have hsum : k+t = m := by dsimp [t]; omega
  have ht : t ≤ w.length := by dsimp [t, k]; omega
  have hxb : (blockCount (tapeShift k x) w t : ℝ) ≤ (w.length : ℝ) := by
    exact_mod_cast (blockCount_le (tapeShift k x) w t).trans ht
  have hyb : (blockCount (tapeShift k y) w t : ℝ) ≤ (w.length : ℝ) := by
    exact_mod_cast (blockCount_le (tapeShift k y) w t).trans ht
  have hx0 : 0 ≤ (blockCount (tapeShift k x) w t : ℝ) := Nat.cast_nonneg _
  have hy0 : 0 ≤ (blockCount (tapeShift k y) w t : ℝ) := Nat.cast_nonneg _
  have hxc := splice_count_add_real x w k t
  have hyc := splice_count_add_real y w k t
  rw [← hsum, hxc, hyc, he, abs_le]
  constructor <;> linarith only [hxb, hyb, hx0, hy0]

-- Absorb the finitely many short template cuts into one constant.
theorem parityLikelihood_generic_error
    (μ : Measure ParityLikelihoodTape)
    (y : ParityLikelihoodTape) (hy : CylinderGeneric μ y)
    (w : ParityLikelihoodWord) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      |(blockCount y w n : ℝ) - (n : ℝ)*cylinderProbability μ w| ≤
        ε*(n : ℝ) + C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hy w) ε hε
  have hc : 0 ≤ cylinderProbability μ w := ENNReal.toReal_nonneg
  let C : ℝ := (N : ℝ) + (N : ℝ)*cylinderProbability μ w
  have hC : 0 ≤ C :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc)
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : N ≤ n ∧ 0 < n
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn.2
    have he := hN n hn.1
    rw [Real.dist_eq] at he
    have heq : (blockCount y w n : ℝ) - (n : ℝ)*cylinderProbability μ w =
        ((blockCount y w n : ℝ)/(n : ℝ) - cylinderProbability μ w)*(n : ℝ) := by
      field_simp [hnpos.ne']
    rw [heq, abs_mul, abs_of_pos hnpos]
    exact (mul_le_mul_of_nonneg_right he.le hnpos.le).trans
      (le_add_of_nonneg_right hC)
  · have hnN : n ≤ N := by omega
    have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hb : (blockCount y w n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast blockCount_le y w n
    have hb0 : 0 ≤ (blockCount y w n : ℝ) := Nat.cast_nonneg _
    have hp0 : 0 ≤ (n : ℝ)*cylinderProbability μ w := mul_nonneg hn0 hc
    have hpN : (n : ℝ)*cylinderProbability μ w ≤
        (N : ℝ)*cylinderProbability μ w := mul_le_mul_of_nonneg_right hnR hc
    have hpN0 : 0 ≤ (N : ℝ)*cylinderProbability μ w :=
      mul_nonneg (Nat.cast_nonneg _) hc
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    have hεn : 0 ≤ ε*(n : ℝ) := mul_nonneg hε.le hn0
    rw [abs_le]
    dsimp [C]
    constructor <;> linarith only [hnR, hb, hb0, hp0, hpN, hpN0, hN0, hεn]

-- For m≤|d| the error is at most one. Otherwise use blockCount_add
-- and compare the following m-|d| starts with the template.
theorem parityLikelihood_partial_stage_error
    (y z : ParityLikelihoodTape) (w d : ParityLikelihoodWord)
    (L m : ℕ) (hd : d.length ≤ 1) (hm : m ≤ d.length+L)
    (hz : prefixList z (d.length+L) = d ++ prefixList y L)
    (c ε C : ℝ) (hc : c ∈ Set.Icc 0 1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hy : ∀ n, |(blockCount y w n : ℝ) - (n : ℝ)*c| ≤ ε*(n : ℝ)+C) :
    |(blockCount z w m : ℝ) - (m : ℝ)*c| ≤
      ε*(m : ℝ) + C + (w.length : ℝ) + 1 := by
  by_cases hmd : m ≤ d.length
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hmd.trans hd
    have he := splice_count_error_bound z w m c hc
    have hw0 : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
    have hεm : 0 ≤ ε*(m : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    linarith only [hm1, he, hw0, hεm, hC]
  · let k := m - d.length
    have hmk : d.length+k = m := by dsimp [k]; omega
    have hkL : k ≤ L := by dsimp [k]; omega
    have hzk : prefixList (tapeShift d.length z) L = prefixList y L := by
      rw [prefix_add] at hz
      have ht := congrArg (List.take d.length) hz
      have hl : (prefixList z d.length).length = d.length := prefix_length _ _
      have hp : (prefixList z d.length).take d.length = prefixList z d.length :=
        List.take_of_length_le hl.le
      rw [List.take_append_of_le_length hl.ge, hp,
        List.take_append_of_le_length le_rfl, List.take_length] at ht
      rw [ht] at hz
      exact List.append_cancel_left hz
    have ha := parityLikelihood_count_agreement (tapeShift d.length z) y w k
      (fun i hi => splice_prefix_coords (tapeShift d.length z) y L hzk i (hi.trans_le hkL))
    have hb := splice_count_error_bound z w d.length c hc
    have hdy := hy k
    have hD : (d.length : ℝ) ≤ 1 := by exact_mod_cast hd
    have hk_le : k ≤ m := Nat.sub_le _ _
    have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
    have hεk := mul_le_mul_of_nonneg_left hkR hε
    have hmr : (m : ℝ) = (d.length : ℝ)+(k : ℝ) := by exact_mod_cast hmk.symm
    have hcount := splice_count_add_real z w d.length k
    rw [hmk] at hcount
    have heq : (blockCount z w m : ℝ) - (m : ℝ)*c =
        ((blockCount z w d.length : ℝ) - (d.length : ℝ)*c) +
          ((blockCount (tapeShift d.length z) w k : ℝ) - (blockCount y w k : ℝ)) +
          ((blockCount y w k : ℝ) - (k : ℝ)*c) := by
      rw [hcount, hmr]
      ring
    rw [heq, abs_le]
    rw [abs_le] at hb ha hdy
    constructor <;> linarith only [hb.1, hb.2, ha.1, ha.2, hdy.1, hdy.2, hD, hεk]

theorem parityLikelihood_splice_stage_word
    (x y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L)
    (hx : ∀ j, prefixList x (U j).length = U j) (j : ℕ) :
    prefixList (tapeShift (U j).length x) ((d j).length+L j) =
      d j ++ prefixList y (L j) := by
  have hl := splice_length_eq y U d L h j
  have he := hx (j+1)
  rw [hl, prefix_add, hx j, (h.2 j).2.2] at he
  have hs : U j ++ prefixList (tapeShift (U j).length x) ((d j).length+L j) =
      U j ++ (d j ++ prefixList y (L j)) := by
    unfold tapeShift
    simpa only [List.append_assoc] using he
  exact List.append_cancel_left hs

private theorem splice_error_extend
    (x : ParityLikelihoodTape) (w : ParityLikelihoodWord)
    (a b : ℕ) (c A B : ℝ)
    (ha : |(blockCount x w a : ℝ) - (a : ℝ)*c| ≤ A)
    (hb : |(blockCount (tapeShift a x) w b : ℝ) - (b : ℝ)*c| ≤ B) :
    |(blockCount x w (a+b) : ℝ) - ((a+b : ℕ) : ℝ)*c| ≤ A+B := by
  rw [splice_count_add_real, Nat.cast_add]
  have he :
      (blockCount x w a : ℝ) + (blockCount (tapeShift a x) w b : ℝ) -
        ((a : ℝ)+(b : ℝ))*c =
      ((blockCount x w a : ℝ) - (a : ℝ)*c) +
        ((blockCount (tapeShift a x) w b : ℝ) - (b : ℝ)*c) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

-- Sum complete-stage errors by induction and add the partial stage
-- using blockCount_add. No hypothesis about the unread suffix.
theorem parityLikelihood_splice_error
    (x y : ParityLikelihoodTape)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L)
    (hx : ∀ j, prefixList x (U j).length = U j)
    (w : ParityLikelihoodWord) (c ε C : ℝ)
    (hc : c ∈ Set.Icc 0 1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hy : ∀ n, |(blockCount y w n : ℝ) - (n : ℝ)*c| ≤ ε*(n : ℝ)+C)
    (j n : ℕ) (hlo : (U j).length ≤ n) (hhi : n ≤ (U (j+1)).length) :
    |(blockCount x w n : ℝ) - (n : ℝ)*c| ≤
      ε*(n : ℝ) + ((j : ℝ)+1)*(C+(w.length : ℝ)+1) := by
  have hcomplete : ∀ k : ℕ,
      |(blockCount x w (U k).length : ℝ) - ((U k).length : ℝ)*c| ≤
        ε*((U k).length : ℝ) + (k : ℝ)*(C+(w.length : ℝ)+1) := by
    intro k
    induction k with
    | zero =>
      rw [h.1]
      simp [blockCount]
    | succ k ih =>
      have hl := splice_length_eq y U d L h k
      have hs := parityLikelihood_partial_stage_error y
        (tapeShift (U k).length x) w (d k) (L k) ((d k).length+L k)
        (h.2 k).1 le_rfl (parityLikelihood_splice_stage_word x y U d L h hx k)
        c ε C hc hε hC hy
      have he := splice_error_extend x w (U k).length ((d k).length+L k)
        c _ _ ih hs
      rw [hl]
      refine he.trans (le_of_eq ?_)
      push_cast
      ring
  let m := n - (U j).length
  have hn : (U j).length+m = n := by dsimp [m]; omega
  have hm : m ≤ (d j).length+L j := by
    have hl := splice_length_eq y U d L h j
    dsimp [m]
    omega
  have hs := parityLikelihood_partial_stage_error y
    (tapeShift (U j).length x) w (d j) (L j) m
    (h.2 j).1 hm (parityLikelihood_splice_stage_word x y U d L h hx j)
    c ε C hc hε hC hy
  have he := splice_error_extend x w (U j).length m c _ _ (hcomplete j) hs
  rw [hn] at he
  refine he.trans (le_of_eq ?_)
  have hnR : ((U j).length : ℝ)+(m : ℝ) = (n : ℝ) := by exact_mod_cast hn
  rw [← hnR]
  ring

-- The stage index J(n) tends to infinity and satisfies
-- J(n)*(J(n)+1)≤2*n, giving the stated vanishing overhead.
theorem parityLikelihood_sparse_stage_index
    (s : ℕ → ℕ) (hzero : s 0 = 0) (hmono : StrictMono s)
    (hquad : ∀ j, j*(j+1) ≤ 2*s j) :
    ∃ J : ℕ → ℕ,
      (∀ n, s (J n) ≤ n ∧ n < s (J n+1)) ∧
      Tendsto (fun n => ((J n : ℝ)+1)/(n : ℝ)) atTop (𝓝 0) := by
  have hcover : ∀ n : ℕ, ∃ j : ℕ, s j ≤ n ∧ n < s (j+1) := by
    intro n
    induction n with
    | zero =>
      have hs : s 0 < s 1 := hmono (by decide : (0 : ℕ) < 1)
      refine ⟨0, hzero.le, ?_⟩
      change 0 < s 1
      exact hzero ▸ hs
    | succ n ih =>
      obtain ⟨j, hj, hj'⟩ := ih
      by_cases hnext : n+1 < s (j+1)
      · exact ⟨j, by omega, hnext⟩
      · have hs : s (j+1) < s (j+1+1) := hmono (Nat.lt_succ_self (j+1))
        exact ⟨j+1, by omega, by omega⟩
  let J : ℕ → ℕ := fun n => Classical.choose (hcover n)
  have hJ (n : ℕ) : s (J n) ≤ n ∧ n < s (J n+1) :=
    Classical.choose_spec (hcover n)
  refine ⟨J, hJ, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  have hKpos : 0 < (K : ℝ) := (div_pos (by norm_num) hδ).trans hK
  refine ⟨max 1 (s K), fun n hn => ?_⟩
  have hnpos : 0 < n := (by decide : (0 : ℕ) < 1).trans_le
    ((le_max_left 1 (s K)).trans hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hKn : s K ≤ n := (le_max_right 1 (s K)).trans hn
  have hKJ : K ≤ J n := by
    by_contra! hh
    have hstep : J n+1 ≤ K := by omega
    exact (not_le_of_gt (hJ n).2) ((hmono.monotone hstep).trans hKn)
  have hKJR : (K : ℝ) ≤ (J n : ℝ) := by exact_mod_cast hKJ
  have hJpos : 0 < (J n : ℝ) := hKpos.trans_le hKJR
  have hq : J n*(J n+1) ≤ 2*n :=
    (hquad (J n)).trans (Nat.mul_le_mul_left 2 (hJ n).1)
  have hqR : (J n : ℝ)*((J n : ℝ)+1) ≤ 2*(n : ℝ) := by exact_mod_cast hq
  have hδK : 2 < δ*(K : ℝ) := by
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp hK
  have hδJ : 2 < δ*(J n : ℝ) :=
    hδK.trans_le (mul_le_mul_of_nonneg_left hKJR hδ.le)
  have hplus : 0 < (J n : ℝ)+1 := add_pos hJpos zero_lt_one
  have hmul1 := mul_lt_mul_of_pos_right hδJ hplus
  have hmul2 := mul_le_mul_of_nonneg_left hqR hδ.le
  have hnum : (J n : ℝ)+1 < δ*(n : ℝ) := by
    nlinarith only [hmul1, hmul2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hplus.le hnR.le)]
  apply (div_lt_iff₀ hnR).mpr
  exact hnum

theorem parityLikelihood_splice_generic
    (μ : Measure ParityLikelihoodTape) [IsProbabilityMeasure μ]
    (x y : ParityLikelihoodTape) (hy : CylinderGeneric μ y)
    (U d : ℕ → ParityLikelihoodWord) (L : ℕ → ℕ)
    (h : ParityLikelihoodSplice y U d L)
    (hx : ∀ j, prefixList x (U j).length = U j) :
    CylinderGeneric μ x := by
  intro w
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  have hε : 0 < δ/2 := half_pos hδ
  obtain ⟨C, hC, hyC⟩ := parityLikelihood_generic_error μ y hy w (δ/2) hε
  have hc : cylinderProbability μ w ∈ Set.Icc 0 1 := by
    constructor
    · exact ENNReal.toReal_nonneg
    · unfold cylinderProbability
      have hm : μ {z | prefixList z w.length = w} ≤ 1 := calc
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm
  have hz : (U 0).length = 0 := by simp [h.1]
  obtain ⟨J, hJ, hlim⟩ := parityLikelihood_sparse_stage_index
    (fun k => (U k).length) hz (parityLikelihood_splice_lengths_strict y U d L h)
    (parityLikelihood_splice_lengths_quadratic y U d L h)
  let D : ℝ := C+(w.length : ℝ)+1
  have hlimD : Tendsto (fun n : ℕ => ((J n : ℝ)+1)/(n : ℝ)*D) atTop (𝓝 0) := by
    simpa only [zero_mul] using hlim.mul_const D
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlimD (δ/2) hε
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : 0 < n := (by decide : (0 : ℕ) < 1).trans_le
    ((le_max_right N 1).trans hn)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have he := parityLikelihood_splice_error x y U d L h hx w
    (cylinderProbability μ w) (δ/2) C hc hε.le hC hyC
    (J n) n (hJ n).1 (hJ n).2.le
  change |(blockCount x w n : ℝ) - (n : ℝ)*cylinderProbability μ w| ≤
    (δ/2)*(n : ℝ)+((J n : ℝ)+1)*D at he
  have ht := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero] at ht
  have ht' : ((J n : ℝ)+1)/(n : ℝ)*D < δ/2 :=
    (le_abs_self _).trans_lt ht
  have hscaled : ((J n : ℝ)+1)*D < (δ/2)*(n : ℝ) := calc
    _ = (((J n : ℝ)+1)/(n : ℝ)*D)*(n : ℝ) := by
      field_simp [hnR.ne']
    _ < _ := mul_lt_mul_of_pos_right ht' hnR
  rw [Real.dist_eq]
  have heq : (blockCount x w n : ℝ)/(n : ℝ) - cylinderProbability μ w =
      ((blockCount x w n : ℝ)-(n : ℝ)*cylinderProbability μ w)/(n : ℝ) := by
    field_simp [hnR.ne']
  rw [heq, abs_div, abs_of_pos hnR]
  apply (div_lt_iff₀ hnR).mpr
  linarith only [he, hscaled]

end

end Agafonov.Algthermo
