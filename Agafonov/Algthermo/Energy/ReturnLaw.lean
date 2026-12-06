module
public import Agafonov.Algthermo.Energy.ReturnCode
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Mass and tails of the first-return law

The finite-cylinder argument of the return-code lemma in §4 of
*Partition functions of finite-state energies and loss of normality*.
Each aligned marker trial bounds the number of words that can still avoid
a marker. Disjoint extensions of the first return words give the exact
complementary probability at every finite depth.
-/

namespace Agafonov.Algthermo.Energy

open Agafonov.Algthermo
open Filter Topology
open scoped BigOperators

noncomputable section

/-- All length-`n` words on the alphabet of size `b`. -/
def returnLengthLayer (b n : ℕ) : Finset (List (Fin b)) :=
  (Finset.univ : Finset (Fin n → Fin b)).image List.ofFn

private theorem mem_returnLengthLayer {b n : ℕ} {w : List (Fin b)} :
    w ∈ returnLengthLayer b n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

private theorem returnLengthLayer_card (b n : ℕ) : (returnLengthLayer b n).card = b ^ n := by
  rw [returnLengthLayer, Finset.card_image_of_injective _ List.ofFn_injective,
    Finset.card_univ, Fintype.card_fun]
  simp only [Fintype.card_fin]

/-- The return words whose completed marker lies within the first `N` letters. -/
def firstReturnsUpTo {b : ℕ} (v : List (Fin b)) (N : ℕ) :
    Finset {y : List (Fin b) // FirstReturnWord v y} := by
  classical
  exact ((Finset.range (N + 1)).biUnion (returnLengthLayer b)).subtype (FirstReturnWord v)

/-- Length characterizes membership in the finite return cutoff. -/
theorem mem_firstReturnsUpTo {b N : ℕ} {v : List (Fin b)}
    {y : {y : List (Fin b) // FirstReturnWord v y}} :
    y ∈ firstReturnsUpTo v N ↔ y.val.length ≤ N := by
  classical
  rw [firstReturnsUpTo, Finset.mem_subtype]
  constructor
  · intro h
    obtain ⟨i, hi, hy⟩ := Finset.mem_biUnion.mp h
    have hlen := mem_returnLengthLayer.mp hy
    rw [Finset.mem_range] at hi
    omega
  · intro hy
    exact Finset.mem_biUnion.mpr
      ⟨y.val.length, Finset.mem_range.mpr (by omega), mem_returnLengthLayer.mpr rfl⟩

/-- The probability of a specified first return word. -/
def firstReturnWeight {b : ℕ} {v : List (Fin b)} (y : {y // FirstReturnWord v y}) : ℝ :=
  ((b : ℝ) ^ y.val.length)⁻¹

/-- Every first-return word has nonnegative uniform cylinder weight. -/
theorem firstReturnWeight_nonneg {b : ℕ} {v : List (Fin b)}
    (y : {y // FirstReturnWord v y}) : 0 ≤ firstReturnWeight y := by
  unfold firstReturnWeight
  positivity

/-- The length-`N` words with no occurrence of the marker. -/
def markerAvoidingWords {b : ℕ} (v : List (Fin b)) (N : ℕ) : Finset (List (Fin b)) := by
  classical
  exact (returnLengthLayer b N).filter fun w => ¬ ∃ u t, w = u ++ v ++ t

/-- The avoiding layer consists of the words of the given length with
no occurrence of the marker. -/
theorem mem_markerAvoidingWords {b N : ℕ} {v w : List (Fin b)} :
    w ∈ markerAvoidingWords v N ↔ w.length = N ∧ ¬ ∃ u t, w = u ++ v ++ t := by
  classical
  rw [markerAvoidingWords, Finset.mem_filter, mem_returnLengthLayer]

private def returnPrefixExtensions {b : ℕ} (N : ℕ) (y : List (Fin b)) :
    Finset (List (Fin b)) :=
  (returnLengthLayer b (N - y.length)).image (fun t => y ++ t)

private theorem mem_returnPrefixExtensions {b N : ℕ} {y w : List (Fin b)} :
    w ∈ returnPrefixExtensions N y ↔ ∃ t, t.length = N - y.length ∧ w = y ++ t := by
  rw [returnPrefixExtensions, Finset.mem_image]
  exact exists_congr fun t => and_congr mem_returnLengthLayer eq_comm

private theorem returnPrefixExtensions_card {b : ℕ} (N : ℕ) (y : List (Fin b)) :
    (returnPrefixExtensions N y).card = b ^ (N - y.length) := by
  rw [returnPrefixExtensions, Finset.card_image_of_injective, returnLengthLayer_card]
  intro a c h
  exact List.append_cancel_left h

private theorem returnPrefixExtensions_disjoint {b N : ℕ} {v : List (Fin b)}
    {y z : {y // FirstReturnWord v y}} (hne : y ≠ z) :
    Disjoint (returnPrefixExtensions N y.val) (returnPrefixExtensions N z.val) := by
  refine Finset.disjoint_left.mpr ?_
  intro w hy hz
  obtain ⟨t, _, ht⟩ := mem_returnPrefixExtensions.mp hy
  obtain ⟨u, _, hu⟩ := mem_returnPrefixExtensions.mp hz
  exact hne (Subtype.ext (firstReturnPrefix_unique y.property z.property ⟨t, ht.symm⟩ ⟨u, hu.symm⟩))

/-- The first-return cylinders and the marker-avoiding words partition
every finite depth. Each cylinder has one freely assignable suffix. -/
theorem firstReturn_cutoff_card {b : ℕ} (v : List (Fin b)) (N : ℕ) :
    (∑ y ∈ firstReturnsUpTo v N, b ^ (N - y.val.length)) +
      (markerAvoidingWords v N).card = b ^ N := by
  classical
  let f := fun y : {y // FirstReturnWord v y} => returnPrefixExtensions N y.val
  have hsplit : (firstReturnsUpTo v N).biUnion f =
      returnLengthLayer b N \ markerAvoidingWords v N := by
    ext w
    constructor
    · intro hw
      obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨t, ht, hwt⟩ := mem_returnPrefixExtensions.mp hwy
      have hyN := mem_firstReturnsUpTo.mp hy
      have hlen : w.length = N := by rw [hwt, List.length_append, ht]; omega
      refine Finset.mem_sdiff.mpr ⟨mem_returnLengthLayer.mpr hlen, ?_⟩
      intro havoid
      exact (mem_markerAvoidingWords.mp havoid).2
        ((marker_factor_iff_firstReturnPrefix v w).mpr ⟨y.val, y.property, t, hwt.symm⟩)
    · intro hw
      obtain ⟨hwN, hwavoid⟩ := Finset.mem_sdiff.mp hw
      have hlen := mem_returnLengthLayer.mp hwN
      have hfactor : ∃ u t, w = u ++ v ++ t := by
        by_contra hnf
        exact hwavoid (mem_markerAvoidingWords.mpr ⟨hlen, hnf⟩)
      obtain ⟨y, hy, t, ht⟩ := (marker_factor_iff_firstReturnPrefix v w).mp hfactor
      have hwt : w.length = y.length + t.length := by rw [← ht, List.length_append]
      exact Finset.mem_biUnion.mpr
        ⟨⟨y, hy⟩, mem_firstReturnsUpTo.mpr (by change y.length ≤ N; omega),
          mem_returnPrefixExtensions.mpr ⟨t, by change t.length = N - y.length; omega, ht.symm⟩⟩
  have hdisj : ((firstReturnsUpTo v N : Finset {y // FirstReturnWord v y}) :
      Set {y // FirstReturnWord v y}).PairwiseDisjoint f := by
    intro y _ z _ hyz
    exact returnPrefixExtensions_disjoint hyz
  have hsum : ((firstReturnsUpTo v N).biUnion f).card =
      ∑ y ∈ firstReturnsUpTo v N, b ^ (N - y.val.length) := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun y _ => returnPrefixExtensions_card N y.val
  have hsub : markerAvoidingWords v N ⊆ returnLengthLayer b N := by
    intro w hw
    exact mem_returnLengthLayer.mpr (mem_markerAvoidingWords.mp hw).1
  rw [← hsum, hsplit, Finset.card_sdiff_add_card_eq_card hsub, returnLengthLayer_card]

/-- An extra full marker trial leaves at most `b^|v|-1` possible extensions
per previously avoiding word. -/
theorem markerAvoidingWords_card_step {b : ℕ} (v : List (Fin b)) (N : ℕ) :
    (markerAvoidingWords v (N + v.length)).card ≤
      (markerAvoidingWords v N).card * (b ^ v.length - 1) := by
  classical
  let s := markerAvoidingWords v N
  let t := (returnLengthLayer b v.length).erase v
  have hsub : markerAvoidingWords v (N + v.length) ⊆
      (s.product t).image (fun p => p.1 ++ p.2) := by
    intro w hw
    obtain ⟨hlen, havoid⟩ := mem_markerAvoidingWords.mp hw
    have hsplit : w.take N ++ w.drop N = w := List.take_append_drop N w
    apply Finset.mem_image.mpr
    refine ⟨(w.take N, w.drop N), Finset.mem_product.mpr ⟨?_, ?_⟩, hsplit⟩
    · apply mem_markerAvoidingWords.mpr
      refine ⟨by simp only [List.length_take, hlen, min_eq_left (Nat.le_add_right _ _)], ?_⟩
      rintro ⟨u, z, hz⟩
      apply havoid
      refine ⟨u, z ++ w.drop N, hsplit.symm.trans ?_⟩
      change w.take N = u ++ v ++ z at hz
      rw [hz, List.append_assoc]
    · apply Finset.mem_erase.mpr
      refine ⟨?_, mem_returnLengthLayer.mpr ?_⟩
      · intro he
        exact havoid ⟨w.take N, [], by rw [List.append_nil, ← he, hsplit]⟩
      · rw [List.length_drop, hlen, Nat.add_sub_cancel_left]
  calc
    _ ≤ ((s.product t).image (fun p => p.1 ++ p.2)).card := Finset.card_le_card hsub
    _ ≤ (s.product t).card := Finset.card_image_le
    _ = s.card * t.card := Finset.card_product _ _
    _ = _ := by
      have hv : v ∈ returnLengthLayer b v.length := mem_returnLengthLayer.mpr rfl
      simp only [s, t, Finset.card_erase_of_mem hv, returnLengthLayer_card]

/-- A word that avoids the marker over `k` consecutive trials must choose
one of the `b^|v|-1` nonmarker blocks at each trial. -/
theorem markerAvoidingWords_card_le {b : ℕ} (v : List (Fin b)) (k : ℕ) :
    (markerAvoidingWords v (k * v.length)).card ≤ (b ^ v.length - 1) ^ k := by
  induction k with
  | zero =>
      have hsub : markerAvoidingWords v 0 ⊆ returnLengthLayer b 0 := by
        intro w hw
        exact mem_returnLengthLayer.mpr (mem_markerAvoidingWords.mp hw).1
      simpa only [Nat.zero_mul, pow_zero, returnLengthLayer_card] using Finset.card_le_card hsub
  | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (markerAvoidingWords_card_step v (k * v.length)).trans (Nat.mul_le_mul_right _ ih)

/-- At a finite depth the covered and avoiding masses sum to one. -/
theorem firstReturn_cutoff_mass {b : ℕ} (hb : 0 < b) (v : List (Fin b)) (N : ℕ) :
    (∑ y ∈ firstReturnsUpTo v N, firstReturnWeight y) +
      ((markerAvoidingWords v N).card : ℝ) / (b : ℝ) ^ N = 1 := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have count := congrArg (fun k : ℕ => (k : ℝ)) (firstReturn_cutoff_card v N)
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow] at count
  have hscale : ∀ y ∈ firstReturnsUpTo v N,
      firstReturnWeight y = (b : ℝ) ^ (N - y.val.length) * ((b : ℝ) ^ N)⁻¹ := by
    intro y hy
    have hn := mem_firstReturnsUpTo.mp hy
    have hp : (b : ℝ) ^ N = (b : ℝ) ^ (N - y.val.length) * (b : ℝ) ^ y.val.length := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [firstReturnWeight, hp, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero (N - y.val.length) hbR.ne'), mul_one]
  calc
    _ = ((∑ y ∈ firstReturnsUpTo v N, (b : ℝ) ^ (N - y.val.length)) +
        ((markerAvoidingWords v N).card : ℝ)) * ((b : ℝ) ^ N)⁻¹ := by
      rw [add_mul, Finset.sum_mul, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl hscale
    _ = 1 := by rw [count, mul_inv_cancel₀ (pow_ne_zero N hbR.ne')]

private theorem firstReturn_trial_mass_le {b : ℕ} (hb : 0 < b) (v : List (Fin b)) (k : ℕ) :
    ((markerAvoidingWords v (k * v.length)).card : ℝ) / (b : ℝ) ^ (k * v.length) ≤
      (1 - ((b : ℝ) ^ v.length)⁻¹) ^ k := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbpow : (b : ℝ) ^ v.length ≠ 0 := pow_ne_zero _ hbR.ne'
  have hone : 1 ≤ b ^ v.length := Nat.succ_le_of_lt (pow_pos hb _)
  have hc : ((markerAvoidingWords v (k * v.length)).card : ℝ) ≤
      ((b : ℝ) ^ v.length - 1) ^ k := by
    have h := (Nat.cast_le (α := ℝ)).mpr (markerAvoidingWords_card_le v k)
    simpa only [Nat.cast_pow, Nat.cast_sub hone, Nat.cast_one] using h
  calc
    _ ≤ ((b : ℝ) ^ v.length - 1) ^ k / (b : ℝ) ^ (k * v.length) :=
      div_le_div_of_nonneg_right hc (pow_nonneg hbR.le _)
    _ = _ := by
      rw [Nat.mul_comm k v.length, pow_mul, ← div_pow, sub_div, div_self hbpow, one_div]

/-- The first-return mass outside a finite trial depth has a geometric bound. -/
theorem firstReturn_cutoff_tail_le {b : ℕ} (hb : 0 < b) (v : List (Fin b)) (k : ℕ) :
    1 - ∑ y ∈ firstReturnsUpTo v (k * v.length), firstReturnWeight y ≤
      (1 - ((b : ℝ) ^ v.length)⁻¹) ^ k := by
  have he := firstReturn_cutoff_mass hb v (k * v.length)
  have htail := firstReturn_trial_mass_le hb v k
  linarith

/-- The first-return probabilities sum to one. -/
theorem firstReturnWeight_hasSum {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ []) :
    HasSum (firstReturnWeight (v := v)) 1 := by
  classical
  let q := firstReturnWeight (v := v)
  have hbpos : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hbpos
  have hbound (s : Finset {y // FirstReturnWord v y}) : ∑ y ∈ s, q y ≤ 1 := by
    let N := s.sup (fun y => y.val.length)
    have hs : s ⊆ firstReturnsUpTo v N := by
      intro y hy
      exact mem_firstReturnsUpTo.mpr (Finset.le_sup (f := fun y => y.val.length) hy)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => firstReturnWeight_nonneg y)).trans
      (by
        have he := firstReturn_cutoff_mass hbpos v N
        have hn := div_nonneg (Nat.cast_nonneg (α := ℝ) (markerAvoidingWords v N).card)
          (pow_nonneg hbR.le N)
        linarith)
  have hsum : Summable q := summable_of_sum_le (fun y => firstReturnWeight_nonneg y) hbound
  have hle : ∑' y, q y ≤ 1 := hsum.tsum_le_of_sum_le hbound
  let a : ℝ := 1 - ((b : ℝ) ^ v.length)⁻¹
  have habase : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hapow : (1 : ℝ) < (b : ℝ) ^ v.length :=
    one_lt_pow₀ habase (List.length_pos_iff.mpr hv).ne'
  have ha0 : 0 ≤ a := sub_nonneg.mpr ((inv_le_one₀ (pow_pos hbR _)).2 hapow.le)
  have ha1 : a < 1 := sub_lt_self _ (inv_pos.mpr (pow_pos hbR _))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have hge : (1 : ℝ) - ∑' y, q y ≤ 0 := by
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro k
    have hs := hsum.sum_le_tsum (firstReturnsUpTo v (k * v.length))
      (fun y _ => firstReturnWeight_nonneg y)
    exact (sub_le_sub_left hs 1).trans (firstReturn_cutoff_tail_le hbpos v k)
  have heq : ∑' y, q y = 1 := le_antisymm hle (by linarith)
  simpa only [heq] using hsum.hasSum

/-- The first-return law has geometric tail in units of the marker length. -/
theorem firstReturnWeight_tsum_tail_le {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) (k : ℕ) :
    (∑' y : {y : List (Fin b) // FirstReturnWord v y},
      if k * v.length < y.val.length then firstReturnWeight y else 0) ≤
      (1 - ((b : ℝ) ^ v.length)⁻¹) ^ k := by
  classical
  let q := firstReturnWeight (v := v)
  let S := firstReturnsUpTo v (k * v.length)
  let inside := fun y => if y ∈ S then q y else 0
  let outside := fun y => if y ∈ S then 0 else q y
  have hq := firstReturnWeight_hasSum hb hv
  have hin : Summable inside := hq.summable.of_nonneg_of_le
    (fun y => by
      unfold inside
      split_ifs
      · exact firstReturnWeight_nonneg y
      · exact le_rfl)
    (fun y => by
      unfold inside
      split_ifs
      · exact le_rfl
      · exact firstReturnWeight_nonneg y)
  have hout : Summable outside := hq.summable.of_nonneg_of_le
    (fun y => by
      unfold outside
      split_ifs
      · exact le_rfl
      · exact firstReturnWeight_nonneg y)
    (fun y => by
      unfold outside
      split_ifs
      · exact firstReturnWeight_nonneg y
      · exact le_rfl)
  have hcut : (∑' y, inside y) = ∑ y ∈ S, q y := by
    rw [tsum_eq_sum (s := S) (fun y hy => by simp only [inside, ite_eq_right hy])]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
  have htotal : (∑ y ∈ S, q y) + (∑' y, outside y) = 1 := by
    rw [← hcut, ← hin.tsum_add hout, ← hq.tsum_eq]
    exact tsum_congr fun y => by by_cases hy : y ∈ S <;> simp [inside, outside, hy, q]
  have heq : (fun y : {y // FirstReturnWord v y} =>
      if k * v.length < y.val.length then q y else 0) = outside := by
    funext y
    by_cases hy : k * v.length < y.val.length
    · have hn : y ∉ S := fun h => (not_le_of_gt hy) (mem_firstReturnsUpTo.mp h)
      simp only [hy, outside, hn, ite_true, ite_false]
    · have hm : y ∈ S := mem_firstReturnsUpTo.mpr (Nat.le_of_not_gt hy)
      simp only [hy, outside, hm, ite_false, ite_true]
  change (∑' y, if k * v.length < y.val.length then q y else 0) ≤ _
  rw [heq]
  have htail := firstReturn_cutoff_tail_le (show 0 < b by omega) v k
  change 1 - (∑ y ∈ S, q y) ≤ _ at htail
  linarith


end

end Agafonov.Algthermo.Energy
