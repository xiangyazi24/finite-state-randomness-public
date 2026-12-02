import Agafonov.Wall1949.WallDeBruijnConcat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The second moment of cyclic de Bruijn moving averages

Wall, *Normal numbers* (1949), Section 5, with the corrected
moving-average argument of the concatenation analysis, Section 3.
A de Bruijn cycle samples uniformly all binary words of its order.
Prescribing disjoint coordinate sets permits exact counting, and only
overlapping windows contribute to the second-moment upper bound.
-/

namespace Agafonov.Wall1949

open scoped BigOperators

/-- Uniform averaging of a statistic over cyclic starts equals summation
over every binary word of length n. Wall (1949), Section 5;
corrected moving-average argument, Section 3. -/
theorem wallDeBruijn_uniform_sum
    (n : ℕ) (c : Fin (2 ^ n) → Fin 2)
    (hc : IsCyclicDeBruijn n c)
    (f : (Fin n → Fin 2) → ℝ) :
    (∑ t : Fin (2 ^ n), f (wallCyclicWindow n c t)) =
      ∑ u : Fin n → Fin 2, f u := by
  classical
  have hinj : Function.Injective (wallCyclicWindow n c) := by
    intro t s h
    obtain ⟨a, _ha, hu⟩ := hc (wallCyclicWindow n c t)
    calc
      t = a := hu t rfl
      _ = s := (hu s h.symm).symm
  have hsurj : Function.Surjective (wallCyclicWindow n c) := by
    intro u
    obtain ⟨t, ht, _⟩ := hc u
    exact ⟨t, ht⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
    Equiv.ofBijective (wallCyclicWindow n c) ⟨hinj, hsurj⟩
  exact Fintype.sum_equiv e
    (fun t => f (wallCyclicWindow n c t)) f (fun _ => rfl)

/-- A fixed assignment on a finite subset leaves precisely the
complementary binary coordinates free. Wall (1949), Section 5,
uniform-word counting used in the corrected second-moment argument. -/
private noncomputable def wallFreeCoordinateEquiv
    {ι : Type*} [Fintype ι]
    (S : Finset ι) (v : ι → Fin 2) :
    {u : ι → Fin 2 // ∀ x ∈ S, u x = v x} ≃
      ({x : ι // x ∉ S} → Fin 2) := by
  classical
  refine
    { toFun := fun u x => u.1 x.1
      invFun := fun g =>
        ⟨fun x => if hx : x ∈ S then v x else g ⟨x, hx⟩,
          by
            intro x hx
            simp [hx]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · simp [hx, u.2 x hx]
    · simp [hx]
  · intro g
    funext x
    simp [x.2]

private theorem wallFixedCoordinates_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → Fin 2) :
    (∑ u : ι → Fin 2,
      if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (Fintype.card ι - S.card) := by
  classical
  let T : Finset (ι → Fin 2) :=
    Finset.univ.filter (fun u => ∀ x ∈ S, u x = v x)
  have hc : Fintype.card {x : ι // x ∉ S} =
      Fintype.card ι - S.card := by
    calc
      Fintype.card {x : ι // x ∉ S} = (Sᶜ).card := by
        apply Fintype.card_of_subtype (Sᶜ)
        intro x
        simp
      _ = Fintype.card ι - S.card := Finset.card_compl S
  have hT : T.card = 2 ^ (Fintype.card ι - S.card) := by
    calc
      T.card =
          Fintype.card {u : ι → Fin 2 // ∀ x ∈ S, u x = v x} := by
            symm
            apply Fintype.card_of_subtype T
            intro u
            simp [T]
      _ = Fintype.card ({x : ι // x ∉ S} → Fin 2) :=
        Fintype.card_congr (wallFreeCoordinateEquiv S v)
      _ = 2 ^ (Fintype.card ι - S.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, hc]
  calc
    (∑ u : ι → Fin 2,
      if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0) =
        ∑ u ∈ T, (1 : ℝ) := by
          simp only [T, Finset.sum_filter]
    _ = (T.card : ℝ) := by simp
    _ = (2 : ℝ) ^ (Fintype.card ι - S.card) := by
      exact_mod_cast hT

/-- An injective family of prescribed coordinates can be extended in
exactly 2 to the power of the number of unused positions ways.
Wall (1949), Section 5, finite uniform-word counting. -/
private theorem wallInjectiveCoordinates_sum
    {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (e : β → ι) (he : Function.Injective e)
    (w : β → Fin 2) :
    (∑ u : ι → Fin 2,
      if ∀ i : β, u (e i) = w i then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) := by
  classical
  let S : Finset ι := Finset.univ.image e
  let v : ι → Fin 2 := fun x =>
    if hx : ∃ i : β, e i = x then w (Classical.choose hx) else 0
  have hv (i : β) : v (e i) = w i := by
    dsimp [v]
    have hx : ∃ t : β, e t = e i := ⟨i, rfl⟩
    rw [dif_pos hx]
    have hh : Classical.choose hx = i :=
      he (Classical.choose_spec hx)
    rw [hh]
  have hiff (u : ι → Fin 2) :
      (∀ i : β, u (e i) = w i) ↔
        (∀ x ∈ S, u x = v x) := by
    constructor
    · intro hu x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hu i).trans (hv i).symm
    · intro hu i
      have hi : e i ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact (hu (e i) hi).trans (hv i)
  have hcard : S.card = Fintype.card β := by
    calc
      S.card = (Finset.univ : Finset β).card :=
        Finset.card_image_of_injective _ he
      _ = Fintype.card β := Finset.card_univ
  calc
    (∑ u : ι → Fin 2,
      if ∀ i : β, u (e i) = w i then (1 : ℝ) else 0) =
        ∑ u : ι → Fin 2,
          if ∀ x ∈ S, u x = v x then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            exact if_congr (hiff u) rfl rfl
    _ = (2 : ℝ) ^ (Fintype.card ι - S.card) :=
      wallFixedCoordinates_sum S v
    _ = (2 : ℝ) ^ (Fintype.card ι - Fintype.card β) := by
      rw [hcard]

/-- A position in a nonwrapping length-k window inside an n-word.
Wall (1949), Section 5, coordinate representation of windows. -/
private def wallUniformPosition
    (n k : ℕ) (hkn : k ≤ n)
    (j : Fin (n - k + 1)) (i : Fin k) : Fin n :=
  ⟨j.val + i.val, by
    have hj := j.isLt
    have hi := i.isLt
    omega⟩

private theorem wallUniformPosition_injective
    (n k : ℕ) (hkn : k ≤ n)
    (j : Fin (n - k + 1)) :
    Function.Injective (wallUniformPosition n k hkn j) := by
  intro i h e
  apply Fin.ext
  have hv := congrArg Fin.val e
  change j.val + i.val = j.val + h.val at hv
  omega

/-- The indicator that the finite uniform n-word contains w at
nonwrapping offset j. Wall (1949), Section 5, second-moment argument. -/
noncomputable def wallUniformWordIndicator
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j : Fin (n - k + 1)) (u : Fin n → Fin 2) : ℝ :=
  if ∀ i : Fin k, u (wallUniformPosition n k hkn j i) = w i
  then 1 else 0

private theorem wallUniformWordIndicator_bounds
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j : Fin (n - k + 1)) (u : Fin n → Fin 2) :
    0 ≤ wallUniformWordIndicator n k hkn w j u ∧
      wallUniformWordIndicator n k hkn w j u ≤ 1 := by
  unfold wallUniformWordIndicator
  split_ifs <;> constructor <;> norm_num

private theorem wallUniform_single_count
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j : Fin (n - k + 1)) :
    (∑ u : Fin n → Fin 2,
      wallUniformWordIndicator n k hkn w j u) =
        (2 : ℝ) ^ (n - k) := by
  have hsum := wallInjectiveCoordinates_sum
    (wallUniformPosition n k hkn j)
    (wallUniformPosition_injective n k hkn j) w
  simp only [Fintype.card_fin] at hsum
  refine Eq.trans (Finset.sum_congr rfl (fun u _ => ?_)) hsum
  unfold wallUniformWordIndicator
  split_ifs <;> rfl

private theorem wallUniform_pair_count_of_separated
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j h : Fin (n - k + 1)) (hsep : j.val + k ≤ h.val) :
    (∑ u : Fin n → Fin 2,
      wallUniformWordIndicator n k hkn w j u *
        wallUniformWordIndicator n k hkn w h u) =
          (2 : ℝ) ^ (n - 2 * k) := by
  classical
  let e : (Fin k ⊕ Fin k) → Fin n
    | Sum.inl i => wallUniformPosition n k hkn j i
    | Sum.inr i => wallUniformPosition n k hkn h i
  let v : (Fin k ⊕ Fin k) → Fin 2
    | Sum.inl i => w i
    | Sum.inr i => w i
  have he : Function.Injective e := by
    intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl r =>
            exact congrArg Sum.inl
              (wallUniformPosition_injective n k hkn j hab)
        | inr r =>
            have hv := congrArg Fin.val hab
            change j.val + i.val = h.val + r.val at hv
            have hi := i.isLt
            omega
    | inr i =>
        cases b with
        | inl r =>
            have hv := congrArg Fin.val hab
            change h.val + i.val = j.val + r.val at hv
            have hr := r.isLt
            omega
        | inr r =>
            exact congrArg Sum.inr
              (wallUniformPosition_injective n k hkn h hab)
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hp (u : Fin n → Fin 2) :
      (∀ x : Fin k ⊕ Fin k, u (e x) = v x) ↔
        (∀ i : Fin k, u (wallUniformPosition n k hkn j i) = w i) ∧
        (∀ i : Fin k, u (wallUniformPosition n k hkn h i) = w i) := by
    constructor
    · intro hu
      exact ⟨(fun i => hu (Sum.inl i)), (fun i => hu (Sum.inr i))⟩
    · rintro ⟨hu, hv⟩ (i | i)
      · exact hu i
      · exact hv i
  have hprod (u : Fin n → Fin 2) :
      wallUniformWordIndicator n k hkn w j u *
        wallUniformWordIndicator n k hkn w h u =
        (if ∀ x : Fin k ⊕ Fin k, u (e x) = v x
          then (1 : ℝ) else 0) := by
    change
      (if ∀ i : Fin k, u (wallUniformPosition n k hkn j i) = w i
        then (1 : ℝ) else 0) *
      (if ∀ i : Fin k, u (wallUniformPosition n k hkn h i) = w i
        then (1 : ℝ) else 0) =
      (if ∀ x : Fin k ⊕ Fin k, u (e x) = v x then (1 : ℝ) else 0)
    by_cases hj : ∀ i : Fin k, u (wallUniformPosition n k hkn j i) = w i
    · by_cases hh : ∀ i : Fin k, u (wallUniformPosition n k hkn h i) = w i
      · have hboth : ∀ x : Fin k ⊕ Fin k, u (e x) = v x :=
          (hp u).2 ⟨hj, hh⟩
        simp [hj, hh, hboth]
      · have hnot : ¬ ∀ x : Fin k ⊕ Fin k, u (e x) = v x := by
          intro hboth
          exact hh ((hp u).1 hboth).2
        rw [if_pos hj, if_neg hh, if_neg hnot, mul_zero]
    · have hnot : ¬ ∀ x : Fin k ⊕ Fin k, u (e x) = v x := by
        intro hboth
        exact hj ((hp u).1 hboth).1
      rw [if_neg hj, if_neg hnot, zero_mul]
  calc
    (∑ u : Fin n → Fin 2,
      wallUniformWordIndicator n k hkn w j u *
        wallUniformWordIndicator n k hkn w h u) =
        ∑ u : Fin n → Fin 2,
          if ∀ x : Fin k ⊕ Fin k, u (e x) = v x
          then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            exact hprod u
    _ = (2 : ℝ) ^ (Fintype.card (Fin n) -
          Fintype.card (Fin k ⊕ Fin k)) :=
      wallInjectiveCoordinates_sum e he v
    _ = (2 : ℝ) ^ (n - 2 * k) := by
      rw [Fintype.card_fin, hcard]

/-- Exact one-window and separated two-window counts for a uniform
binary n-word. Wall (1949), Section 5; corrected covariance
calculation, Section 3. -/
theorem wallUniform_window_counts
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2) :
    (∀ j : Fin (n - k + 1),
      (∑ u : Fin n → Fin 2,
        wallUniformWordIndicator n k hkn w j u) =
          (2 : ℝ) ^ (n - k)) ∧
    (∀ j h : Fin (n - k + 1),
      (j.val + k ≤ h.val ∨ h.val + k ≤ j.val) →
        (∑ u : Fin n → Fin 2,
          wallUniformWordIndicator n k hkn w j u *
            wallUniformWordIndicator n k hkn w h u) =
              (2 : ℝ) ^ (n - 2 * k)) := by
  constructor
  · intro j
    exact wallUniform_single_count n k hkn w j
  · intro j h hsep
    rcases hsep with hjh | hhj
    · exact wallUniform_pair_count_of_separated n k hkn w j h hjh
    · calc
        (∑ u : Fin n → Fin 2,
          wallUniformWordIndicator n k hkn w j u *
            wallUniformWordIndicator n k hkn w h u) =
          ∑ u : Fin n → Fin 2,
            wallUniformWordIndicator n k hkn w h u *
              wallUniformWordIndicator n k hkn w j u := by
                apply Finset.sum_congr rfl
                intro u _
                ring
        _ = (2 : ℝ) ^ (n - 2 * k) :=
          wallUniform_pair_count_of_separated n k hkn w h j hhj

/-- Mean of all admissible nonwrapping k-word indicators of
one uniform n-word. Wall (1949), Section 5, moving-average variance. -/
noncomputable def wallUniformWordMean
    (n k : ℕ) (hkn : k ≤ n)
    (w : Fin k → Fin 2) (u : Fin n → Fin 2) : ℝ :=
  (∑ j : Fin (n - k + 1),
    wallUniformWordIndicator n k hkn w j u) /
      ((n - k + 1 : ℕ) : ℝ)

private theorem wallUniform_covariance_zero
    (n k : ℕ) (hkn : k ≤ n) (w : Fin k → Fin 2)
    (j h : Fin (n - k + 1))
    (hsep : j.val + k ≤ h.val ∨ h.val + k ≤ j.val) :
    (∑ u : Fin n → Fin 2,
      (wallUniformWordIndicator n k hkn w j u - ((2 : ℝ) ^ k)⁻¹) *
        (wallUniformWordIndicator n k hkn w h u - ((2 : ℝ) ^ k)⁻¹)) = 0 := by
  classical
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let A : Fin (n - k + 1) → (Fin n → Fin 2) → ℝ :=
    wallUniformWordIndicator n k hkn w
  have hprob : (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n * p := by
    dsimp [p]
    exact pow_sub₀ (2 : ℝ) (by norm_num) hkn
  have htwok : 2 * k ≤ n := by
    rcases hsep with hjh | hhj
    · have hlast := h.isLt
      omega
    · have hlast := j.isLt
      omega
  have hprobPair :
      (2 : ℝ) ^ (n - 2 * k) = (2 : ℝ) ^ n * p ^ 2 := by
    have hkrest : k ≤ n - k := by omega
    calc
      (2 : ℝ) ^ (n - 2 * k) =
          (2 : ℝ) ^ ((n - k) - k) := by
            congr 1
            omega
      _ = (2 : ℝ) ^ (n - k) * ((2 : ℝ) ^ k)⁻¹ :=
        pow_sub₀ (2 : ℝ) (by norm_num) hkrest
      _ = (2 : ℝ) ^ n * p ^ 2 := by
        rw [hprob]
        dsimp [p]
        ring
  have hs : (∑ _u : Fin n → Fin 2, (p ^ 2 : ℝ)) =
      (2 : ℝ) ^ n * p ^ 2 := by
    simp
  have hsplit :
      (∑ u : Fin n → Fin 2, (A j u - p) * (A h u - p)) =
        (∑ u : Fin n → Fin 2, A j u * A h u) -
          p * (∑ u : Fin n → Fin 2, A j u) -
          p * (∑ u : Fin n → Fin 2, A h u) +
          (2 : ℝ) ^ n * p ^ 2 := by
    calc
      (∑ u : Fin n → Fin 2, (A j u - p) * (A h u - p)) =
          ∑ u : Fin n → Fin 2,
            (A j u * A h u - p * A j u - p * A h u + p ^ 2) := by
              apply Finset.sum_congr rfl
              intro u _
              ring
      _ = (∑ u : Fin n → Fin 2, A j u * A h u) -
            p * (∑ u : Fin n → Fin 2, A j u) -
            p * (∑ u : Fin n → Fin 2, A h u) +
            (2 : ℝ) ^ n * p ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, hs]
  change (∑ u : Fin n → Fin 2, (A j u - p) * (A h u - p)) = 0
  rw [hsplit, (wallUniform_window_counts n k hkn w).2 j h hsep,
    (wallUniform_window_counts n k hkn w).1 j,
    (wallUniform_window_counts n k hkn w).1 h,
    hprobPair, hprob]
  ring

/-- At most 2k-1 offsets overlap a fixed k-window.
Wall (1949), Section 5, corrected covariance count. -/
private theorem wallNear_card_le
    (q k : ℕ) (hk : 0 < k) (j : Fin q) :
    ((Finset.univ : Finset (Fin q)).filter
      (fun h => j.val < h.val + k ∧ h.val < j.val + k)).card ≤
        2 * k - 1 := by
  classical
  let S : Finset (Fin q) :=
    (Finset.univ : Finset (Fin q)).filter
      (fun h => j.val < h.val + k ∧ h.val < j.val + k)
  have hsubset :
      S.image Fin.val ⊆
        Finset.Ico (j.val - (k - 1)) (j.val + k) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    have hp : j.val < h.val + k ∧ h.val < j.val + k :=
      (Finset.mem_filter.mp hh).2
    simp only [Finset.mem_Ico]
    omega
  have hcard : S.card = (S.image Fin.val).card :=
    (Finset.card_image_of_injective S
      (by intro a b h; exact Fin.ext h)).symm
  calc
    ((Finset.univ : Finset (Fin q)).filter
      (fun h => j.val < h.val + k ∧ h.val < j.val + k)).card =
        (S.image Fin.val).card := hcard
    _ ≤ (Finset.Ico (j.val - (k - 1)) (j.val + k)).card :=
      Finset.card_le_card hsubset
    _ = (j.val + k) - (j.val - (k - 1)) :=
      Nat.card_Ico _ _
    _ ≤ 2 * k - 1 := by omega

/-- The uniform n-word moving mean has second moment at most
(2k-1)/(n-k+1). Wall (1949), Section 5; corrected moving-average
variance argument, Section 3. -/
theorem wallUniform_second_moment
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (w : Fin k → Fin 2) :
    (∑ u : Fin n → Fin 2,
      (wallUniformWordMean n k hkn w u - ((2 : ℝ) ^ k)⁻¹) ^ 2) ≤
        (2 : ℝ) ^ n *
          (((2 * k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) := by
  classical
  let q : ℕ := n - k + 1
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let V : Fin q → (Fin n → Fin 2) → ℝ :=
    fun j u => wallUniformWordIndicator n k hkn w j u - p
  have hq : 0 < q := by dsimp [q]; omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hpbounds : 0 ≤ p ∧ p ≤ 1 := by
    dsimp [p]
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hv (j : Fin q) (u : Fin n → Fin 2) :
      |V j u| ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := wallUniformWordIndicator_bounds n k hkn w j u
    apply abs_le.mpr
    dsimp only [V]
    constructor <;> linarith [hpbounds.1, hpbounds.2]
  have hprod (j h : Fin q) (u : Fin n → Fin 2) :
      V j u * V h u ≤ 1 := by
    calc
      V j u * V h u ≤ |V j u * V h u| := le_abs_self _
      _ = |V j u| * |V h u| := abs_mul _ _
      _ ≤ 1 * |V h u| :=
        mul_le_mul_of_nonneg_right (hv j u) (abs_nonneg _)
      _ ≤ 1 * 1 :=
        mul_le_mul_of_nonneg_left (hv h u) (by norm_num)
      _ = 1 := by ring
  have hsize :
      (∑ _u : Fin n → Fin 2, (1 : ℝ)) = (2 : ℝ) ^ n := by
    simp
  have hcov (j h : Fin q) :
      (∑ u : Fin n → Fin 2, V j u * V h u) ≤
        if j.val < h.val + k ∧ h.val < j.val + k
        then (2 : ℝ) ^ n else 0 := by
    by_cases hnear : j.val < h.val + k ∧ h.val < j.val + k
    · rw [if_pos hnear]
      calc
        (∑ u : Fin n → Fin 2, V j u * V h u) ≤
            ∑ _u : Fin n → Fin 2, (1 : ℝ) :=
          Finset.sum_le_sum (fun u _ => hprod j h u)
        _ = (2 : ℝ) ^ n := hsize
    · have hsep : j.val + k ≤ h.val ∨ h.val + k ≤ j.val := by
        omega
      have hz : (∑ u : Fin n → Fin 2, V j u * V h u) = 0 :=
        wallUniform_covariance_zero n k hkn w j h hsep
      rw [if_neg hnear, hz]
  have hrow (j : Fin q) :
      (∑ h : Fin q, ∑ u : Fin n → Fin 2, V j u * V h u) ≤
        (((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
    calc
      (∑ h : Fin q, ∑ u : Fin n → Fin 2, V j u * V h u) ≤
          ∑ h : Fin q,
            if j.val < h.val + k ∧ h.val < j.val + k
            then (2 : ℝ) ^ n else 0 :=
        Finset.sum_le_sum (fun h _ => hcov j h)
      _ =
          (((Finset.univ : Finset (Fin q)).filter
            (fun h => j.val < h.val + k ∧ h.val < j.val + k)).card : ℝ) *
            (2 : ℝ) ^ n := by
              rw [← Finset.sum_filter]
              simp
      _ ≤ ((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast wallNear_card_le q k hk j
  have hsq :
      (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) =
        ∑ j : Fin q, ∑ h : Fin q,
          ∑ u : Fin n → Fin 2, V j u * V h u := by
    calc
      (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) =
          ∑ u : Fin n → Fin 2,
            ∑ j : Fin q, ∑ h : Fin q, V j u * V h u := by
              apply Finset.sum_congr rfl
              intro u _
              calc
                (∑ j : Fin q, V j u) ^ 2 =
                    (∑ j : Fin q, V j u) *
                      (∑ h : Fin q, V h u) := by ring
                _ = ∑ j : Fin q, ∑ h : Fin q, V j u * V h u :=
                  Fintype.sum_mul_sum _ _
      _ = ∑ j : Fin q, ∑ u : Fin n → Fin 2,
            ∑ h : Fin q, V j u * V h u :=
        Finset.sum_comm
      _ = ∑ j : Fin q, ∑ h : Fin q,
            ∑ u : Fin n → Fin 2, V j u * V h u := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
  have hsumSq :
      (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) ≤
        (q : ℝ) * (((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
    rw [hsq]
    calc
      (∑ j : Fin q, ∑ h : Fin q,
        ∑ u : Fin n → Fin 2, V j u * V h u) ≤
          ∑ _j : Fin q,
            (((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :=
        Finset.sum_le_sum (fun j _ => hrow j)
      _ = (q : ℝ) * (((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
        simp
  have hsumV (u : Fin n → Fin 2) :
      (∑ j : Fin q, V j u) =
        (∑ j : Fin q, wallUniformWordIndicator n k hkn w j u) -
          (q : ℝ) * p := by
    dsimp [V]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hcenter (u : Fin n → Fin 2) :
      wallUniformWordMean n k hkn w u - p =
        (∑ j : Fin q, V j u) / (q : ℝ) := by
    change
      (∑ j : Fin q, wallUniformWordIndicator n k hkn w j u) / (q : ℝ) - p =
        (∑ j : Fin q, V j u) / (q : ℝ)
    rw [hsumV, sub_div, mul_div_cancel_left₀ p hqne]
  have hmeanSq :
      (∑ u : Fin n → Fin 2,
        (wallUniformWordMean n k hkn w u - p) ^ 2) =
      (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) /
        (q : ℝ) ^ 2 := by
    calc
      _ = ∑ u : Fin n → Fin 2,
          ((∑ j : Fin q, V j u) ^ 2 / (q : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl
            intro u _
            rw [hcenter u, div_pow]
      _ = (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) /
            (q : ℝ) ^ 2 := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
  change
    (∑ u : Fin n → Fin 2,
      (wallUniformWordMean n k hkn w u - p) ^ 2) ≤
        (2 : ℝ) ^ n * (((2 * k - 1 : ℕ) : ℝ) / (q : ℝ))
  calc
    (∑ u : Fin n → Fin 2,
      (wallUniformWordMean n k hkn w u - p) ^ 2) =
        (∑ u : Fin n → Fin 2, (∑ j : Fin q, V j u) ^ 2) /
          (q : ℝ) ^ 2 := hmeanSq
    _ ≤ ((q : ℝ) * (((2 * k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)) /
          (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hsumSq (sq_nonneg _)
    _ = (2 : ℝ) ^ n * (((2 * k - 1 : ℕ) : ℝ) / (q : ℝ)) := by
      field_simp [hqne]

private theorem wallUniformWordIndicator_cyclic
    (n k : ℕ) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2) (w : Fin k → Fin 2)
    (t : Fin (2 ^ n)) (j : Fin (n - k + 1)) :
    wallUniformWordIndicator n k hkn w j (wallCyclicWindow n c t) =
      wallCyclicIndicator n k c w (t.val + j.val) := by
  classical
  change
    (if ∀ i : Fin k,
      (wallCyclicWindow n c t) (wallUniformPosition n k hkn j i) = w i
      then (1 : ℝ) else 0) =
    (if ∀ i : Fin k,
      wallPeriodicCycle n c ((t.val + j.val) + i.val) = w i
      then (1 : ℝ) else 0)
  have hiff :
      (∀ i : Fin k,
        (wallCyclicWindow n c t) (wallUniformPosition n k hkn j i) = w i) ↔
      (∀ i : Fin k,
        wallPeriodicCycle n c ((t.val + j.val) + i.val) = w i) := by
    constructor
    · intro h i
      have hh := h i
      change wallPeriodicCycle n c (t.val + (j.val + i.val)) = w i at hh
      simpa only [Nat.add_assoc] using hh
    · intro h i
      have hh := h i
      change wallPeriodicCycle n c (t.val + (j.val + i.val)) = w i
      simpa only [Nat.add_assoc] using hh
  by_cases hleft : ∀ i : Fin k,
      (wallCyclicWindow n c t) (wallUniformPosition n k hkn j i) = w i
  · have hright := hiff.mp hleft
    simp [hleft, hright]
  · have hright : ¬ ∀ i : Fin k,
        wallPeriodicCycle n c ((t.val + j.val) + i.val) = w i := by
      intro hh
      exact hleft (hiff.mpr hh)
    simp [hleft, hright]

private theorem wallUniformWordMean_cyclic
    (n k : ℕ) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2) (w : Fin k → Fin 2)
    (t : Fin (2 ^ n)) :
    wallMovingMean (wallCyclicIndicator n k c w)
      (n - k + 1) t.val =
        wallUniformWordMean n k hkn w (wallCyclicWindow n c t) := by
  let q : ℕ := n - k + 1
  have hsum :
      (∑ j ∈ Finset.range q,
        wallCyclicIndicator n k c w (t.val + j)) =
      (∑ j : Fin q,
        wallUniformWordIndicator n k hkn w j (wallCyclicWindow n c t)) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    simp only [dif_pos hjq]
    exact (wallUniformWordIndicator_cyclic n k hkn c w t
      ⟨j, hjq⟩).symm
  change
    (∑ j ∈ Finset.range q, wallCyclicIndicator n k c w (t.val + j)) /
      (q : ℝ) =
    (∑ j : Fin q,
      wallUniformWordIndicator n k hkn w j (wallCyclicWindow n c t)) /
        (q : ℝ)
  rw [hsum]

/-- Cyclic de Bruijn moving means satisfy exactly the second-moment
premise of the cyclic prefix estimate. Wall (1949), Section 5;
corrected moving-average variance, Section 3. -/
theorem wallDeBruijn_second_moment
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (c : Fin (2 ^ n) → Fin 2) (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) :
    (∑ t ∈ Finset.range (2 ^ n),
      (wallMovingMean (wallCyclicIndicator n k c w)
        (n - k + 1) t - ((2 : ℝ) ^ k)⁻¹) ^ 2) ≤
      ((2 ^ n : ℕ) : ℝ) *
        (((2 * k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ)) := by
  classical
  let p : ℝ := ((2 : ℝ) ^ k)⁻¹
  let f : (Fin n → Fin 2) → ℝ :=
    fun u => (wallUniformWordMean n k hkn w u - p) ^ 2
  have hsum :
      (∑ t ∈ Finset.range (2 ^ n),
        (wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - p) ^ 2) =
        ∑ u : Fin n → Fin 2, f u := by
    calc
      (∑ t ∈ Finset.range (2 ^ n),
        (wallMovingMean (wallCyclicIndicator n k c w)
          (n - k + 1) t - p) ^ 2) =
          ∑ t : Fin (2 ^ n), f (wallCyclicWindow n c t) := by
            rw [Finset.sum_fin_eq_sum_range]
            apply Finset.sum_congr rfl
            intro t ht
            have htt : t < 2 ^ n := Finset.mem_range.mp ht
            simp only [dif_pos htt]
            change
              (wallMovingMean (wallCyclicIndicator n k c w)
                (n - k + 1) t - p) ^ 2 =
              (wallUniformWordMean n k hkn w
                (wallCyclicWindow n c ⟨t, htt⟩) - p) ^ 2
            exact congrArg (fun x : ℝ => (x - p) ^ 2)
              (wallUniformWordMean_cyclic n k hkn c w
                ⟨t, htt⟩)
      _ = ∑ u : Fin n → Fin 2, f u :=
        wallDeBruijn_uniform_sum n c hc f
  change
    (∑ t ∈ Finset.range (2 ^ n),
      (wallMovingMean (wallCyclicIndicator n k c w)
        (n - k + 1) t - p) ^ 2) ≤
      ((2 ^ n : ℕ) : ℝ) *
        (((2 * k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ))
  rw [hsum]
  change
    (∑ u : Fin n → Fin 2,
      (wallUniformWordMean n k hkn w u - ((2 : ℝ) ^ k)⁻¹) ^ 2) ≤
      ((2 ^ n : ℕ) : ℝ) *
        (((2 * k - 1 : ℕ) : ℝ) / ((n - k + 1 : ℕ) : ℝ))
  have hb := wallUniform_second_moment n k hk hkn w
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb

/-- Every initial segment of a cyclic de Bruijn period obeys the
square-root moving-average discrepancy estimate. Wall (1949),
Section 5; corrected concatenation bound, Section 3. -/
theorem wallDeBruijn_prefix_bound
    (n k L : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hL : L ≤ 2 ^ n)
    (c : Fin (2 ^ n) → Fin 2) (hc : IsCyclicDeBruijn n c)
    (w : Fin k → Fin 2) :
    |(wallCyclicPrefixCount n k c w L : ℝ) -
        ((L : ℝ) / (2 : ℝ) ^ k)| ≤
      ((2 ^ n : ℕ) : ℝ) *
        Real.sqrt (((2 * k - 1 : ℕ) : ℝ) /
          ((n - k + 1 : ℕ) : ℝ)) +
        ((n - k : ℕ) : ℝ) / 2 := by
  exact wallCyclic_prefix_bound_of_secondMoment
    n k L hk hkn hL c w
    (wallDeBruijn_second_moment n k hk hkn c hc w)

end Agafonov.Wall1949

#print axioms Agafonov.Wall1949.wallDeBruijn_uniform_sum
#print axioms Agafonov.Wall1949.wallUniform_window_counts
#print axioms Agafonov.Wall1949.wallUniform_second_moment
#print axioms Agafonov.Wall1949.wallDeBruijn_second_moment
#print axioms Agafonov.Wall1949.wallDeBruijn_prefix_bound
