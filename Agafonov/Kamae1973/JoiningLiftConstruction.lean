import Agafonov.Kamae1973.JoiningApproximation
import Agafonov.Kamae1973.FiniteVectorBalance
import Agafonov.Kamae1973.ErgodicBlockPainting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Agafonov.Kamae1973

open scoped BigOperators

/-- The block scale in the fixed-scale lifting construction
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
noncomputable def joiningLiftBlockLength (r : ℕ) (ε : ℝ) : ℕ :=
  max r ⌈16 * (r : ℝ) / ε⌉₊

/-- The superblock scale in the fixed-scale lifting construction
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
noncomputable def joiningLiftSuperblockLength (r : ℕ) (ε : ℝ) : ℕ :=
  ⌈64 * (joiningLiftBlockLength r ε : ℝ) / ε⌉₊

/-- The block scale is positive whenever the requested resolution is
positive (Kamae 1973, Theorem 2, §4.1). -/
theorem joiningLiftBlockLength_pos
    (r : ℕ) (ε : ℝ) (hr : 0 < r) :
    0 < joiningLiftBlockLength r ε := by
  unfold joiningLiftBlockLength
  exact lt_of_lt_of_le hr (le_max_left _ _)

/-- The block scale dominates the requested accuracy scale
(Kamae 1973, Theorem 2, §4.1). -/
theorem joiningLiftBlockLength_scale
    (r : ℕ) (ε : ℝ) :
    16 * (r : ℝ) / ε ≤ (joiningLiftBlockLength r ε : ℝ) := by
  unfold joiningLiftBlockLength
  rw [Nat.cast_max]
  calc
    16 * (r : ℝ) / ε ≤ (⌈16 * (r : ℝ) / ε⌉₊ : ℝ) :=
      Nat.le_ceil _
    _ ≤ max (r : ℝ) (⌈16 * (r : ℝ) / ε⌉₊ : ℝ) :=
      le_max_right _ _

/-- The superblock scale is positive when the block scale and accuracy
are positive (Kamae 1973, Theorem 2, §4.1). -/
theorem joiningLiftSuperblockLength_pos
    (r : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    0 < joiningLiftSuperblockLength r ε := by
  unfold joiningLiftSuperblockLength
  have hLpos : (0 : ℝ) < (joiningLiftBlockLength r ε : ℝ) :=
    Nat.cast_pos.mpr (joiningLiftBlockLength_pos r ε hr)
  have harg : 0 < 64 * (joiningLiftBlockLength r ε : ℝ) / ε :=
    div_pos (mul_pos (by linarith) hLpos) hε
  have hceil :
      64 * (joiningLiftBlockLength r ε : ℝ) / ε ≤
        (⌈64 * (joiningLiftBlockLength r ε : ℝ) / ε⌉₊ : ℝ) :=
    Nat.le_ceil _
  exact_mod_cast (lt_of_lt_of_le harg hceil)

/-- The superblock scale dominates its prescribed real lower bound
(Kamae 1973, Theorem 2, §4.1). -/
theorem joiningLiftSuperblockLength_scale
    (r : ℕ) (ε : ℝ) :
    64 * (joiningLiftBlockLength r ε : ℝ) / ε ≤
      (joiningLiftSuperblockLength r ε : ℝ) := by
  unfold joiningLiftSuperblockLength
  exact Nat.le_ceil _

/-- The two discarded proportions in the fixed-scale argument have total
strictly smaller than the requested accuracy
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLiftError_lt
    (r : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    2 * (r : ℝ) / (joiningLiftBlockLength r ε : ℝ) +
      8 * (joiningLiftBlockLength r ε : ℝ) /
        (joiningLiftSuperblockLength r ε : ℝ) < ε := by
  let L := joiningLiftBlockLength r ε
  let H := joiningLiftSuperblockLength r ε
  change 2 * (r : ℝ) / (L : ℝ) + 8 * (L : ℝ) / (H : ℝ) < ε
  have hLpos : 0 < L := by
    change 0 < joiningLiftBlockLength r ε
    exact joiningLiftBlockLength_pos r ε hr
  have hHpos : 0 < H := by
    change 0 < joiningLiftSuperblockLength r ε
    exact joiningLiftSuperblockLength_pos r ε hr hε
  have hLscale : 16 * (r : ℝ) / ε ≤ (L : ℝ) := by
    change 16 * (r : ℝ) / ε ≤
      (joiningLiftBlockLength r ε : ℝ)
    exact joiningLiftBlockLength_scale r ε
  have hHscale : 64 * (L : ℝ) / ε ≤ (H : ℝ) := by
    change 64 * (joiningLiftBlockLength r ε : ℝ) / ε ≤
      (joiningLiftSuperblockLength r ε : ℝ)
    exact joiningLiftSuperblockLength_scale r ε
  have hLmul : 16 * (r : ℝ) ≤ (L : ℝ) * ε :=
    (div_le_iff₀ hε).mp hLscale
  have hHmul : 64 * (L : ℝ) ≤ (H : ℝ) * ε :=
    (div_le_iff₀ hε).mp hHscale
  have hfirst : 2 * (r : ℝ) / (L : ℝ) ≤ ε / 8 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hLpos)).mpr
    linarith
  have hsecond : 8 * (L : ℝ) / (H : ℝ) ≤ ε / 8 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hHpos)).mpr
    linarith
  calc
    2 * (r : ℝ) / (L : ℝ) + 8 * (L : ℝ) / (H : ℝ)
        ≤ ε / 8 + ε / 8 := add_le_add hfirst hsecond
    _ = ε / 4 := by ring
    _ < ε := by linarith

/-- The number of internal occurrences of a positive-length word in one
length-L block is at most L
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem pairWordInternalCount_le_of_pos
    {A C : Type*} [Fintype A] [Fintype C]
    (L : ℕ) (b : Fin L → A) (c : Fin L → C)
    {k : ℕ} (hk : 0 < k) (w : Fin k → A × C) :
    pairWordInternalCount L b c w ≤ L := by
  classical
  unfold pairWordInternalCount
  calc
    ((Finset.univ.filter _).card) ≤
        (Finset.univ : Finset (Fin (L + 1 - k))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = L + 1 - k := by simp
    _ ≤ L := by omega

/-- Conditional expected internal counts are nonnegative
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem expectedPairWordCount_nonneg
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) {k : ℕ} (w : Fin k → A × C) :
    0 ≤ expectedPairWordCount ν L c w := by
  classical
  unfold expectedPairWordCount
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg
    (conditionalBlockKernel_nonneg ν L c b)
    (Nat.cast_nonneg _)

/-- Conditional expected internal counts are at most the block length for
positive-length words (Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem expectedPairWordCount_le_of_pos
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (L : ℕ)
    (c : Fin L → C) {k : ℕ} (hk : 0 < k)
    (w : Fin k → A × C) :
    expectedPairWordCount ν L c w ≤ L := by
  classical
  unfold expectedPairWordCount
  calc
    (∑ b : Fin L → A,
        conditionalBlockKernel ν L c b *
          (pairWordInternalCount L b c w : ℝ))
        ≤ ∑ b : Fin L → A,
            conditionalBlockKernel ν L c b * (L : ℝ) := by
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (pairWordInternalCount_le_of_pos L b c hk w))
            (conditionalBlockKernel_nonneg ν L c b)
    _ = (∑ b : Fin L → A, conditionalBlockKernel ν L c b) * (L : ℝ) := by
          rw [Finset.sum_mul]
    _ = (L : ℝ) := by
          rw [conditionalBlockKernel_sum]
          simp

/-- The start of the j-th possible length-L slot in offset a
of superblock q. -/
def joiningLiftBlockStart
    (q H L : ℕ) (a : Fin L) (j : Fin H) : ℕ :=
  q * H + a.val + j.val * L

/-- Whether the j-th possible slot fits wholly in its superblock. -/
def joiningLiftBlockValid
    (H L : ℕ) (a : Fin L) (j : Fin H) : Prop :=
  a.val + (j.val + 1) * L ≤ H

/-- Every valid finite slot is a member of the offset partition
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLiftBlockStart_mem_offsetBlockStarts
    (q H L : ℕ) (a : Fin L) (j : Fin H)
    (hvalid : joiningLiftBlockValid H L a j) :
    joiningLiftBlockStart q H L a j ∈ offsetBlockStarts q H L a.val := by
  classical
  unfold offsetBlockStarts
  apply Finset.mem_image.mpr
  refine ⟨j.val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hvalid⟩, ?_⟩
  rfl

/-- Every start in an offset class is represented by a unique finite slot
when the block length is positive
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLift_finIndex_of_offsetBlockStart
    (q H L : ℕ) (hL : 0 < L) (a : Fin L) {i : ℕ}
    (hi : i ∈ offsetBlockStarts q H L a.val) :
    ∃ j : Fin H,
      joiningLiftBlockValid H L a j ∧ joiningLiftBlockStart q H L a j = i := by
  classical
  unfold offsetBlockStarts at hi
  rcases Finset.mem_image.mp hi with ⟨j, hj, hji⟩
  rcases Finset.mem_filter.mp hj with ⟨_, hvalid⟩
  have hLone : 1 ≤ L := by omega
  have hmul : j + 1 ≤ (j + 1) * L := by
    calc
      j + 1 = (j + 1) * 1 := by simp
      _ ≤ (j + 1) * L := Nat.mul_le_mul_left (j + 1) hLone
  have hbound : (j + 1) * L ≤ H := by omega
  have hjlt : j < H := by omega
  refine ⟨⟨j, hjlt⟩, hvalid, ?_⟩
  change q * H + a.val + j * L = i
  exact hji

/-- The finite outcome space for a superblock: an offset and one
length-L first-coordinate word for each possible slot. -/
abbrev JoiningLiftOutcome (A : Type*) (L H : ℕ) :=
  Fin L × (Fin H → Fin L → A)

/-- The product conditional weight of a superblock outcome
(Kamae 1973, Theorem 2, §4.1, p. 129). Invalid slots are harmless dummy
coordinates with normalized conditional kernels. -/
noncomputable def joiningLiftOutcomeWeight
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H q : ℕ) (ω : JoiningLiftOutcome A L H) : ℝ :=
  (L : ℝ)⁻¹ *
    ∏ j : Fin H,
      conditionalBlockKernel ν L
        (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
        (ω.2 j)

/-- Every superblock outcome has nonnegative weight. -/
theorem joiningLiftOutcomeWeight_nonneg
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H q : ℕ) (ω : JoiningLiftOutcome A L H) :
    0 ≤ joiningLiftOutcomeWeight ν β L H q ω := by
  unfold joiningLiftOutcomeWeight
  apply mul_nonneg
  · exact inv_nonneg.mpr (Nat.cast_nonneg L)
  · apply Finset.prod_nonneg
    intro j _
    exact conditionalBlockKernel_nonneg ν L
      (wordAt β (joiningLiftBlockStart q H L ω.1 j) L) (ω.2 j)

/-- Finite product sums factor into the product of their coordinate sums.
This is the finite product normalization identity used for superblock
outcome weights. -/
theorem joiningLift_sum_prod_pi
    {X : Type*} [Fintype X] (n : ℕ)
    (p : Fin n → X → ℝ) :
    (∑ f : Fin n → X, ∏ j : Fin n, p j (f j)) =
      ∏ j : Fin n, ∑ x : X, p j x := by
  classical
  simpa using
    (Finset.sum_prod_piFinset
      (s := (Finset.univ : Finset X)) (g := p))

/-- The superblock outcome weights form a probability distribution
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLiftOutcomeWeight_sum
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H q : ℕ) (hL : 0 < L) :
    (∑ ω : JoiningLiftOutcome A L H,
      joiningLiftOutcomeWeight ν β L H q ω) = 1 := by
  classical
  unfold joiningLiftOutcomeWeight
  rw [Fintype.sum_prod_type]
  calc
    (∑ a : Fin L, ∑ f : Fin H → Fin L → A,
        (L : ℝ)⁻¹ *
          ∏ j : Fin H,
            conditionalBlockKernel ν L
              (wordAt β (joiningLiftBlockStart q H L a j) L) (f j)) =
      ∑ a : Fin L, (L : ℝ)⁻¹ *
        ∏ j : Fin H, ∑ b : Fin L → A,
          conditionalBlockKernel ν L
            (wordAt β (joiningLiftBlockStart q H L a j) L) b := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum, joiningLift_sum_prod_pi]
    _ = ∑ a : Fin L, (L : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro a _
        simp [conditionalBlockKernel_sum]
    _ = 1 := by
        calc
          (∑ a : Fin L, (L : ℝ)⁻¹) =
              (L : ℝ) * (L : ℝ)⁻¹ := by simp
          _ = 1 := mul_inv_cancel₀ (ne_of_gt (Nat.cast_pos.mpr hL))

/-- The finite index set of all pair words of lengths one through r. -/
abbrev JoiningLiftWordIndex (A C : Type*) (r : ℕ) :=
  Σ k : Fin r, Fin (k.val + 1) → A × C

/-- A canonical enumeration of the finite set of controlled pair words. -/
noncomputable def joiningLiftWordIndexEquivFin
    (A C : Type*) [Fintype A] [Fintype C] (r : ℕ) :
    JoiningLiftWordIndex A C r ≃
      Fin (Fintype.card (JoiningLiftWordIndex A C r)) := by
  classical
  exact Fintype.equivFin _

/-- The vector of internal pair counts in the selected length-L slots
of a superblock outcome. -/
noncomputable def joiningLiftCountVector
    {A C : Type*} [Fintype A] [Fintype C]
    (β : ℕ → C) (L H r q : ℕ)
    (ω : JoiningLiftOutcome A L H) :
    EuclideanSpace ℝ
      (Fin (Fintype.card (JoiningLiftWordIndex A C r))) := by
  classical
  exact WithLp.toLp 2 fun t =>
    ∑ j : Fin H,
      if joiningLiftBlockValid H L ω.1 j then
        (pairWordInternalCount L (ω.2 j)
          (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
          ((joiningLiftWordIndexEquivFin A C r).symm t).2 : ℝ)
      else 0

/-- Every coordinate of a superblock count vector lies between zero and
H * L. -/
theorem joiningLiftCountVector_coord_bounds
    {A C : Type*} [Fintype A] [Fintype C]
    (β : ℕ → C) (L H r q : ℕ)
    (ω : JoiningLiftOutcome A L H)
    (t : Fin (Fintype.card (JoiningLiftWordIndex A C r))) :
    0 ≤ joiningLiftCountVector β L H r q ω t ∧
      joiningLiftCountVector β L H r q ω t ≤ (H : ℝ) * (L : ℝ) := by
  classical
  change
    0 ≤ (∑ j : Fin H,
      if joiningLiftBlockValid H L ω.1 j then
        (pairWordInternalCount L (ω.2 j)
          (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
          ((joiningLiftWordIndexEquivFin A C r).symm t).2 : ℝ)
      else 0) ∧
    (∑ j : Fin H,
      if joiningLiftBlockValid H L ω.1 j then
        (pairWordInternalCount L (ω.2 j)
          (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
          ((joiningLiftWordIndexEquivFin A C r).symm t).2 : ℝ)
      else 0) ≤ (H : ℝ) * (L : ℝ)
  constructor
  · apply Finset.sum_nonneg
    intro j _
    by_cases h : joiningLiftBlockValid H L ω.1 j
    · rw [if_pos h]
      exact Nat.cast_nonneg _
    · rw [if_neg h]
  · calc
      (∑ j : Fin H,
          if joiningLiftBlockValid H L ω.1 j then
            (pairWordInternalCount L (ω.2 j)
              (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
              ((joiningLiftWordIndexEquivFin A C r).symm t).2 : ℝ)
          else 0)
          ≤ ∑ j : Fin H, (L : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            by_cases h : joiningLiftBlockValid H L ω.1 j
            · rw [if_pos h]
              exact Nat.cast_le.mpr
                (pairWordInternalCount_le_of_pos L (ω.2 j)
                  (wordAt β (joiningLiftBlockStart q H L ω.1 j) L)
                  (hk := by omega)
                  ((joiningLiftWordIndexEquivFin A C r).symm t).2)
            · rw [if_neg h]
              exact Nat.cast_nonneg _
      _ = (H : ℝ) * (L : ℝ) := by simp

/-- A uniform Euclidean bound for the superblock count vectors. The coarse
card * H * L bound is sufficient because all three parameters are fixed
before the prefix-balancing limit is taken. -/
theorem joiningLiftCountVector_norm_le
    {A C : Type*} [Fintype A] [Fintype C]
    (β : ℕ → C) (L H r q : ℕ)
    (ω : JoiningLiftOutcome A L H) :
    ‖joiningLiftCountVector β L H r q ω‖ ≤
      (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
        (H : ℝ) * (L : ℝ) := by
  classical
  let d := Fintype.card (JoiningLiftWordIndex A C r)
  let x : EuclideanSpace ℝ (Fin d) :=
    joiningLiftCountVector β L H r q ω
  change ‖x‖ ≤
    (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
      (H : ℝ) * (L : ℝ)
  have hdecomp :
      x = ∑ t : Fin d,
        (PiLp.single 2 t (x.ofLp t) : EuclideanSpace ℝ (Fin d)) := by
    ext t
    simp
  calc
    ‖x‖ =
        ‖∑ t : Fin d,
          (PiLp.single 2 t (x.ofLp t) : EuclideanSpace ℝ (Fin d))‖ :=
      congrArg (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) hdecomp
    _ ≤ ∑ t : Fin d, ‖(PiLp.single 2 t (x.ofLp t) : EuclideanSpace ℝ (Fin d))‖ :=
      norm_sum_le (Finset.univ : Finset (Fin d))
        (fun t => (PiLp.single 2 t (x.ofLp t) : EuclideanSpace ℝ (Fin d)))
    _ = ∑ t : Fin d, ‖x.ofLp t‖ := by
      apply Finset.sum_congr rfl
      intro t _
      simp
    _ ≤ ∑ t : Fin d, (H : ℝ) * (L : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      have hcoord := joiningLiftCountVector_coord_bounds β L H r q ω t
      change 0 ≤ x.ofLp t ∧
        x.ofLp t ≤ (H : ℝ) * (L : ℝ) at hcoord
      rw [Real.norm_eq_abs, abs_of_nonneg hcoord.1]
      exact hcoord.2
    _ = (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
        ((H : ℝ) * (L : ℝ)) := by
          simp [d]
    _ = (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
        (H : ℝ) * (L : ℝ) := by ring

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.joiningLiftBlockLength_pos
#print axioms Agafonov.Kamae1973.joiningLiftBlockLength_scale
#print axioms Agafonov.Kamae1973.joiningLiftSuperblockLength_pos
#print axioms Agafonov.Kamae1973.joiningLiftSuperblockLength_scale
#print axioms Agafonov.Kamae1973.joiningLiftError_lt
#print axioms Agafonov.Kamae1973.pairWordInternalCount_le_of_pos
#print axioms Agafonov.Kamae1973.expectedPairWordCount_nonneg
#print axioms Agafonov.Kamae1973.expectedPairWordCount_le_of_pos
#print axioms Agafonov.Kamae1973.joiningLiftBlockStart_mem_offsetBlockStarts
#print axioms Agafonov.Kamae1973.joiningLift_finIndex_of_offsetBlockStart
#print axioms Agafonov.Kamae1973.joiningLiftOutcomeWeight_nonneg
#print axioms Agafonov.Kamae1973.joiningLift_sum_prod_pi
#print axioms Agafonov.Kamae1973.joiningLiftOutcomeWeight_sum
#print axioms Agafonov.Kamae1973.joiningLiftCountVector_coord_bounds
#print axioms Agafonov.Kamae1973.joiningLiftCountVector_norm_le
