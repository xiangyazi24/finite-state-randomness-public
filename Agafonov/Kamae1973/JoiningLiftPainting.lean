import Agafonov.Kamae1973.JoiningLiftConstruction
import Agafonov.Kamae1973.ErgodicPaintedSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite painting for the joining lift

The outcome law on each superblock has the prescribed conditional product
distribution. Its expected count vector is therefore the average of the
conditional internal counts over all admissible starts. A balanced sequence
of outcomes can then be painted into one first-coordinate sequence.
This is the finite construction in Kamae (1973), proof of Theorem 2,
§4.1, p. 129.
-/

namespace Agafonov.Kamae1973

open Classical
open scoped BigOperators

/-- The starts whose length-L blocks are wholly contained in superblock q
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
def joiningLiftAdmissibleStarts (q H L : ℕ) : Finset ℕ :=
  (Finset.Ico (q * H) ((q + 1) * H)).filter
    (fun i => i + L ≤ (q + 1) * H)

/-- The coordinate of the count vector assigned to a word of length
k+1, where k is the corresponding element of Fin r
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
noncomputable def joiningLiftWordIndexFin
    {A C : Type*} [Fintype A] [Fintype C]
    (r : ℕ) (k : Fin r) (w : Fin (k.val + 1) → A × C) :
    Fin (Fintype.card (JoiningLiftWordIndex A C r)) :=
  joiningLiftWordIndexEquivFin A C r ⟨k, w⟩

/-- The expected value of one controlled word-count coordinate in a
superblock, with respect to its finite outcome probability law
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
noncomputable def joiningLiftExpectedCount
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H r q : ℕ) (k : Fin r)
    (w : Fin (k.val + 1) → A × C) : ℝ :=
  ∑ ω : JoiningLiftOutcome A L H,
    joiningLiftOutcomeWeight ν β L H q ω *
      joiningLiftCountVector β L H r q ω
        (joiningLiftWordIndexFin r k w)

/-- Summing a product weight times a function of one coordinate leaves
the corresponding one-coordinate expectation. The other coordinate
weights disappear because each is normalized
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLift_sum_prod_pi_mul_at
    {X : Type*} [Fintype X] (n : ℕ)
    (p : Fin n → X → ℝ) (j : Fin n)
    (hp : ∀ i, (∑ x : X, p i x) = 1)
    (g : X → ℝ) :
    (∑ f : Fin n → X, (∏ i : Fin n, p i (f i)) * g (f j)) =
      ∑ x : X, p j x * g x := by
  classical
  let p' : Fin n → X → ℝ :=
    fun i x => p i x * (if i = j then g x else 1)
  calc
    (∑ f : Fin n → X, (∏ i : Fin n, p i (f i)) * g (f j)) =
        ∑ f : Fin n → X, ∏ i : Fin n, p' i (f i) := by
      apply Finset.sum_congr rfl
      intro f _
      calc
        (∏ i : Fin n, p i (f i)) * g (f j) =
            (∏ i : Fin n, p i (f i)) *
              (∏ i : Fin n, if i = j then g (f i) else 1) := by
          congr 1
          simp
        _ = ∏ i : Fin n, p' i (f i) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ x : X, p' i x :=
      joiningLift_sum_prod_pi n p'
    _ = ∑ x : X, p j x * g x := by
      have hterm (i : Fin n) :
          (∑ x : X, p' i x) =
            if i = j then (∑ x : X, p j x * g x) else 1 := by
        by_cases hij : i = j
        · subst i
          simp [p']
        · simp [p', hij, hp i]
      simp_rw [hterm]
      simp

/-- The valid offset-slot pairs are in bijection with the admissible
length-L starts of a superblock. The offset partition gives the unique
offset, and the slot representation gives its unique index
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLift_valid_slot_sum
    (q H L : ℕ) (hL : 0 < L) (f : ℕ → ℝ) :
    (∑ a : Fin L, ∑ j : Fin H,
      if joiningLiftBlockValid H L a j then
        f (joiningLiftBlockStart q H L a j)
      else 0) =
      ∑ i ∈ joiningLiftAdmissibleStarts q H L, f i := by
  classical
  let source : Finset (Fin L × Fin H) :=
    Finset.univ.filter (fun p => joiningLiftBlockValid H L p.1 p.2)
  let target := joiningLiftAdmissibleStarts q H L
  have hsource :
      (∑ a : Fin L, ∑ j : Fin H,
        if joiningLiftBlockValid H L a j then
          f (joiningLiftBlockStart q H L a j)
        else 0) =
        ∑ p ∈ source, f (joiningLiftBlockStart q H L p.1 p.2) := by
    calc
      (∑ a : Fin L, ∑ j : Fin H,
          if joiningLiftBlockValid H L a j then
            f (joiningLiftBlockStart q H L a j)
          else 0) =
          ∑ p : Fin L × Fin H,
            if joiningLiftBlockValid H L p.1 p.2 then
              f (joiningLiftBlockStart q H L p.1 p.2) else 0 := by
        exact (Fintype.sum_prod_type
          (fun p : Fin L × Fin H =>
            if joiningLiftBlockValid H L p.1 p.2 then
              f (joiningLiftBlockStart q H L p.1 p.2) else 0)).symm
      _ = ∑ p ∈ source, f (joiningLiftBlockStart q H L p.1 p.2) := by
        rw [← Finset.sum_filter]
  rw [hsource]
  refine Finset.sum_bij
    (fun p _ => joiningLiftBlockStart q H L p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    have hvalid := (Finset.mem_filter.mp hp).2
    have hmem :=
      joiningLiftBlockStart_mem_offsetBlockStarts q H L p.1 p.2 hvalid
    have hins := offsetBlockStarts_inside q H L p.1.val hmem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hins.1, ?_⟩, hins.2⟩
    omega
  · intro p hp p' hp' heq
    have hpvalid := (Finset.mem_filter.mp hp).2
    have hp'valid := (Finset.mem_filter.mp hp').2
    have hinside :=
      offsetBlockStarts_inside q H L p.1.val
        (joiningLiftBlockStart_mem_offsetBlockStarts q H L p.1 p.2 hpvalid)
    obtain ⟨a, _ha, huniq⟩ :=
      offsetBlockStarts_partition q H L hL
        (joiningLiftBlockStart q H L p.1 p.2) hinside
    have hpa := huniq p.1
      (joiningLiftBlockStart_mem_offsetBlockStarts q H L p.1 p.2 hpvalid)
    have hpb := huniq p'.1
      (by
        show joiningLiftBlockStart q H L p.1 p.2 ∈ offsetBlockStarts q H L p'.1.val
        rw [heq]
        exact joiningLiftBlockStart_mem_offsetBlockStarts q H L p'.1 p'.2 hp'valid)
    have hfirst : p.1 = p'.1 := hpa.trans hpb.symm
    have hmul : p.2.val * L = p'.2.val * L := by
      change q * H + p.1.val + p.2.val * L =
        q * H + p'.1.val + p'.2.val * L at heq
      rw [hfirst] at heq
      omega
    have hsecond : p.2.val = p'.2.val :=
      Nat.eq_of_mul_eq_mul_right hL hmul
    exact Prod.ext hfirst (Fin.ext hsecond)
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hinterval := Finset.mem_Ico.mp hi'.1
    obtain ⟨a, ha, _hunique⟩ :=
      offsetBlockStarts_partition q H L hL i ⟨hinterval.1, hi'.2⟩
    obtain ⟨j, hj, hstart⟩ :=
      joiningLift_finIndex_of_offsetBlockStart q H L hL a ha
    exact ⟨(a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hstart⟩
  · intro p hp
    rfl

/-- The coordinate of a count vector at a controlled word is the sum of the
internal counts of that word over the valid slots. -/
theorem joiningLiftCountVector_wordIndex
    {A C : Type*} [Fintype A] [Fintype C]
    (β : ℕ → C) (L H r q : ℕ) (ω : JoiningLiftOutcome A L H)
    (k : Fin r) (w : Fin (k.val + 1) → A × C) :
    joiningLiftCountVector β L H r q ω (joiningLiftWordIndexFin r k w) =
      ∑ j : Fin H,
        if joiningLiftBlockValid H L ω.1 j then
          (pairWordInternalCount L (ω.2 j)
            (wordAt β (joiningLiftBlockStart q H L ω.1 j) L) w : ℝ)
        else 0 := by
  have key : ∀ x : JoiningLiftWordIndex A C r, x = ⟨k, w⟩ →
      ∀ (b : Fin L → A) (c : Fin L → C),
        (pairWordInternalCount L b c x.2 : ℝ) = pairWordInternalCount L b c w := by
    rintro x rfl b c
    rfl
  unfold joiningLiftCountVector joiningLiftWordIndexFin
  rw [WithLp.ofLp_toLp]
  beta_reduce
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [key _ (Equiv.symm_apply_apply _ _)]

/-- The expected count in a superblock is the uniform average of the
conditional expected internal counts over all admissible starts
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLiftExpectedCount_eq_admissible_sum
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H r q : ℕ) (hL : 0 < L)
    (k : Fin r) (w : Fin (k.val + 1) → A × C) :
    joiningLiftExpectedCount ν β L H r q k w =
      (L : ℝ)⁻¹ *
        ∑ i ∈ joiningLiftAdmissibleStarts q H L,
          expectedPairWordCount ν L (wordAt β i L) w := by
  classical
  let p : Fin L → Fin H → (Fin L → A) → ℝ :=
    fun a j b =>
      conditionalBlockKernel ν L
        (wordAt β (joiningLiftBlockStart q H L a j) L) b
  have hnorm (a : Fin L) (j : Fin H) :
      ∑ b : Fin L → A, p a j b = 1 := by
    exact conditionalBlockKernel_sum ν L
      (wordAt β (joiningLiftBlockStart q H L a j) L)
  have hmargin (a : Fin L) (j : Fin H) :
      (∑ f : Fin H → Fin L → A,
        (∏ j' : Fin H, p a j' (f j')) *
          (if joiningLiftBlockValid H L a j then
            (pairWordInternalCount L (f j)
              (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ)
          else 0)) =
        if joiningLiftBlockValid H L a j then
          expectedPairWordCount ν L
            (wordAt β (joiningLiftBlockStart q H L a j) L) w
        else 0 := by
    by_cases hvalid : joiningLiftBlockValid H L a j
    · simp only [if_pos hvalid]
      calc
        (∑ f : Fin H → Fin L → A,
          (∏ j' : Fin H, p a j' (f j')) *
            (pairWordInternalCount L (f j)
              (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ)) =
          ∑ b : Fin L → A,
            p a j b *
              (pairWordInternalCount L b
                (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ) :=
          joiningLift_sum_prod_pi_mul_at H
            (fun j' b => p a j' b) j (hnorm a) 
            (fun b =>
              (pairWordInternalCount L b
                (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ))
        _ = expectedPairWordCount ν L
              (wordAt β (joiningLiftBlockStart q H L a j) L) w := by
          simp [expectedPairWordCount, p]
    · simp [hvalid]
  unfold joiningLiftExpectedCount
  simp only [joiningLiftCountVector_wordIndex]
  rw [Fintype.sum_prod_type]
  simp only [joiningLiftOutcomeWeight]
  calc
    _ = ∑ a : Fin L, (L : ℝ)⁻¹ * ∑ j : Fin H,
          (if joiningLiftBlockValid H L a j then
            expectedPairWordCount ν L
              (wordAt β (joiningLiftBlockStart q H L a j) L) w
          else 0) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      calc
        _ = ∑ f : Fin H → Fin L → A, ∑ j : Fin H,
              (L : ℝ)⁻¹ * ((∏ j' : Fin H, p a j' (f j')) *
                (if joiningLiftBlockValid H L a j then
                  (pairWordInternalCount L (f j)
                    (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ)
                else 0)) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [p]
          ring
        _ = ∑ j : Fin H, ∑ f : Fin H → Fin L → A,
              (L : ℝ)⁻¹ * ((∏ j' : Fin H, p a j' (f j')) *
                (if joiningLiftBlockValid H L a j then
                  (pairWordInternalCount L (f j)
                    (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ)
                else 0)) := Finset.sum_comm
        _ = (L : ℝ)⁻¹ * ∑ j : Fin H, ∑ f : Fin H → Fin L → A,
              (∏ j' : Fin H, p a j' (f j')) *
                (if joiningLiftBlockValid H L a j then
                  (pairWordInternalCount L (f j)
                    (wordAt β (joiningLiftBlockStart q H L a j) L) w : ℝ)
                else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
        _ = _ := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => hmargin a j)
    _ = (L : ℝ)⁻¹ * ∑ a : Fin L, ∑ j : Fin H,
          (if joiningLiftBlockValid H L a j then
            expectedPairWordCount ν L
              (wordAt β (joiningLiftBlockStart q H L a j) L) w
          else 0) := by
      rw [Finset.mul_sum]
    _ = _ := by
      rw [joiningLift_valid_slot_sum q H L hL
        (fun i => expectedPairWordCount ν L (wordAt β i L) w)]

/-- There is a choice of one finite superblock outcome at each stage whose
cumulative count-vector discrepancy from the cumulative weighted mean is
at most twice the vector radius times the square root of the number of
stages (Kamae 1973, Theorem 1, §3.2, used in Theorem 2, §4.1). -/
theorem joiningLiftBalancedChoice
    {A C : Type*} [Fintype A] [Fintype C]
    (ν : BlockFamily (A × C)) (β : ℕ → C)
    (L H r : ℕ) (hL : 0 < L) :
    ∃ choice : ℕ → JoiningLiftOutcome A L H,
      ∀ Q : ℕ,
        ‖∑ q ∈ Finset.range Q,
          (joiningLiftCountVector β L H r q (choice q) -
            weightedMean (fun ω => joiningLiftOutcomeWeight ν β L H q ω)
              (fun ω => joiningLiftCountVector β L H r q ω))‖ ≤
          2 *
            ((Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
              (H : ℝ) * (L : ℝ)) * Real.sqrt (Q : ℝ) := by
  classical
  let p : ∀ q : ℕ, JoiningLiftOutcome A L H → ℝ :=
    fun q ω => joiningLiftOutcomeWeight ν β L H q ω
  let X : ∀ q : ℕ, JoiningLiftOutcome A L H →
      EuclideanSpace ℝ
        (Fin (Fintype.card (JoiningLiftWordIndex A C r))) :=
    fun q ω => joiningLiftCountVector β L H r q ω
  let R : ℝ :=
    (Fintype.card (JoiningLiftWordIndex A C r) : ℝ) *
      (H : ℝ) * (L : ℝ)
  have hp : ∀ q ω, 0 ≤ p q ω := by
    intro q ω
    exact joiningLiftOutcomeWeight_nonneg ν β L H q ω
  have hpone : ∀ q, ∑ ω : JoiningLiftOutcome A L H, p q ω = 1 := by
    intro q
    exact joiningLiftOutcomeWeight_sum ν β L H q hL
  have hbound : ∀ q ω, ‖X q ω‖ ≤ R := by
    intro q ω
    exact joiningLiftCountVector_norm_le β L H r q ω
  obtain ⟨choice, hchoice⟩ :=
    exists_prefix_balanced_choices p hp hpone X R hbound
  refine ⟨choice, ?_⟩
  intro Q
  change
    ‖∑ q ∈ Finset.range Q,
      (X q (choice q) - weightedMean (p q) (X q))‖ ≤
      2 * R * Real.sqrt (Q : ℝ)
  exact hchoice Q

/-- The first-coordinate sequence painted from the selected superblock
outcomes. In each superblock it writes every valid selected block and fills
the uncovered positions with the fixed letter
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
noncomputable def joiningLiftSequence
    {A : Type*} [Fintype A]
    (L H : ℕ) (hL : 0 < L)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A) : ℕ → A :=
  fun n =>
    let q := n / H
    let a := (choice q).1
    if q * H + a.val ≤ n then
      let d := n - (q * H + a.val)
      let j := d / L
      if hslot : j < H ∧ a.val + (j + 1) * L ≤ H then
        (choice q).2 ⟨j, hslot.1⟩ ⟨d % L, Nat.mod_lt d hL⟩
      else
        filler
    else
      filler

/-- On every selected length-L block, the painted sequence agrees with
the word assigned to that slot in the chosen superblock outcome
(Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLiftSequence_on_block
    {A : Type*} [Fintype A]
    (L H : ℕ) (hL : 0 < L)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
    (q : ℕ) (j : Fin H)
    (hvalid : joiningLiftBlockValid H L (choice q).1 j)
    (t : Fin L) :
    joiningLiftSequence L H hL choice filler
      (joiningLiftBlockStart q H L (choice q).1 j + t.val) =
      (choice q).2 j t := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = joiningLiftBlockStart q H L (choice q).1 j + t.val :=
    ⟨_, rfl⟩
  rw [← hn]
  have hvalid' : (choice q).1.val + (j.val + 1) * L ≤ H := hvalid
  have e1 : (j.val + 1) * L = j.val * L + L := by ring
  have e2 : (q + 1) * H = q * H + H := by ring
  have ht := t.isLt
  have hn' : n = q * H + (choice q).1.val + j.val * L + t.val := by
    rw [hn]
    rfl
  have hlo : q * H ≤ n := by omega
  have hhi : n < (q + 1) * H := by omega
  have hq : n / H = q := Nat.div_eq_of_lt_le hlo hhi
  have hd : n - (q * H + (choice q).1.val) = j.val * L + t.val := by omega
  have hdiv : (j.val * L + t.val) / L = j.val := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  have hmod : (j.val * L + t.val) % L = t.val := by
    have hmoddiv := Nat.mod_add_div (j.val * L + t.val) L
    rw [hdiv, Nat.mul_comm L j.val] at hmoddiv
    omega
  have hgen : ∀ (q' d : ℕ), q' = n / H → d = n - (q' * H + (choice q').1.val) →
      q' * H + (choice q').1.val ≤ n →
      (∀ hslot : d / L < H ∧ (choice q').1.val + (d / L + 1) * L ≤ H,
        (choice q').2 ⟨d / L, hslot.1⟩ ⟨d % L, Nat.mod_lt d hL⟩ = (choice q).2 j t) →
      joiningLiftSequence L H hL choice filler n = (choice q).2 j t := by
    rintro q' d rfl rfl hb hfin
    unfold joiningLiftSequence
    dsimp only
    rw [if_pos hb]
    split_ifs with hslot
    · exact hfin hslot
    · exfalso
      apply hslot
      have hq' : n / H = q := hq
      rw [hq', hd, hdiv]
      exact ⟨j.isLt, hvalid'⟩
  refine hgen q (j.val * L + t.val) hq.symm hd.symm (by omega) (fun hslot => ?_)
  have h1 : (⟨(j.val * L + t.val) / L, hslot.1⟩ : Fin H) = j := Fin.ext hdiv
  have h2 : (⟨(j.val * L + t.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = t := Fin.ext hmod
  rw [h1, h2]

/-- The internal pair-word count in a selected painted block is exactly
the internal pair-word count of its assigned outcome word and the observed
second-coordinate block (Kamae 1973, Theorem 2, §4.1, p. 129). -/
theorem joiningLift_pair_count_on_block
    {A C : Type*} [Fintype A] [Fintype C]
    (β : ℕ → C) (L H : ℕ) (hL : 0 < L)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
    (q : ℕ) (j : Fin H)
    (hvalid : joiningLiftBlockValid H L (choice q).1 j)
    {k : ℕ} (w : Fin k → A × C) :
    pairWordInternalCount L
        (wordAt (joiningLiftSequence L H hL choice filler)
          (joiningLiftBlockStart q H L (choice q).1 j) L)
        (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w =
      pairWordInternalCount L ((choice q).2 j)
        (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w := by
  have hword :
      wordAt (joiningLiftSequence L H hL choice filler)
        (joiningLiftBlockStart q H L (choice q).1 j) L =
        (choice q).2 j := by
    funext t
    exact joiningLiftSequence_on_block L H hL choice filler q j hvalid t
  rw [hword]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.joiningLift_sum_prod_pi_mul_at
#print axioms Agafonov.Kamae1973.joiningLift_valid_slot_sum
#print axioms Agafonov.Kamae1973.joiningLiftExpectedCount_eq_admissible_sum
#print axioms Agafonov.Kamae1973.joiningLiftBalancedChoice
#print axioms Agafonov.Kamae1973.joiningLiftSequence_on_block
#print axioms Agafonov.Kamae1973.joiningLift_pair_count_on_block
