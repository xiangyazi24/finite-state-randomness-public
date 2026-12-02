import Agafonov.Kamae1973.JoiningLiftPainting

/-!
# Counting pair words in a painted joining superblock

The controlled internal windows of the selected blocks are disjoint.
Their pair-word counts are therefore bounded above by the full count in
the superblock, and the difference is bounded by the uncovered positions
and the ends of the selected blocks. This is the finite boundary estimate
in Kamae (1973), proof of Theorem 2, Section 4.1.
-/

namespace Agafonov.Kamae1973

open Classical
open scoped BigOperators

private theorem joiningLift_wordAt_subwindow
    {D : Type*} (x : ℕ → D) (b t L k : ℕ)
    (ht : t + k ≤ L) :
    wordAt x (b + t) k =
      fun j => wordAt x b L ⟨t + j.val, by omega⟩ := by
  funext j
  simp [wordAt, Nat.add_assoc]

private theorem joiningLift_internal_count_card
    {D : Type*} [Fintype D] [DecidableEq D]
    (x : ℕ → D) (b L k : ℕ) (u : Fin k → D)
    (hkL : k ≤ L) :
    ((Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt x i k = u)).card =
      internalWordCount L k (wordAt x b L) u := by
  classical
  unfold internalWordCount
  apply Finset.card_bij
    (fun i hi => ⟨i - b, by
      have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      omega⟩)
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hI := Finset.mem_Ico.mp hi'.1
    have ht : (i - b) + k ≤ L := by omega
    have hsub := joiningLift_wordAt_subwindow x b (i - b) L k ht
    have hindex : b + (i - b) = i := Nat.add_sub_of_le hI.1
    have hword : wordAt x (b + (i - b)) k = u := by
      simpa [hindex] using hi'.2
    rw [hsub] at hword
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j => congrFun hword j
  · intro i hi j hj heq
    have hiI := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
    have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hval : i - b = j - b := congrArg Fin.val heq
    omega
  · intro t ht
    have ht' : ∀ j : Fin k,
        wordAt x b L ⟨t.val + j.val, by omega⟩ = u j := by
      simpa using ht
    refine ⟨b + t.val, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, ?_⟩
      · omega
      · have hsub :=
          joiningLift_wordAt_subwindow x b t.val L k (by omega)
        rw [hsub]
        funext j
        exact ht' j
    · apply Fin.ext
      simp

/-- Internal pair hits in a valid slot coincide with the corresponding
physical-window hits of the pasted joining. Kamae (1973), Theorem 2,
Section 4.1. -/
private theorem joiningLift_slot_internal_card
    {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C]
    (β : ℕ → C) (L H : ℕ) (hL : 0 < L)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
    (q : ℕ) (j : Fin H)
    (hvalid : joiningLiftBlockValid H L (choice q).1 j)
    {k : ℕ} (w : Fin k → A × C) (hkL : k ≤ L) :
    ((Finset.Ico (joiningLiftBlockStart q H L (choice q).1 j)
        (joiningLiftBlockStart q H L (choice q).1 j + (L + 1 - k))).filter
      (fun i => wordAt
        (fun n => (joiningLiftSequence L H hL choice filler n, β n)) i k = w)).card =
      pairWordInternalCount L ((choice q).2 j)
        (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w := by
  classical
  let b := joiningLiftBlockStart q H L (choice q).1 j
  let x : ℕ → A × C :=
    fun n => (joiningLiftSequence L H hL choice filler n, β n)
  have hword :
      wordAt x b L =
        fun t => ((choice q).2 j t, wordAt β b L t) := by
    funext t
    dsimp only [wordAt, x]
    rw [joiningLiftSequence_on_block L H hL choice filler q j hvalid t]
  calc
    ((Finset.Ico b (b + (L + 1 - k))).filter
        (fun i => wordAt x i k = w)).card =
        internalWordCount L k (wordAt x b L) w :=
      joiningLift_internal_count_card x b L k w hkL
    _ = pairWordInternalCount L ((choice q).2 j) (wordAt β b L) w := by
      rw [hword]
      unfold internalWordCount pairWordInternalCount
      congr

/-- The number of valid slots multiplied by the block length is at most
the superblock length, with a remainder smaller than twice the block
length. Kamae (1973), Theorem 2, Section 4.1. -/
private theorem joiningLift_valid_slots_bounds
    (H L : ℕ) (hL : 0 < L) (a : Fin L) :
    let B : Finset (Fin H) :=
      Finset.univ.filter (fun j => joiningLiftBlockValid H L a j)
    L * B.card ≤ H ∧ H - L * B.card < 2 * L := by
  classical
  let B : Finset (Fin H) :=
    Finset.univ.filter (fun j => joiningLiftBlockValid H L a j)
  let J := (H - a.val) / L
  change L * B.card ≤ H ∧ H - L * B.card < 2 * L
  have hJle : J ≤ H :=
    (Nat.div_le_self (H - a.val) L).trans (Nat.sub_le H a.val)
  have hvalid (j : Fin H) :
      joiningLiftBlockValid H L a j ↔ j.val < J := by
    by_cases hAH : a.val ≤ H
    · constructor
      · intro h
        have hmul : (j.val + 1) * L ≤ H - a.val := by
          dsimp [joiningLiftBlockValid] at h
          omega
        have hj' : j.val + 1 ≤ (H - a.val) / L :=
          (Nat.le_div_iff_mul_le hL).2 hmul
        dsimp [J]
        omega
      · intro h
        have hj' : j.val + 1 ≤ (H - a.val) / L := by
          dsimp [J] at h
          omega
        have hmul : (j.val + 1) * L ≤ H - a.val :=
          (Nat.le_div_iff_mul_le hL).1 hj'
        dsimp [joiningLiftBlockValid]
        omega
    · constructor
      · intro h
        dsimp [joiningLiftBlockValid] at h
        omega
      · intro h
        have hzero : H - a.val = 0 := by omega
        dsimp [J] at h
        rw [hzero, Nat.zero_div] at h
        omega
  let embed : Fin J → Fin H :=
    fun t => ⟨t.val, lt_of_lt_of_le t.isLt hJle⟩
  have hinj : Function.Injective embed := by
    intro j k hjk
    apply Fin.ext
    have h := congrArg Fin.val hjk
    exact h
  have himage :
      B = (Finset.univ : Finset (Fin J)).image embed := by
    ext j
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hj
      have hj' := (hvalid j).1 hj
      exact ⟨⟨j.val, hj'⟩, Fin.ext rfl⟩
    · rintro ⟨t, rfl⟩
      exact (hvalid (embed t)).2 t.isLt
  have hBcard : B.card = J := by
    rw [himage, Finset.card_image_of_injective _ hinj]
    simp
  have hmul : L * J ≤ H - a.val := by
    dsimp [J]
    have h := Nat.div_mul_le_self (H - a.val) L
    simpa only [Nat.mul_comm] using h
  have hBL : L * B.card ≤ H := by
    rw [hBcard]
    omega
  refine ⟨hBL, ?_⟩
  rw [hBcard]
  by_cases hAH : a.val ≤ H
  · have hmod := Nat.mod_add_div (H - a.val) L
    have hmodLt := Nat.mod_lt (H - a.val) hL
    dsimp [J]
    omega
  · have hzero : H - a.val = 0 := by omega
    have hJzero : J = 0 := by
      dsimp [J]
      rw [hzero]
      simp
    rw [hJzero]
    omega

/-- In one superblock, each occurrence of a positive-length pair word
either starts internally in a valid chosen block or is among the omitted
boundary positions. The omitted cardinality is bounded by
m H / L + 2 L. Kamae (1973), Theorem 2, Section 4.1. -/
theorem joiningLift_superblock_pair_count
    {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (β : ℕ → C) (L H : ℕ) (hL : 0 < L)
    (choice : ℕ → JoiningLiftOutcome A L H) (filler : A)
    (q m : ℕ) (w : Fin (m + 1) → A × C) :
    (∑ j : Fin H,
        if joiningLiftBlockValid H L (choice q).1 j then
          (pairWordInternalCount L ((choice q).2 j)
            (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
        else 0) ≤
      ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
          wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n))
            i (m + 1) = w)).card : ℕ) : ℝ) ∧
    ((((Finset.Ico (q * H) ((q + 1) * H)).filter (fun i =>
          wordAt (fun n => (joiningLiftSequence L H hL choice filler n, β n))
            i (m + 1) = w)).card : ℕ) : ℝ) ≤
      (∑ j : Fin H,
        if joiningLiftBlockValid H L (choice q).1 j then
          (pairWordInternalCount L ((choice q).2 j)
            (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
        else 0) + (m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ) := by
  classical
  let x : ℕ → A × C :=
    fun i => (joiningLiftSequence L H hL choice filler i, β i)
  let I := Finset.Ico (q * H) ((q + 1) * H)
  let All := I.filter (fun i => wordAt x i (m + 1) = w)
  let controlled : ℝ :=
    ∑ j : Fin H,
      if joiningLiftBlockValid H L (choice q).1 j then
        (pairWordInternalCount L ((choice q).2 j)
          (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w : ℝ)
      else 0
  change controlled ≤ (All.card : ℝ) ∧
    (All.card : ℝ) ≤ controlled +
      (m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ)
  have hIcard : I.card = H := by
    dsimp [I]
    rw [Nat.card_Ico]
    have hq : (q + 1) * H = q * H + H := by ring
    omega
  by_cases hm : m < L
  · let a := (choice q).1
    let B : Finset (Fin H) :=
      Finset.univ.filter (fun j => joiningLiftBlockValid H L a j)
    let n := L + 1 - (m + 1)
    let start : Fin H → ℕ :=
      fun j => joiningLiftBlockStart q H L a j
    let T : Fin H → Finset ℕ :=
      fun j => Finset.Ico (start j) (start j + n)
    let D := B.biUnion T
    let K := D.filter (fun i => wordAt x i (m + 1) = w)
    have hn : n = L - m := by
      dsimp [n]
      omega
    have hnle : n ≤ L := by omega
    have hkL : m + 1 ≤ L := by omega
    have hStartInj : Function.Injective start := by
      intro j j' heq
      apply Fin.ext
      have hmul : j.val * L = j'.val * L := by
        dsimp [start, joiningLiftBlockStart] at heq
        omega
      exact Nat.eq_of_mul_eq_mul_right hL hmul
    have hTdisj : Set.PairwiseDisjoint (B : Set (Fin H)) T := by
      intro j hj j' hj' hne
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      have hvalid := (Finset.mem_filter.mp hj).2
      have hvalid' := (Finset.mem_filter.mp hj').2
      have hmem :=
        joiningLiftBlockStart_mem_offsetBlockStarts q H L a j hvalid
      have hmem' :=
        joiningLiftBlockStart_mem_offsetBlockStarts q H L a j' hvalid'
      have hstartNe : start j ≠ start j' :=
        fun heq => hne (hStartInj heq)
      have hsep :=
        offsetBlockStarts_separated q H L a.val hmem hmem' hstartNe
      have hiI := Finset.mem_Ico.mp hi
      have hiI' := Finset.mem_Ico.mp hi'
      have hdist : Nat.dist (start j) (start j') < L := by
        unfold Nat.dist
        omega
      exact absurd hsep (not_le.2 hdist)
    have hDcard : D.card = n * B.card := by
      calc
        D.card = ∑ j ∈ B, (T j).card := Finset.card_biUnion hTdisj
        _ = ∑ j ∈ B, n := by
          apply Finset.sum_congr rfl
          intro j _
          change (Finset.Ico (start j) (start j + n)).card = n
          rw [Nat.card_Ico]
          omega
        _ = n * B.card := by
          simp [Finset.sum_const, Nat.mul_comm]
    have hDsub : D ⊆ I := by
      intro i hi
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
      have hvalid := (Finset.mem_filter.mp hj).2
      have hinside := offsetBlockStarts_inside q H L a.val
        (joiningLiftBlockStart_mem_offsetBlockStarts q H L a j hvalid)
      have hiI := Finset.mem_Ico.mp hij
      have hstart : start j = joiningLiftBlockStart q H L a j := rfl
      show i ∈ Finset.Ico (q * H) ((q + 1) * H)
      rw [Finset.mem_Ico]
      rw [hstart] at hiI
      omega
    have hKbi :
        K = B.biUnion (fun j => (T j).filter
          (fun i => wordAt x i (m + 1) = w)) := by
      ext i
      simp only [K, D, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, hij⟩, hword⟩
        exact ⟨j, hj, ⟨hij, hword⟩⟩
      · rintro ⟨j, hj, ⟨hij, hword⟩⟩
        exact ⟨⟨j, hj, hij⟩, hword⟩
    have hTfilterDisj : Set.PairwiseDisjoint (B : Set (Fin H))
        (fun j => (T j).filter (fun i => wordAt x i (m + 1) = w)) := by
      intro j hj j' hj' hne
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (Finset.disjoint_left.mp (hTdisj hj hj' hne))
        (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi').1
    have hKcardNat :
        K.card = ∑ j ∈ B,
          pairWordInternalCount L ((choice q).2 j) (wordAt β (start j) L) w := by
      rw [hKbi, Finset.card_biUnion hTfilterDisj]
      apply Finset.sum_congr rfl
      intro j hj
      have hvalid := (Finset.mem_filter.mp hj).2
      change
        ((Finset.Ico (joiningLiftBlockStart q H L (choice q).1 j)
          (joiningLiftBlockStart q H L (choice q).1 j +
            (L + 1 - (m + 1)))).filter
          (fun i => wordAt
            (fun t => (joiningLiftSequence L H hL choice filler t, β t))
              i (m + 1) = w)).card =
          pairWordInternalCount L ((choice q).2 j)
            (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w
      exact joiningLift_slot_internal_card
        β L H hL choice filler q j hvalid w hkL
    have hKcast : (K.card : ℝ) = controlled := by
      rw [hKcardNat, Nat.cast_sum]
      change
        (∑ j ∈ B,
          (pairWordInternalCount L ((choice q).2 j)
            (wordAt β (start j) L) w : ℝ)) =
        ∑ j : Fin H,
          if joiningLiftBlockValid H L a j then
            (pairWordInternalCount L ((choice q).2 j)
              (wordAt β (start j) L) w : ℝ) else 0
      simp only [B, Finset.sum_filter]
    have hKsub : K ⊆ All := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hDsub hi'.1, hi'.2⟩
    have hAllsub : All ⊆ K ∪ (I \ D) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      by_cases hid : i ∈ D
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hid, hi'.2⟩))
      · exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_sdiff.mpr ⟨hi'.1, hid⟩))
    have hAllcard : All.card ≤ K.card + (I \ D).card :=
      (Finset.card_le_card hAllsub).trans (Finset.card_union_le K (I \ D))
    have hNbound : n * B.card ≤ H := by
      calc
        n * B.card = D.card := hDcard.symm
        _ ≤ I.card := Finset.card_le_card hDsub
        _ = H := hIcard
    have hDiff : (I \ D).card = H - n * B.card := by
      rw [Finset.card_sdiff_of_subset hDsub, hDcard, hIcard]
    have hDiffR :
        ((I \ D).card : ℝ) =
          (H : ℝ) - (n : ℝ) * (B.card : ℝ) := by
      rw [hDiff, Nat.cast_sub hNbound, Nat.cast_mul]
    have hBounds := joiningLift_valid_slots_bounds H L hL a
    have hBL : L * B.card ≤ H := hBounds.1
    have hgap : H - L * B.card < 2 * L := hBounds.2
    have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hBdiv : (B.card : ℝ) ≤ (H : ℝ) / (L : ℝ) := by
      apply (le_div_iff₀ hLreal).2
      have hc : (L : ℝ) * (B.card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast hBL
      nlinarith
    have hgapR :
        (H : ℝ) - (L : ℝ) * (B.card : ℝ) <
          2 * (L : ℝ) := by
      have hc : ((H - L * B.card : ℕ) : ℝ) =
          (H : ℝ) - (L : ℝ) * (B.card : ℝ) := by
        rw [Nat.cast_sub hBL]
        push_cast
        ring
      rw [← hc]
      exact_mod_cast hgap
    have hnm : n + m = L := by omega
    have hnmR : (n : ℝ) + (m : ℝ) = (L : ℝ) := by
      exact_mod_cast hnm
    have hCompBound :
        ((I \ D).card : ℝ) ≤
          (m : ℝ) * (H : ℝ) / (L : ℝ) + 2 * (L : ℝ) := by
      rw [hDiffR]
      have heq :
          (H : ℝ) - (n : ℝ) * (B.card : ℝ) =
          ((H : ℝ) - (L : ℝ) * (B.card : ℝ)) +
            (m : ℝ) * (B.card : ℝ) := by
        have hnR : (n : ℝ) = (L : ℝ) - (m : ℝ) := by
          linarith
        rw [hnR]
        ring
      rw [heq]
      have hmB :
          (m : ℝ) * (B.card : ℝ) ≤
            (m : ℝ) * (H : ℝ) / (L : ℝ) := by
        calc
          (m : ℝ) * (B.card : ℝ) ≤
              (m : ℝ) * ((H : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hBdiv (Nat.cast_nonneg m)
          _ = (m : ℝ) * (H : ℝ) / (L : ℝ) := by ring
      linarith
    constructor
    · calc
        controlled = (K.card : ℝ) := hKcast.symm
        _ ≤ (All.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hKsub)
    · calc
        (All.card : ℝ) ≤
            (K.card : ℝ) + ((I \ D).card : ℝ) := by
          exact_mod_cast hAllcard
        _ ≤ controlled + (m : ℝ) * (H : ℝ) / (L : ℝ) +
            2 * (L : ℝ) := by
          rw [hKcast]
          linarith
  · have hlen : L + 1 - (m + 1) = 0 := by omega
    have hzero : ∀ j : Fin H,
        pairWordInternalCount L ((choice q).2 j)
          (wordAt β (joiningLiftBlockStart q H L (choice q).1 j) L) w = 0 := by
      intro j
      have : IsEmpty (Fin (L + 1 - (m + 1))) := by rw [hlen]; infer_instance
      unfold pairWordInternalCount
      simp
    have hcontrolled : controlled = 0 := by
      dsimp [controlled]
      simp [hzero]
    have hAllle : All.card ≤ H := by
      calc
        All.card ≤ I.card := Finset.card_filter_le _ _
        _ = H := hIcard
    have hmL : L ≤ m := Nat.le_of_not_gt hm
    have hscale :
        (H : ℝ) ≤ (m : ℝ) * (H : ℝ) / (L : ℝ) := by
      have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      apply (le_div_iff₀ hLreal).2
      have hmc : (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmL
      have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      nlinarith
    constructor
    · rw [hcontrolled]
      exact Nat.cast_nonneg _
    · rw [hcontrolled]
      have hAllR : (All.card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast hAllle
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.joiningLift_superblock_pair_count
