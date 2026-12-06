module
public import Agafonov.Kamae1973.ErgodicPaintedSequence
public import Agafonov.Kamae1973.TypicalWords
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Counting short words in a painted superblock

The internal word counts of the selected good blocks control all but the
uncovered and block-boundary starts. This is the finite counting estimate
in Kamae (1973), proof of Theorem 1, §3.3.
-/

namespace Agafonov.Kamae1973

open scoped BigOperators

private theorem painted_mem_offsetBlockStarts
    (q H L a i : ℕ) :
    i ∈ offsetBlockStarts q H L a ↔
      ∃ j, j < H + 1 ∧ a + (j + 1) * L ≤ H ∧ q * H + a + j * L = i := by
  classical
  unfold offsetBlockStarts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

private theorem painted_offsetCovers_of_mem
    (q H L : ℕ) (a : Fin L) (b t : ℕ)
    (hb : b ∈ offsetBlockStarts q H L a.val) (ht : t < L) :
    offsetCovers q H L a.val (b + t) := by
  obtain ⟨j, -, hj, rfl⟩ :=
    (painted_mem_offsetBlockStarts q H L a.val b).1 hb
  refine ⟨j, hj, ?_, ?_⟩
  · omega
  · have hmul : (j + 1) * L = j * L + L := by ring
    omega

private theorem painted_offsetCoverBlockStart_eq
    (q H L : ℕ) (a : Fin L) (b t : ℕ)
    (hL : 0 < L)
    (hb : b ∈ offsetBlockStarts q H L a.val) (ht : t < L) :
    offsetCoverBlockStart q H L a.val (b + t)
      (painted_offsetCovers_of_mem q H L a b t hb ht) = b := by
  let hcover := painted_offsetCovers_of_mem q H L a b t hb ht
  let c := offsetCoverBlockStart q H L a.val (b + t) hcover
  have hcMem : c ∈ offsetBlockStarts q H L a.val :=
    offsetCoverBlockStart_mem q H L a.val (b + t) hL hcover
  have hcSpec := offsetCoverBlockStart_spec q H L a.val (b + t) hcover
  have hbi : b ≤ b + t ∧ b + t < b + L := by omega
  by_contra hne
  have hsep := offsetBlockStarts_separated q H L a.val hcMem hb hne
  have hdist : Nat.dist c b < L := by
    unfold Nat.dist
    omega
  omega

private theorem paintedBlockValue_eq_g_of_bad_cover
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (a : Fin L) (q i : ℕ)
    (hcover : offsetCovers q H L a.val i)
    (hbad :
      wordAt s (offsetCoverBlockStart q H L a.val i hcover) L ∉ G) :
    paintedBlockValue s L H G g filler a q i =
      g ⟨i - offsetCoverBlockStart q H L a.val i hcover, by
        have hs := offsetCoverBlockStart_spec q H L a.val i hcover
        omega⟩ := by
  classical
  unfold paintedBlockValue
  rw [dite_eq_left hcover, dite_eq_right hbad]

private theorem painted_index_div
    (q H i : ℕ) (_hH : 0 < H)
    (hlo : q * H ≤ i) (hhi : i < (q + 1) * H) :
    i / H = q :=
  Nat.div_eq_of_lt_le hlo hhi

private theorem painted_wordAt_subwindow
    {C : Type*} (γ : ℕ → C) (b t L k : ℕ)
    (ht : t + k ≤ L) :
    wordAt γ (b + t) k =
      fun j => wordAt γ b L ⟨t + j.val, by omega⟩ := by
  funext j
  simp [wordAt, Nat.add_assoc]

private theorem painted_word_mem_selected
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (offset : ℕ → Fin L)
    (q b : ℕ) (hL : 0 < L) (hH : 0 < H)
    (hg : g ∈ G) (hb : b ∈ offsetBlockStarts q H L (offset q).val) :
    wordAt (paintedSequence s L H G g filler offset) b L ∈ G := by
  classical
  let γ := paintedSequence s L H G g filler offset
  by_cases hgood : wordAt s b L ∈ G
  · have heq : wordAt γ b L = wordAt s b L := by
      funext j
      let i := b + j.val
      have ht : j.val < L := j.isLt
      have hcover := painted_offsetCovers_of_mem q H L (offset q) b j.val hb ht
      have hstart :=
        painted_offsetCoverBlockStart_eq q H L (offset q) b j.val hL hb ht
      have hdiv : i / H = q := by
        apply painted_index_div q H i hH
        · have hinside := offsetBlockStarts_inside q H L (offset q).val hb
          omega
        · have hinside := offsetBlockStarts_inside q H L (offset q).val hb
          omega
      have hgood' :
          wordAt s
            (offsetCoverBlockStart q H L (offset q).val i hcover) L ∈ G := by
        simpa [i, hstart] using hgood
      show paintedSequence s L H G g filler offset i = s i
      unfold paintedSequence
      rw [hdiv]
      exact paintedBlockValue_eq_source_of_good_cover
        s L H G g filler (offset q) q i hcover hgood'
    rw [heq]
    exact hgood
  · have heq : wordAt γ b L = g := by
      funext j
      let i := b + j.val
      have ht : j.val < L := j.isLt
      have hcover := painted_offsetCovers_of_mem q H L (offset q) b j.val hb ht
      have hstart :=
        painted_offsetCoverBlockStart_eq q H L (offset q) b j.val hL hb ht
      have hdiv : i / H = q := by
        apply painted_index_div q H i hH
        · have hinside := offsetBlockStarts_inside q H L (offset q).val hb
          omega
        · have hinside := offsetBlockStarts_inside q H L (offset q).val hb
          omega
      have hbad :
          wordAt s
            (offsetCoverBlockStart q H L (offset q).val i hcover) L ∉ G := by
        simpa [i, hstart] using hgood
      have hp := paintedBlockValue_eq_g_of_bad_cover
        s L H G g filler (offset q) q i hcover hbad
      show paintedSequence s L H G g filler offset i = g j
      unfold paintedSequence
      rw [hdiv, hp]
      have hidx :
          (⟨i - offsetCoverBlockStart q H L (offset q).val i hcover,
            by
              have hs := offsetCoverBlockStart_spec q H L (offset q).val i hcover
              omega⟩ : Fin L) = j := by
        apply Fin.ext
        simp [i, hstart]
      rw [hidx]
    rw [heq]
    exact hg

private theorem painted_internal_count_card
    {C : Type*} [Fintype C] [DecidableEq C]
    (γ : ℕ → C) (b L k : ℕ) (u : Fin k → C)
    (hkL : k ≤ L) :
    ((Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt γ i k = u)).card =
      internalWordCount L k (wordAt γ b L) u := by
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
    have hsub := painted_wordAt_subwindow γ b (i - b) L k ht
    have hindex : b + (i - b) = i := Nat.add_sub_of_le hI.1
    have hword : wordAt γ (b + (i - b)) k = u := by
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
    have ht' : ∀ j : Fin k, wordAt γ b L ⟨t.val + j.val, by omega⟩ = u j := by
      simpa using ht
    refine ⟨b + t.val, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, ?_⟩
      · omega
      · have hsub := painted_wordAt_subwindow γ b t.val L k (by omega)
        rw [hsub]
        funext j
        exact ht' j
    · apply Fin.ext
      simp

private theorem painted_controlled_count_eq
    {C : Type*} [Fintype C] [DecidableEq C]
    (γ : ℕ → C) (q H L k : ℕ) (a : Fin L)
    (u : Fin k → C) (hkpos : 0 < k) (hkL : k ≤ L) :
    let B := offsetBlockStarts q H L a.val
    let T := fun b =>
      (Finset.Ico b (b + (L + 1 - k))).filter
        (fun i => wordAt γ i k = u)
    (B.biUnion T).card =
      ∑ b ∈ B, internalWordCount L k (wordAt γ b L) u := by
  classical
  let B := offsetBlockStarts q H L a.val
  let T := fun b =>
    (Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt γ i k = u)
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) T := by
    intro b hb c hc hne
    apply Finset.disjoint_left.mpr
    intro i hiB hiC
    have hB := Finset.mem_Ico.mp (Finset.mem_filter.mp hiB).1
    have hC := Finset.mem_Ico.mp (Finset.mem_filter.mp hiC).1
    have hlen : L + 1 - k ≤ L := by omega
    have hdist : Nat.dist b c < L := by
      unfold Nat.dist
      omega
    have hsep := offsetBlockStarts_separated q H L a.val hb hc hne
    omega
  calc
    (B.biUnion T).card = ∑ b ∈ B, (T b).card :=
      Finset.card_biUnion hdisj
    _ = ∑ b ∈ B, internalWordCount L k (wordAt γ b L) u := by
      apply Finset.sum_congr rfl
      intro b hb
      exact painted_internal_count_card γ b L k u hkL

private theorem painted_controlled_subset
    {C : Type*} [Fintype C] [DecidableEq C]
    (γ : ℕ → C) (q H L k : ℕ) (a : Fin L)
    (u : Fin k → C) (hkpos : 0 < k) (hkL : k ≤ L) :
    let B := offsetBlockStarts q H L a.val
    let T := fun b =>
      (Finset.Ico b (b + (L + 1 - k))).filter
        (fun i => wordAt γ i k = u)
    let I := Finset.Ico (q * H) ((q + 1) * H)
    B.biUnion T ⊆ I.filter (fun i => wordAt γ i k = u) := by
  classical
  let B := offsetBlockStarts q H L a.val
  let T := fun b =>
    (Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt γ i k = u)
  let I := Finset.Ico (q * H) ((q + 1) * H)
  change B.biUnion T ⊆ I.filter (fun i => wordAt γ i k = u)
  intro i hi
  rcases Finset.mem_biUnion.mp hi with ⟨b, hb, hbi⟩
  have hinside := offsetBlockStarts_inside q H L a.val hb
  have hT := Finset.mem_filter.mp hbi
  have hI := Finset.mem_Ico.mp hT.1
  have hlen : L + 1 - k ≤ L := by omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ico.mpr ?_, hT.2⟩
  omega

private theorem painted_all_subset_controlled_or_uncontrolled
    {C : Type*} [Fintype C] [DecidableEq C]
    (γ : ℕ → C) (q H L k : ℕ) (a : Fin L)
    (u : Fin k → C) (hkpos : 0 < k) (hkL : k ≤ L) :
    let B := offsetBlockStarts q H L a.val
    let T := fun b =>
      (Finset.Ico b (b + (L + 1 - k))).filter
        (fun i => wordAt γ i k = u)
    let K := B.biUnion T
    let I := Finset.Ico (q * H) ((q + 1) * H)
    let U := uncontrolledWindowStarts q H L k a.val
    let V := I.filter (fun i => ¬ i + k ≤ (q + 1) * H)
    I.filter (fun i => wordAt γ i k = u) ⊆ K ∪ U ∪ V := by
  classical
  let B := offsetBlockStarts q H L a.val
  let T := fun b =>
    (Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt γ i k = u)
  let K := B.biUnion T
  let I := Finset.Ico (q * H) ((q + 1) * H)
  let U := uncontrolledWindowStarts q H L k a.val
  let V := I.filter (fun i => ¬ i + k ≤ (q + 1) * H)
  change I.filter (fun i => wordAt γ i k = u) ⊆ K ∪ U ∪ V
  intro i hi
  rw [Finset.mem_union, Finset.mem_union, or_assoc]
  have hi' := Finset.mem_filter.mp hi
  have hI := Finset.mem_Ico.mp hi'.1
  by_cases hfit : i + k ≤ (q + 1) * H
  · by_cases hblock :
        ∃ b, b ∈ B ∧ b ≤ i ∧ i + k ≤ b + L
    · obtain ⟨b, hb, hbi, hbk⟩ := hblock
      left
      apply Finset.mem_biUnion.mpr
      refine ⟨b, hb, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, hi'.2⟩⟩
      have hlen : L + 1 - k ≤ L := by omega
      omega
    · right
      left
      unfold U uncontrolledWindowStarts
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact ⟨hI.1, hfit, hblock⟩
  · right
    right
    exact Finset.mem_filter.mpr ⟨hi'.1, hfit⟩

private theorem painted_tail_card_le
    (q H k : ℕ) :
    ((Finset.Ico (q * H) ((q + 1) * H)).filter
      (fun i => ¬ i + k ≤ (q + 1) * H)).card ≤ k := by
  classical
  let e := (q + 1) * H
  let I := Finset.Ico (q * H) e
  let T := I.filter (fun i => ¬ i + k ≤ e)
  have hsub : T ⊆ Finset.Ico (e - k) e := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hI := Finset.mem_Ico.mp hi'.1
    have hnot := hi'.2
    simp only [Finset.mem_Ico]
    omega
  calc
    T.card ≤ (Finset.Ico (e - k) e).card := Finset.card_le_card hsub
    _ = e - (e - k) := by rw [Nat.card_Ico]
    _ ≤ k := by omega

private theorem painted_selected_union_card
    (q H L : ℕ) (a : Fin L) (_hL : 0 < L) :
    let B := offsetBlockStarts q H L a.val
    let K := B.biUnion (fun b => Finset.Ico b (b + L))
    K.card = L * B.card ∧
      K ⊆ Finset.Ico (q * H) ((q + 1) * H) := by
  classical
  let B := offsetBlockStarts q H L a.val
  let T := fun b => Finset.Ico b (b + L)
  let K := B.biUnion T
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) T := by
    intro b hb c hc hne
    apply Finset.disjoint_left.mpr
    intro i hiB hiC
    have hB := Finset.mem_Ico.mp hiB
    have hC := Finset.mem_Ico.mp hiC
    have hdist : Nat.dist b c < L := by
      unfold Nat.dist
      omega
    have hsep := offsetBlockStarts_separated q H L a.val hb hc hne
    omega
  have hcard : K.card = L * B.card := by
    calc
      K.card = ∑ b ∈ B, (T b).card := Finset.card_biUnion hdisj
      _ = ∑ b ∈ B, L := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [T, Nat.card_Ico]
      _ = L * B.card := by
        simp [Finset.sum_const, Nat.mul_comm]
  have hsub : K ⊆ Finset.Ico (q * H) ((q + 1) * H) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨b, hb, hbi⟩
    have hinside := offsetBlockStarts_inside q H L a.val hb
    have hI := Finset.mem_Ico.mp hbi
    simp only [Finset.mem_Ico]
    omega
  exact ⟨hcard, hsub⟩

private theorem painted_uncovered_gap_lt
    (q H L : ℕ) (a : Fin L) (hL : 0 < L) :
    H - L * (offsetBlockStarts q H L a.val).card < 2 * L := by
  classical
  let B := offsetBlockStarts q H L a.val
  let K := B.biUnion (fun b => Finset.Ico b (b + L))
  let I := Finset.Ico (q * H) ((q + 1) * H)
  let U := I.filter (fun i => ¬ offsetCovers q H L a.val i)
  obtain ⟨hKcard, hKsub⟩ := painted_selected_union_card q H L a hL
  have hIcard : I.card = H := by
    dsimp [I]
    rw [Nat.card_Ico]
    have heq : (q + 1) * H = q * H + H := by ring
    omega
  have hUcard : U.card = offsetUncoveredCount q H L a.val := by
    unfold U offsetUncoveredCount
    congr 1
    ext i
    simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h1, h2, h3⟩
    · rintro ⟨-, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hcomplement : I \ K ⊆ U := by
    intro i hi
    have hi' := Finset.mem_sdiff.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hi'.1, ?_⟩
    intro hcover
    let b := offsetCoverBlockStart q H L a.val i hcover
    have hb := offsetCoverBlockStart_mem q H L a.val i hL hcover
    have hs := offsetCoverBlockStart_spec q H L a.val i hcover
    apply hi'.2
    apply Finset.mem_biUnion.mpr
    exact ⟨b, hb, Finset.mem_Ico.mpr hs⟩
  have hgap :
      (I \ K).card = H - L * B.card := by
    rw [Finset.card_sdiff_of_subset hKsub, hKcard, hIcard]
  calc
    H - L * B.card = (I \ K).card := hgap.symm
    _ ≤ U.card := Finset.card_le_card hcomplement
    _ = offsetUncoveredCount q H L a.val := hUcard
    _ < 2 * L := offsetUncoveredCount_lt q H L a.val hL a.isLt

private theorem painted_block_law_le_one
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) (k : ℕ) (u : Fin k → C) :
    μ.law k u ≤ 1 := by
  classical
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin k → C)))
    (f := fun v => μ.law k v)
    (fun v _ => μ.nonneg k v) (Finset.mem_univ u)
  rw [μ.normalized k] at hsingle
  exact hsingle

private theorem painted_eta_pos
    {C : Type*} [Fintype C]
    (μ : BlockFamily C) (L r : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (η : ℝ)
    (hg : g ∈ G)
    (hG : ∀ v ∈ G, ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < η) :
    0 < η := by
  have hfreq : internalWordFrequency L 0 g default = 1 := by
    simp [internalWordFrequency, internalWordCount, Nat.cast_add_one_ne_zero]
  have hmass : μ.law 0 (default : Fin 0 → C) = 1 := by
    have hnorm := μ.normalized 0
    rw [Fintype.sum_unique] at hnorm
    exact hnorm
  have h := hG g hg 0 (Nat.zero_le r) (default : Fin 0 → C)
  rw [hfreq, hmass] at h
  simpa using h

/-- The number of occurrences of a short word in a painted superblock is
controlled by the typical internal counts of its selected blocks, together
with the uncovered and boundary starts
(Kamae 1973, proof of Theorem 1, §3.3). -/
theorem painted_superblock_count_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (offset : ℕ → Fin L) (η : ℝ) (r : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hrL : r ≤ L) (hg : g ∈ G)
    (hG : ∀ v ∈ G, ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < η)
    (k : ℕ) (hk : k ≤ r) (u : Fin k → C) (q : ℕ) :
    |(((Finset.Ico (q * H) ((q + 1) * H)).filter
        (fun i => wordAt (paintedSequence s L H G g filler offset) i k = u)).card : ℝ) -
      (H : ℝ) * μ.law k u| ≤
      η * H + 2 * (k : ℝ) * H / L + 4 * L + k := by
  classical
  let γ := paintedSequence s L H G g filler offset
  let a := offset q
  let B := offsetBlockStarts q H L a.val
  let T := fun b =>
    (Finset.Ico b (b + (L + 1 - k))).filter
      (fun i => wordAt γ i k = u)
  let K := B.biUnion T
  let I := Finset.Ico (q * H) ((q + 1) * H)
  let All := I.filter (fun i => wordAt γ i k = u)
  let U := uncontrolledWindowStarts q H L k a.val
  let V := I.filter (fun i => ¬ i + k ≤ (q + 1) * H)
  by_cases hk0 : k = 0
  · subst k
    have hIcard : I.card = H := by
      dsimp [I]
      rw [Nat.card_Ico]
      have heq : (q + 1) * H = q * H + H := by ring
      omega
    have hAll : All = I := by
      ext i
      simp only [All, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact Subsingleton.elim _ _
    have hmass : μ.law 0 u = 1 := by
      have hnorm := μ.normalized 0
      rw [Fintype.sum_unique] at hnorm
      have hu : u = default := Subsingleton.elim _ _
      simpa [hu] using hnorm
    have heta : 0 < η := painted_eta_pos μ L r G g η hg hG
    simp only [Nat.cast_zero]
    change |(All.card : ℝ) - (H : ℝ) * μ.law 0 u| ≤
      η * (H : ℝ) + 2 * (0 : ℝ) * (H : ℝ) / (L : ℝ) +
        4 * (L : ℝ) + (0 : ℝ)
    rw [hAll, hIcard, hmass, mul_one, sub_self, abs_zero]
    positivity
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkL : k ≤ L := le_trans hk hrL
    have heta : 0 < η := painted_eta_pos μ L r G g η hg hG
    have hBcard := (painted_selected_union_card q H L a hL).1
    have hBsub := (painted_selected_union_card q H L a hL).2
    have hBL : L * B.card ≤ H := by
      have hIcard : I.card = H := by
        dsimp [I]
        rw [Nat.card_Ico]
        have heq : (q + 1) * H = q * H + H := by ring
        omega
      calc
        L * B.card = (B.biUnion (fun b => Finset.Ico b (b + L))).card := hBcard.symm
        _ ≤ I.card := Finset.card_le_card hBsub
        _ = H := hIcard
    have hgap : H - L * B.card < 2 * L :=
      painted_uncovered_gap_lt q H L a hL
    have hBReal : (B.card : ℝ) * (L : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using hBL)
    have hLreal : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hHreal : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hBdiv : (B.card : ℝ) ≤ (H : ℝ) / (L : ℝ) := by
      apply (le_div_iff₀ hLreal).2
      nlinarith [hBReal]
    have hUncontrolled :
        U.card ≤ offsetUncoveredCount q H L a.val +
          (k - 1) * B.card :=
      uncontrolledWindowStarts_card_le q H L k a.val hL hkL
    have hTail : V.card ≤ k := by
      exact painted_tail_card_le q H k
    have hKsubset : K ⊆ All := by
      exact painted_controlled_subset γ q H L k a u hkpos hkL
    have hAllsubset : All ⊆ K ∪ U ∪ V := by
      exact painted_all_subset_controlled_or_uncontrolled
        γ q H L k a u hkpos hkL
    have hAllcard :
        All.card ≤ K.card + U.card + V.card := by
      calc
        All.card ≤ (K ∪ U ∪ V).card := Finset.card_le_card hAllsubset
        _ ≤ (K ∪ U).card + V.card := Finset.card_union_le _ _
        _ ≤ K.card + U.card + V.card :=
          Nat.add_le_add_right (Finset.card_union_le K U) _
    have hKle : K.card ≤ All.card := Finset.card_le_card hKsubset
    have hBoundaryNonneg :
        0 ≤ (All.card : ℝ) - (K.card : ℝ) := by
      exact sub_nonneg.mpr (Nat.cast_le.mpr hKle)
    have hUncoveredReal :
        (offsetUncoveredCount q H L a.val : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (offsetUncoveredCount_lt q H L a.val hL a.isLt))
    have hUncontrolledReal :
        (U.card : ℝ) ≤
          2 * (L : ℝ) + ((k - 1 : ℕ) : ℝ) * (B.card : ℝ) := by
      calc
        (U.card : ℝ) ≤
            (offsetUncoveredCount q H L a.val : ℝ) +
              (((k - 1) * B.card : ℕ) : ℝ) := by
                exact_mod_cast hUncontrolled
        _ ≤ 2 * (L : ℝ) + ((k - 1 : ℕ) : ℝ) * (B.card : ℝ) := by
          push_cast
          nlinarith [hUncoveredReal]
    have hTailReal : (V.card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hTail
    have hBoundary :
        |(All.card : ℝ) - (K.card : ℝ)| ≤
          2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) + k := by
      have hAllReal :
          (All.card : ℝ) ≤
            (K.card : ℝ) + (U.card : ℝ) + (V.card : ℝ) := by
        exact_mod_cast hAllcard
      have hkm : ((k - 1 : ℕ) : ℝ) * (B.card : ℝ) ≤
          (k : ℝ) * (H : ℝ) / (L : ℝ) := by
        have hkminus : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (Nat.sub_le k 1)
        calc
          ((k - 1 : ℕ) : ℝ) * (B.card : ℝ) ≤
              (k : ℝ) * (B.card : ℝ) :=
            mul_le_mul_of_nonneg_right hkminus (Nat.cast_nonneg _)
          _ ≤ (k : ℝ) * ((H : ℝ) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hBdiv (Nat.cast_nonneg _)
          _ = (k : ℝ) * (H : ℝ) / (L : ℝ) := by ring
      have hsub :
          (All.card : ℝ) - (K.card : ℝ) ≤
            (U.card : ℝ) + (V.card : ℝ) := by
        linarith
      calc
        |(All.card : ℝ) - (K.card : ℝ)| =
            (All.card : ℝ) - (K.card : ℝ) := abs_of_nonneg hBoundaryNonneg
        _ ≤ (U.card : ℝ) + (V.card : ℝ) := hsub
        _ ≤ 2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) + k := by
          linarith
    have hKcount := painted_controlled_count_eq γ q H L k a u hkpos hkL
    have hKcast :
        (K.card : ℝ) =
          ∑ b ∈ B, (internalWordCount L k (wordAt γ b L) u : ℝ) := by
      rw [hKcount, Nat.cast_sum]
    let n := L + 1 - k
    have hnpos : 0 < n := by dsimp [n]; omega
    have hnle : n ≤ L := by dsimp [n]; omega
    have hnadd : n + (k - 1) = L := by dsimp [n]; omega
    have hnaddReal : (n : ℝ) + ((k - 1 : ℕ) : ℝ) = (L : ℝ) := by
      exact_mod_cast hnadd
    have hmeanCount :
        |(K.card : ℝ) - (B.card : ℝ) * (n : ℝ) * μ.law k u| ≤
          η * (H : ℝ) := by
      rw [hKcast]
      have hsumId :
          (∑ b ∈ B, (internalWordCount L k (wordAt γ b L) u : ℝ)) -
            (B.card : ℝ) * (n : ℝ) * μ.law k u =
          ∑ b ∈ B,
            ((internalWordCount L k (wordAt γ b L) u : ℝ) -
              (n : ℝ) * μ.law k u) := by
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hsumId]
      calc
        |∑ b ∈ B,
            ((internalWordCount L k (wordAt γ b L) u : ℝ) -
              (n : ℝ) * μ.law k u)| ≤
            ∑ b ∈ B,
              |(internalWordCount L k (wordAt γ b L) u : ℝ) -
                (n : ℝ) * μ.law k u| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B, η * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro b hb
          have hgood := painted_word_mem_selected
            s L H G g filler offset q b hL hH hg hb
          have hfreq := hG (wordAt γ b L) hgood k hk u
          have hfreq' :
              |(internalWordCount L k (wordAt γ b L) u : ℝ) /
                  (n : ℝ) - μ.law k u| < η := by
            simpa [internalWordFrequency, n] using hfreq
          have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
          have hmul :
              ((internalWordCount L k (wordAt γ b L) u : ℝ) /
                (n : ℝ) - μ.law k u) * (n : ℝ) =
                (internalWordCount L k (wordAt γ b L) u : ℝ) -
                  (n : ℝ) * μ.law k u := by
            field_simp
          calc
            |(internalWordCount L k (wordAt γ b L) u : ℝ) -
                (n : ℝ) * μ.law k u| =
                |((internalWordCount L k (wordAt γ b L) u : ℝ) /
                  (n : ℝ) - μ.law k u) * (n : ℝ)| := by rw [← hmul]
            _ = |(internalWordCount L k (wordAt γ b L) u : ℝ) /
                  (n : ℝ) - μ.law k u| * (n : ℝ) := by
                rw [abs_mul, abs_of_pos hnreal]
            _ ≤ η * (n : ℝ) := by
                exact le_of_lt (mul_lt_mul_of_pos_right hfreq' hnreal)
        _ = (B.card : ℝ) * (η * (n : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = η * ((B.card : ℝ) * (n : ℝ)) := by ring
        _ ≤ η * (H : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt heta)
          have hnreal : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnle
          calc
            (B.card : ℝ) * (n : ℝ) ≤ (B.card : ℝ) * (L : ℝ) :=
              mul_le_mul_of_nonneg_left hnreal (Nat.cast_nonneg _)
            _ ≤ (H : ℝ) := hBReal
    have hgapNat : H - B.card * L < 2 * L := by
      simpa [Nat.mul_comm] using hgap
    have hgapReal :
        (H : ℝ) - (B.card : ℝ) * (L : ℝ) < 2 * (L : ℝ) := by
      have hsub : B.card * L ≤ H := by simpa [Nat.mul_comm] using hBL
      have hcast :
          ((H - B.card * L : ℕ) : ℝ) =
            (H : ℝ) - (B.card : ℝ) * (L : ℝ) := by
        rw [Nat.cast_sub hsub]
        simp
      rw [← hcast]
      exact_mod_cast hgapNat
    have hgapEq :
        (H : ℝ) - (B.card : ℝ) * (n : ℝ) =
          ((H : ℝ) - (B.card : ℝ) * (L : ℝ)) +
            (B.card : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hnreal :
          (n : ℝ) = (L : ℝ) - ((k - 1 : ℕ) : ℝ) := by
        linarith [hnaddReal]
      rw [hnreal]
      ring
    have hgapNonneg :
        0 ≤ (H : ℝ) - (B.card : ℝ) * (n : ℝ) := by
      have hnreal : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnle
      have hmn : (B.card : ℝ) * (n : ℝ) ≤ (H : ℝ) :=
        (mul_le_mul_of_nonneg_left hnreal (Nat.cast_nonneg _)).trans hBReal
      linarith
    have hkm : (B.card : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
        (k : ℝ) * (H : ℝ) / (L : ℝ) := by
      have hkminus : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Nat.sub_le k 1)
      calc
        (B.card : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
            (B.card : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hkminus (Nat.cast_nonneg _)
        _ = (k : ℝ) * (B.card : ℝ) := by ring
        _ ≤ (k : ℝ) * ((H : ℝ) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hBdiv (Nat.cast_nonneg _)
        _ = (k : ℝ) * (H : ℝ) / (L : ℝ) := by ring
    have hscale :
        |(B.card : ℝ) * (n : ℝ) * μ.law k u -
          (H : ℝ) * μ.law k u| ≤
          2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) := by
      have hμnonneg := μ.nonneg k u
      have hμle := painted_block_law_le_one μ k u
      have hmn : (B.card : ℝ) * (n : ℝ) ≤ (H : ℝ) := by
        have hnreal : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hnle
        exact (mul_le_mul_of_nonneg_left hnreal (Nat.cast_nonneg _)).trans hBReal
      have hprod :
          (B.card : ℝ) * (n : ℝ) * μ.law k u ≤
            (H : ℝ) * μ.law k u :=
        mul_le_mul_of_nonneg_right hmn hμnonneg
      have hgapBound :
          (H : ℝ) - (B.card : ℝ) * (n : ℝ) ≤
            2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) := by
        rw [hgapEq]
        linarith [hgapReal, hkm]
      have hgapNonneg' :
          0 ≤ (H : ℝ) - (B.card : ℝ) * (n : ℝ) := hgapNonneg
      rw [abs_of_nonpos (sub_nonpos.mpr hprod)]
      calc
        -((B.card : ℝ) * (n : ℝ) * μ.law k u -
            (H : ℝ) * μ.law k u) =
            (H : ℝ) * μ.law k u -
              (B.card : ℝ) * (n : ℝ) * μ.law k u := by ring
        _ = ((H : ℝ) - (B.card : ℝ) * (n : ℝ)) * μ.law k u := by ring
        _ ≤ (H : ℝ) - (B.card : ℝ) * (n : ℝ) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hμle hgapNonneg'
        _ ≤ 2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) :=
          hgapBound
    have htri :
        |(All.card : ℝ) - (H : ℝ) * μ.law k u| ≤
          |(All.card : ℝ) - (K.card : ℝ)| +
            |(K.card : ℝ) - (B.card : ℝ) * (n : ℝ) * μ.law k u| +
            |(B.card : ℝ) * (n : ℝ) * μ.law k u -
              (H : ℝ) * μ.law k u| := by
      calc
        |(All.card : ℝ) - (H : ℝ) * μ.law k u| =
          |((All.card : ℝ) - (K.card : ℝ)) +
            ((K.card : ℝ) - (B.card : ℝ) * (n : ℝ) * μ.law k u) +
            ((B.card : ℝ) * (n : ℝ) * μ.law k u -
              (H : ℝ) * μ.law k u)| := by congr 1; ring
        _ ≤
          |(All.card : ℝ) - (K.card : ℝ)| +
            |(K.card : ℝ) - (B.card : ℝ) * (n : ℝ) * μ.law k u| +
            |(B.card : ℝ) * (n : ℝ) * μ.law k u -
              (H : ℝ) * μ.law k u| := by
          exact abs_add_three _ _ _
    calc
      |(All.card : ℝ) - (H : ℝ) * μ.law k u| ≤
          |(All.card : ℝ) - (K.card : ℝ)| +
            |(K.card : ℝ) - (B.card : ℝ) * (n : ℝ) * μ.law k u| +
            |(B.card : ℝ) * (n : ℝ) * μ.law k u -
              (H : ℝ) * μ.law k u| := htri
      _ ≤
          (2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ) + k) +
            η * (H : ℝ) +
            (2 * (L : ℝ) + (k : ℝ) * (H : ℝ) / (L : ℝ)) := by
        gcongr
      _ = η * (H : ℝ) + 2 * (k : ℝ) * (H : ℝ) / (L : ℝ) +
          4 * (L : ℝ) + (k : ℝ) := by ring

end Agafonov.Kamae1973
