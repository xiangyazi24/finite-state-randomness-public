module
public import Agafonov.Kamae1973.ErgodicBlockPainting
public import Agafonov.Kamae1973.SpliceDefinitions
public import Agafonov.Kamae1973.FiniteVectorBalance
public import Mathlib.Order.LiminfLimsup
@[expose] public section

/-!
# Painted sequences for the fixed-accuracy ergodic approximation

The finite part of the construction in Kamae (1973), proof of Theorem 1
(§§3.1–3.3 of the proof plan): the painted sequence, which copies the source
on good selected blocks and writes a fixed good word on bad ones, the
per-superblock counts of disagreements and of uncontrolled window starts,
and the balanced choice of offsets. The asymptotic estimates and the
fixed-accuracy theorem are in `ErgodicApproximation`.
-/

namespace Agafonov.Kamae1973

open Filter Topology
open scoped BigOperators

noncomputable def offsetCoverBlockStart
    (q H L a i : ℕ) (h : offsetCovers q H L a i) : ℕ :=
  q * H + a + Classical.choose h * L

theorem offsetCoverBlockStart_spec
    (q H L a i : ℕ) (h : offsetCovers q H L a i) :
    offsetCoverBlockStart q H L a i h ≤ i ∧
      i < offsetCoverBlockStart q H L a i h + L := by
  dsimp [offsetCoverBlockStart]
  have hs := Classical.choose_spec h
  constructor
  · exact hs.2.1
  · calc
      i < q * H + a + (Classical.choose h + 1) * L := hs.2.2
      _ = q * H + a + Classical.choose h * L + L := by ring

theorem offsetCoverBlockStart_mem
    (q H L a i : ℕ) (hL : 0 < L)
    (h : offsetCovers q H L a i) :
    offsetCoverBlockStart q H L a i h ∈ offsetBlockStarts q H L a := by
  classical
  let j := Classical.choose h
  have hs := Classical.choose_spec h
  have hmul : j + 1 ≤ (j + 1) * L := by
    calc
      j + 1 = (j + 1) * 1 := by omega
      _ ≤ (j + 1) * L :=
        Nat.mul_le_mul_left (j + 1) (Nat.succ_le_of_lt hL)
  have hbound : a + (j + 1) * L ≤ H := hs.1
  have hprod : (j + 1) * L ≤ H := by omega
  have hjle : j + 1 ≤ H := le_trans hmul hprod
  have hj : j < H + 1 := by omega
  change q * H + a + j * L ∈ offsetBlockStarts q H L a
  unfold offsetBlockStarts
  apply Finset.mem_image.mpr
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, rfl⟩
  exact hs.1

/-- Paint a single superblock: retain a source block when it is good, replace
a bad selected block by the fixed good word, and use the filler off selected
blocks. Kamae (1973), proof of Theorem 1, §3.3. -/
noncomputable def paintedBlockValue
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (a : Fin L) (q i : ℕ) : C := by
  classical
  exact if hcover : offsetCovers q H L a.val i then
    if hgood : wordAt s (offsetCoverBlockStart q H L a.val i hcover) L ∈ G then
      s i
    else
      g ⟨i - offsetCoverBlockStart q H L a.val i hcover, by
        have hs := offsetCoverBlockStart_spec q H L a.val i hcover
        omega⟩
  else
    filler

/-- The sequence obtained by painting each superblock with its chosen
offset. Selected good blocks are copied, selected bad blocks are replaced
by g, and uncovered coordinates receive the filler. Kamae (1973),
proof of Theorem 1, §3.3. -/
noncomputable def paintedSequence
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (offset : ℕ → Fin L) : ℕ → C :=
  fun i => paintedBlockValue s L H G g filler (offset (i / H)) (i / H) i

theorem paintedBlockValue_eq_source_of_good_cover
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (a : Fin L) (q i : ℕ)
    (hcover : offsetCovers q H L a.val i)
    (hgood :
      wordAt s (offsetCoverBlockStart q H L a.val i hcover) L ∈ G) :
    paintedBlockValue s L H G g filler a q i = s i := by
  classical
  simp [paintedBlockValue, hcover, hgood]

theorem paintedBlockValue_eq_filler_of_uncovered
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (a : Fin L) (q i : ℕ)
    (hcover : ¬ offsetCovers q H L a.val i) :
    paintedBlockValue s L H G g filler a q i = filler := by
  classical
  simp [paintedBlockValue, hcover]

noncomputable def badOffsetBlocks
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (a : Fin L) : Finset ℕ :=
  (offsetBlockStarts q H L a.val).filter (fun b => wordAt s b L ∉ G)

noncomputable def badOffsetCoordinates
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (a : Fin L) : Finset ℕ :=
  (badOffsetBlocks s L H G q a).biUnion
    (fun b => Finset.Ico b (b + L))

noncomputable def paintedDisagreementStarts
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (q : ℕ) (a : Fin L) : Finset ℕ :=
  (Finset.range ((q + 1) * H)).filter fun i =>
    q * H ≤ i ∧ i < (q + 1) * H ∧
      s i ≠ paintedBlockValue s L H G g filler a q i

/-- In one superblock, disagreements are confined to uncovered coordinates
and coordinates belonging to selected bad blocks. -/
theorem paintedDisagreementStarts_card_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (q : ℕ) (a : Fin L)
    (hL : 0 < L) :
    (paintedDisagreementStarts s L H G g filler q a).card ≤
      offsetUncoveredCount q H L a.val +
        L * (badOffsetBlocks s L H G q a).card := by
  classical
  let U : Finset ℕ :=
    (Finset.range ((q + 1) * H)).filter fun i =>
      q * H ≤ i ∧ i < (q + 1) * H ∧
        ¬ offsetCovers q H L a.val i
  let B := badOffsetBlocks s L H G q a
  let V := badOffsetCoordinates s L H G q a
  have hsubset :
      paintedDisagreementStarts s L H G g filler q a ⊆ U ∪ V := by
    intro i hi
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t < (q + 1) * H ∧
        s t ≠ paintedBlockValue s L H G g filler a q t) at hi
    rcases Finset.mem_filter.mp hi with ⟨hiRange, ⟨hiLo, hiHi, hdis⟩⟩
    rw [Finset.mem_union]
    by_cases hcover : offsetCovers q H L a.val i
    · let b := offsetCoverBlockStart q H L a.val i hcover
      have hbmem : b ∈ offsetBlockStarts q H L a.val :=
        offsetCoverBlockStart_mem q H L a.val i hL hcover
      have hspec := offsetCoverBlockStart_spec q H L a.val i hcover
      by_cases hgood : wordAt s b L ∈ G
      · have heq :
            paintedBlockValue s L H G g filler a q i = s i := by
          exact paintedBlockValue_eq_source_of_good_cover
            s L H G g filler a q i hcover hgood
        exact False.elim (hdis heq.symm)
      · right
        change i ∈ B.biUnion (fun b => Finset.Ico b (b + L))
        apply Finset.mem_biUnion.mpr
        refine ⟨b, Finset.mem_filter.mpr ⟨hbmem, hgood⟩, ?_⟩
        exact Finset.mem_Ico.mpr hspec
    · left
      exact Finset.mem_filter.mpr
        ⟨hiRange, ⟨hiLo, hiHi, hcover⟩⟩
  have hU : U.card = offsetUncoveredCount q H L a.val := by
    unfold U offsetUncoveredCount
    rfl
  have hV : V.card ≤ L * B.card := by
    change (B.biUnion (fun b => Finset.Ico b (b + L))).card ≤ L * B.card
    calc
      (B.biUnion (fun b => Finset.Ico b (b + L))).card ≤
          ∑ b ∈ B, (Finset.Ico b (b + L)).card :=
        Finset.card_biUnion_le
      _ = ∑ b ∈ B, L := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Nat.card_Ico]
        omega
      _ = L * B.card := by
        simp [Finset.sum_const, Nat.mul_comm]
  calc
    (paintedDisagreementStarts s L H G g filler q a).card ≤
        (U ∪ V).card :=
      Finset.card_le_card hsubset
    _ ≤ U.card + V.card := Finset.card_union_le U V
    _ ≤ offsetUncoveredCount q H L a.val + L * B.card := by
      rw [hU]
      exact Nat.add_le_add_left hV U.card

noncomputable def uncontrolledWindowStarts
    (q H L k a : ℕ) : Finset ℕ :=
  (Finset.range ((q + 1) * H)).filter fun i =>
    q * H ≤ i ∧ i + k ≤ (q + 1) * H ∧
      ¬ ∃ b, b ∈ offsetBlockStarts q H L a ∧
        b ≤ i ∧ i + k ≤ b + L

/-- A window start not controlled by a selected block is either uncovered
or lies among the final k-1 positions of a selected block. -/
theorem uncontrolledWindowStarts_card_le
    (q H L k a : ℕ) (hL : 0 < L) (hkL : k ≤ L) :
    (uncontrolledWindowStarts q H L k a).card ≤
      offsetUncoveredCount q H L a +
        (k - 1) * (offsetBlockStarts q H L a).card := by
  classical
  let U : Finset ℕ :=
    (Finset.range ((q + 1) * H)).filter fun i =>
      q * H ≤ i ∧ i < (q + 1) * H ∧
        ¬ offsetCovers q H L a i
  let B := offsetBlockStarts q H L a
  let T : ℕ → Finset ℕ :=
    fun b => Finset.Ico (b + L - (k - 1)) (b + L)
  let V := B.biUnion T
  have hsubset : uncontrolledWindowStarts q H L k a ⊆ U ∪ V := by
    intro i hi
    change i ∈ (Finset.range ((q + 1) * H)).filter
      (fun t => q * H ≤ t ∧ t + k ≤ (q + 1) * H ∧
        ¬ ∃ b, b ∈ B ∧ b ≤ t ∧ t + k ≤ b + L) at hi
    rcases Finset.mem_filter.mp hi with ⟨hiRange, ⟨hiLo, hiEnd, hunc⟩⟩
    rw [Finset.mem_union]
    by_cases hcover : offsetCovers q H L a i
    · let b := offsetCoverBlockStart q H L a i hcover
      have hbmem : b ∈ B :=
        offsetCoverBlockStart_mem q H L a i hL hcover
      have hspec := offsetCoverBlockStart_spec q H L a i hcover
      have hnot : ¬ (b ≤ i ∧ i + k ≤ b + L) := by
        intro h
        exact hunc ⟨b, hbmem, h.1, h.2⟩
      have hcross : b + L < i + k := by omega
      right
      change i ∈ B.biUnion T
      apply Finset.mem_biUnion.mpr
      refine ⟨b, hbmem, ?_⟩
      change i ∈ Finset.Ico (b + L - (k - 1)) (b + L)
      exact Finset.mem_Ico.mpr (by omega)
    · left
      exact Finset.mem_filter.mpr
        ⟨hiRange, ⟨hiLo, Finset.mem_range.mp hiRange, hcover⟩⟩
  have hU : U.card = offsetUncoveredCount q H L a := by
    unfold U offsetUncoveredCount
    rfl
  have hT : ∀ b, (T b).card ≤ k - 1 := by
    intro b
    dsimp [T]
    rw [Nat.card_Ico]
    omega
  have hV : V.card ≤ (k - 1) * B.card := by
    change (B.biUnion T).card ≤ (k - 1) * B.card
    calc
      (B.biUnion T).card ≤ ∑ b ∈ B, (T b).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ b ∈ B, (k - 1) :=
        Finset.sum_le_sum (fun b hb => hT b)
      _ = (k - 1) * B.card := by
        simp [Finset.sum_const, Nat.mul_comm]
  calc
    (uncontrolledWindowStarts q H L k a).card ≤ (U ∪ V).card :=
      Finset.card_le_card hsubset
    _ ≤ U.card + V.card := Finset.card_union_le U V
    _ ≤ offsetUncoveredCount q H L a + (k - 1) * B.card := by
      rw [hU]
      exact Nat.add_le_add_left hV U.card

noncomputable def offsetVolumeVector
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (a : Fin L) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => offsetBadBlockVolume s L G q H a.val)

theorem offsetBadBlockVolume_nonneg
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L : ℕ) (G : Finset (Fin L → C))
    (q H a : ℕ) :
    0 ≤ offsetBadBlockVolume s L G q H a := by
  unfold offsetBadBlockVolume
  positivity

theorem offsetBadBlockVolume_le
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (a : Fin L) :
    offsetBadBlockVolume s L G q H a.val ≤
      (L : ℝ) * (H + 1 : ℝ) := by
  have hcard :
      ((offsetBlockStarts q H L a.val).filter
        (fun b => wordAt s b L ∉ G)).card ≤ H + 1 := by
    calc
      ((offsetBlockStarts q H L a.val).filter
        (fun b => wordAt s b L ∉ G)).card ≤
          (offsetBlockStarts q H L a.val).card :=
        Finset.card_le_card
          (Finset.filter_subset
            (fun b => wordAt s b L ∉ G) (offsetBlockStarts q H L a.val))
      _ ≤ H + 1 := by
        unfold offsetBlockStarts
        calc
          (((Finset.range (H + 1)).filter
            (fun j => a.val + (j + 1) * L ≤ H)).image
              (fun j => q * H + a.val + j * L)).card ≤
              ((Finset.range (H + 1)).filter
                (fun j => a.val + (j + 1) * L ≤ H)).card :=
            Finset.card_image_le
          _ ≤ (Finset.range (H + 1)).card :=
            Finset.card_le_card
              (Finset.filter_subset
                (fun j => a.val + (j + 1) * L ≤ H)
                (Finset.range (H + 1)))
          _ = H + 1 := by simp
  have hcardReal :
      ((((offsetBlockStarts q H L a.val).filter
        (fun b => wordAt s b L ∉ G)).card : ℕ) : ℝ) ≤
        (H + 1 : ℝ) := by
    exact_mod_cast hcard
  unfold offsetBadBlockVolume
  exact mul_le_mul_of_nonneg_left hcardReal (Nat.cast_nonneg L)

theorem offsetVolumeVector_norm_eq
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (a : Fin L) :
    ‖offsetVolumeVector s L H G q a‖ =
      offsetBadBlockVolume s L G q H a.val := by
  rw [EuclideanSpace.norm_eq]
  have hnonneg := offsetBadBlockVolume_nonneg s L G q H a.val
  simp [offsetVolumeVector, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact Real.sqrt_sq hnonneg

noncomputable def uniformOffsetWeight (L : ℕ) (_a : Fin L) : ℝ :=
  1 / (L : ℝ)

theorem uniformOffsetWeight_sum (L : ℕ) (hL : 0 < L) :
    (∑ a : Fin L, uniformOffsetWeight L a) = 1 := by
  calc
    (∑ a : Fin L, uniformOffsetWeight L a) =
        (∑ a : Fin L, (1 : ℝ)) * (L : ℝ)⁻¹ := by
          simp only [uniformOffsetWeight, div_eq_mul_inv]
          rw [← Finset.sum_mul]
    _ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul,
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)]

theorem offsetVolumeVector_weightedMean_eq_badStarts
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (hL : 0 < L) :
    weightedMean (uniformOffsetWeight L)
        (offsetVolumeVector s L H G q) =
      WithLp.toLp 2
        (fun _ : Fin 1 => ((badAdmissibleStarts s L G q H).card : ℝ)) := by
  classical
  have hsum :
      (∑ a : Fin L, uniformOffsetWeight L a *
        offsetBadBlockVolume s L G q H a.val) =
        (badAdmissibleStarts s L G q H).card := by
    calc
      (∑ a : Fin L, uniformOffsetWeight L a *
          offsetBadBlockVolume s L G q H a.val) =
        (1 / (L : ℝ)) *
          (∑ a : Fin L, offsetBadBlockVolume s L G q H a.val) := by
            simp only [uniformOffsetWeight]
            rw [Finset.mul_sum]
      _ = (∑ a : Fin L, offsetBadBlockVolume s L G q H a.val) /
            (L : ℝ) := by
              rw [div_eq_mul_inv]
              ring
      _ = (badAdmissibleStarts s L G q H).card :=
        offsetBadBlockVolume_mean s L G q H hL
  ext j
  have hj : j = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
  subst j
  simp [weightedMean, offsetVolumeVector, hsum]

/-- Uniformly averaging the offset cost gives the number of bad admissible
starts. This is the exact finite expectation identity of Kamae (1973),
proof of Theorem 1, §3.3. -/
theorem offsetVolume_average_identity
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (q : ℕ) (hL : 0 < L) :
    (∑ a : Fin L, offsetBadBlockVolume s L G q H a.val) /
        (L : ℝ) =
      (badAdmissibleStarts s L G q H).card :=
  offsetBadBlockVolume_mean s L G q H hL

/-- There is a choice of one offset per superblock whose cumulative bad-block
volume differs from its uniform expected volume by at most a square-root
prefix error. This is the finite balancing step in Kamae (1973),
proof of Theorem 1, §§3.2–3.3. -/
theorem exists_balanced_offset_choice
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (hL : 0 < L) :
    ∃ choice : ℕ → Fin L,
      ∀ Q : ℕ,
        ‖∑ q ∈ Finset.range Q,
          (offsetVolumeVector s L H G q (choice q) -
            weightedMean (uniformOffsetWeight L)
              (offsetVolumeVector s L H G q))‖ ≤
          2 * ((L : ℝ) * (H + 1 : ℝ)) * Real.sqrt (Q : ℝ) := by
  classical
  let p : ∀ q : ℕ, Fin L → ℝ :=
    fun _ a => uniformOffsetWeight L a
  let X : ∀ q : ℕ, Fin L → EuclideanSpace ℝ (Fin 1) :=
    fun q a => offsetVolumeVector s L H G q a
  let R : ℝ := (L : ℝ) * (H + 1 : ℝ)
  have hp : ∀ q a, 0 ≤ p q a := by
    intro q a
    dsimp [p, uniformOffsetWeight]
    exact div_nonneg zero_le_one (Nat.cast_nonneg L)
  have hpone : ∀ q, ∑ a : Fin L, p q a = 1 := by
    intro q
    exact uniformOffsetWeight_sum L hL
  have hbound : ∀ q a, ‖X q a‖ ≤ R := by
    intro q a
    dsimp [X, R]
    rw [offsetVolumeVector_norm_eq]
    exact offsetBadBlockVolume_le s L H G q a
  obtain ⟨choice, hchoice⟩ :=
    exists_prefix_balanced_choices (d := 1) (Ω := fun _ : ℕ => Fin L)
      p hp hpone X R hbound
  refine ⟨choice, ?_⟩
  intro Q
  change ‖∑ q ∈ Finset.range Q,
      (X q (choice q) - weightedMean (p q) (X q))‖ ≤
    2 * R * Real.sqrt (Q : ℝ)
  exact hchoice Q

end Agafonov.Kamae1973

