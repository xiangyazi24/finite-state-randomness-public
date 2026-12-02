import Agafonov.Kamae1973.TypicalWords
import Agafonov.Kamae1973.FiniteVectorBalance
import Mathlib.Data.Nat.Dist

/-!
# Finite offset tiling and bad-block counting

A superblock `[q H, (q + 1) H)` is tiled, for each offset `a < L`, by the
disjoint length-`L` blocks starting at `q H + a + j L`. Every length-`L`
window inside the superblock starts a block of exactly one offset class,
fewer than `2 L` coordinates of the superblock are left uncovered by each
class, and averaging the bad-block volume over the offsets recovers the
number of bad admissible starts. This is the finite geometry of
Kamae (1973), proof of Theorem 1 (§3.3 of the proof plan); the asymptotic
estimates are in `ErgodicApproximation`.
-/

namespace Agafonov.Kamae1973

/-- The length-`L` window of `s` starting at `i`. -/
def wordAt {C : Type*} (s : ℕ → C) (i L : ℕ) : Fin L → C :=
  fun j => s (i + j)

/-- The starts of the length-`L` blocks of offset `a` inside the superblock
`[q H, (q + 1) H)`. -/
noncomputable def offsetBlockStarts
    (q H L a : ℕ) : Finset ℕ := by
  classical
  exact
    ((Finset.range (H + 1)).filter
      (fun j => a + (j + 1) * L ≤ H)).image
      (fun j => q * H + a + j * L)

/-- Coordinate `i` lies in a block of offset `a` of the superblock `q`. -/
def offsetCovers (q H L a i : ℕ) : Prop :=
  ∃ j : ℕ,
    a + (j + 1) * L ≤ H ∧
    q * H + a + j * L ≤ i ∧
    i < q * H + a + (j + 1) * L

/-- The number of coordinates of the superblock `q` left uncovered by the
blocks of offset `a`. -/
noncomputable def offsetUncoveredCount
    (q H L a : ℕ) : ℕ := by
  classical
  exact
    ((Finset.range ((q + 1) * H)).filter
      (fun i => q * H ≤ i ∧ i < (q + 1) * H ∧
        ¬ offsetCovers q H L a i)).card

private theorem mem_offsetBlockStarts (q H L a i : ℕ) :
    i ∈ offsetBlockStarts q H L a ↔
      ∃ j, j < H + 1 ∧ a + (j + 1) * L ≤ H ∧ q * H + a + j * L = i := by
  classical
  unfold offsetBlockStarts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

/-- Every block of offset `a` lies inside its superblock. -/
theorem offsetBlockStarts_inside
    (q H L a : ℕ) {i : ℕ}
    (hi : i ∈ offsetBlockStarts q H L a) :
    q * H ≤ i ∧ i + L ≤ (q + 1) * H := by
  obtain ⟨j, -, hj, rfl⟩ := (mem_offsetBlockStarts q H L a i).1 hi
  have e1 : (j + 1) * L = j * L + L := by ring
  have e2 : (q + 1) * H = q * H + H := by ring
  constructor <;> omega

/-- Distinct blocks of one offset class are at distance at least `L`. -/
theorem offsetBlockStarts_separated
    (q H L a : ℕ) {i j : ℕ}
    (hi : i ∈ offsetBlockStarts q H L a)
    (hj : j ∈ offsetBlockStarts q H L a)
    (hne : i ≠ j) :
    L ≤ Nat.dist i j := by
  obtain ⟨m, -, -, rfl⟩ := (mem_offsetBlockStarts q H L a i).1 hi
  obtain ⟨n, -, -, rfl⟩ := (mem_offsetBlockStarts q H L a j).1 hj
  have hmn : m ≠ n := fun h => hne (by rw [h])
  unfold Nat.dist
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · have hle : (m + 1) * L ≤ n * L := Nat.mul_le_mul_right L h
    have e1 : (m + 1) * L = m * L + L := by ring
    omega
  · have hle : (n + 1) * L ≤ m * L := Nat.mul_le_mul_right L h
    have e1 : (n + 1) * L = n * L + L := by ring
    omega

/-- Every length-`L` window inside the superblock starts a block of exactly
one offset class. -/
theorem offsetBlockStarts_partition
    (q H L : ℕ) (hL : 0 < L) (i : ℕ)
    (hi : q * H ≤ i ∧ i + L ≤ (q + 1) * H) :
    ∃! a : Fin L, i ∈ offsetBlockStarts q H L a.val := by
  obtain ⟨hi1, hi2⟩ := hi
  have e2 : (q + 1) * H = q * H + H := by ring
  set d := i - q * H with hd
  have hdm := Nat.mod_add_div d L
  have hdiv : d / L ≤ d := Nat.div_le_self d L
  refine ⟨⟨d % L, Nat.mod_lt d hL⟩, ?_, ?_⟩
  · show i ∈ offsetBlockStarts q H L (d % L)
    rw [mem_offsetBlockStarts]
    refine ⟨d / L, by omega, ?_, ?_⟩
    · have e1 : (d / L + 1) * L = L * (d / L) + L := by ring
      omega
    · have e1 : d / L * L = L * (d / L) := by ring
      omega
  · intro b hb
    obtain ⟨j, -, -, hj⟩ := (mem_offsetBlockStarts q H L b.val i).1 hb
    apply Fin.ext
    have hdj : d = b.val + j * L := by omega
    show b.val = d % L
    rw [hdj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

/-- Each offset class leaves fewer than `2 L` coordinates of the superblock
uncovered: an initial gap of `a` coordinates and a final remainder shorter
than `L`. -/
theorem offsetUncoveredCount_lt
    (q H L a : ℕ) (hL : 0 < L) (ha : a < L) :
    offsetUncoveredCount q H L a < 2 * L := by
  classical
  have e2 : (q + 1) * H = q * H + H := by ring
  unfold offsetUncoveredCount
  by_cases haH : a ≤ H
  · set J := (H - a) / L with hJ
    have hmod := Nat.mod_add_div (H - a) L
    rw [← hJ] at hmod
    have hmodlt := Nat.mod_lt (H - a) hL
    have hsub : (Finset.range ((q + 1) * H)).filter
          (fun i => q * H ≤ i ∧ i < (q + 1) * H ∧ ¬ offsetCovers q H L a i) ⊆
        Finset.Ico (q * H) (q * H + a) ∪
          Finset.Ico (q * H + a + J * L) ((q + 1) * H) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨-, hi1, hi2, hnc⟩ := hi
      simp only [Finset.mem_union, Finset.mem_Ico]
      by_contra hcon
      apply hnc
      have hlo : q * H + a ≤ i := by omega
      have hhi : i < q * H + a + J * L := by omega
      set t := i - (q * H + a) with ht
      have htm := Nat.mod_add_div t L
      have htmlt := Nat.mod_lt t hL
      have htJ : t / L < J := by
        rw [Nat.div_lt_iff_lt_mul hL]
        have e3 : J * L = L * J := by ring
        omega
      refine ⟨t / L, ?_, ?_, ?_⟩
      · have hle : (t / L + 1) * L ≤ J * L := Nat.mul_le_mul_right L htJ
        have e3 : J * L = L * J := by ring
        omega
      · have e1 : t / L * L = L * (t / L) := by ring
        omega
      · have e1 : (t / L + 1) * L = L * (t / L) + L := by ring
        omega
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    have e3 : J * L = L * J := by ring
    omega
  · have hsub : (Finset.range ((q + 1) * H)).filter
          (fun i => q * H ≤ i ∧ i < (q + 1) * H ∧ ¬ offsetCovers q H L a i) ⊆
        Finset.Ico (q * H) ((q + 1) * H) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    rw [Nat.card_Ico]
    omega

/-- The admissible starts of the superblock `q` whose length-`L` window is
not a good word. -/
noncomputable def badAdmissibleStarts
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L : ℕ) (G : Finset (Fin L → C))
    (q H : ℕ) : Finset ℕ := by
  classical
  exact
    ((Finset.range ((q + 1) * H)).filter
      (fun i => q * H ≤ i ∧ i + L ≤ (q + 1) * H ∧
        wordAt s i L ∉ G))

/-- The number of coordinates of the superblock `q` lying in bad blocks of
offset `a`. -/
noncomputable def offsetBadBlockVolume
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L : ℕ) (G : Finset (Fin L → C))
    (q H a : ℕ) : ℝ :=
  (L : ℝ) *
    (((offsetBlockStarts q H L a).filter
      (fun i => wordAt s i L ∉ G)).card : ℝ)

/-- Averaged over the `L` offsets, the bad-block volume equals the number of
bad admissible starts. -/
theorem offsetBadBlockVolume_mean
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (L : ℕ) (G : Finset (Fin L → C))
    (q H : ℕ) (hL : 0 < L) :
    (∑ a : Fin L, offsetBadBlockVolume s L G q H a.val) /
        (L : ℝ) =
      (badAdmissibleStarts s L G q H).card := by
  classical
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  let T : Fin L → Finset ℕ := fun a =>
    (offsetBlockStarts q H L a.val).filter (fun i => wordAt s i L ∉ G)
  have hdisj : ((Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint T := by
    intro a _ b _ hab
    refine Finset.disjoint_left.2 (fun i hia hib => hab ?_)
    have hia' := (Finset.mem_filter.1 hia).1
    have hib' := (Finset.mem_filter.1 hib).1
    obtain ⟨c, -, hc⟩ := offsetBlockStarts_partition q H L hL i
      (offsetBlockStarts_inside q H L a.val hia')
    exact (hc a hia').trans (hc b hib').symm
  have hunion : (Finset.univ : Finset (Fin L)).biUnion T = badAdmissibleStarts s L G q H := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T, Finset.mem_filter,
      badAdmissibleStarts, Finset.mem_range]
    constructor
    · rintro ⟨a, hia, hbad⟩
      obtain ⟨h1, h2⟩ := offsetBlockStarts_inside q H L a.val hia
      exact ⟨by omega, h1, h2, hbad⟩
    · rintro ⟨-, h1, h2, hbad⟩
      obtain ⟨a, ha, -⟩ := offsetBlockStarts_partition q H L hL i ⟨h1, h2⟩
      exact ⟨a, ha, hbad⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hunion] at hcard
  unfold offsetBadBlockVolume
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hLr, hcard, Nat.cast_sum]

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.offsetBlockStarts_inside
#print axioms Agafonov.Kamae1973.offsetBlockStarts_separated
#print axioms Agafonov.Kamae1973.offsetBlockStarts_partition
#print axioms Agafonov.Kamae1973.offsetUncoveredCount_lt
#print axioms Agafonov.Kamae1973.offsetBadBlockVolume_mean
