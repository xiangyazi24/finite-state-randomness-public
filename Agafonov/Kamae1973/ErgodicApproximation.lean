import Agafonov.Kamae1973.PaintedWordCount
import Agafonov.Kamae1973.PaintedDisagreement
import Mathlib.Order.LiminfLimsup

/-!
# Fixed-accuracy ergodic approximation

Kamae (1973), proof of Theorem 1 (§3.3 of the proof plan): for a sequence
`s` with limit profile `μ` along `S`, `μ` ergodic, and fixed `r`, `ε`,
there is a sequence `γ` whose block frequencies of length at most `r` are
eventually `ε`-close to `μ` along all cutoffs and which disagrees with
`s` on a set of upper density less than `ε` along `S`.

The sequence is the painted sequence of `ErgodicPaintedSequence` for the
good words of `TypicalWords` and a balanced offset choice. The global block
estimate sums the per-superblock bound `painted_superblock_count_le`; the
disagreement estimate combines `painted_disagreement_le` with the density
of bad starts along `S`.
-/

namespace Agafonov.Kamae1973

open Filter Topology

/-- The fixed-accuracy approximation of Kamae (1973), proof of Theorem 1:
a sequence with eventually `ε`-accurate block frequencies up to length `r`
whose disagreement with `s` has upper density below `ε` along `S`. -/
structure FixedAccuracyApproximation
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (S : Set ℕ) (μ : BlockFamily C)
    (r : ℕ) (ε : ℝ) where
  γ : ℕ → C
  block_accuracy_eventually :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ k ≤ r, ∀ u : Fin k → C,
        |empiricalLaw γ N k u - μ.law k u| < ε
  disagreement_limsup_lt :
    limsup
      (fun N : ℕ =>
        (countBelow {i : ℕ | s i ≠ γ i} N : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S) < ε

private theorem card_filter_range_eq_countP_bool (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ, ih, hp]

/-- The word count of `List.ofFn u` is the number of starts below `N` whose
window of length `k` is `u`. -/
theorem wordCount_ofFn_eq_card {C : Type*} [DecidableEq C]
    (x : ℕ → C) {k : ℕ} (u : Fin k → C) (N : ℕ) :
    wordCount x (List.ofFn u) N =
      ((Finset.range N).filter (fun i => wordAt x i k = u)).card := by
  unfold wordCount
  rw [← card_filter_range_eq_countP_bool]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [decide_eq_true_iff, List.length_ofFn]
  unfold prefixList wordAt
  exact List.ofFn_inj

private theorem card_filter_Ico_split {P : ℕ → Prop} [DecidablePred P]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

/-- Summing `painted_superblock_count_le` over the first `Q` superblocks. -/
private theorem painted_count_complete
    {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (offset : ℕ → Fin L) (η : ℝ) (r : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hrL : r ≤ L) (hg : g ∈ G)
    (hG : ∀ v ∈ G, ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < η)
    (k : ℕ) (hk : k ≤ r) (u : Fin k → C) (Q : ℕ) :
    |((((Finset.Ico 0 (Q * H)).filter
        (fun i => wordAt (paintedSequence s L H G g filler offset) i k = u)).card : ℕ) : ℝ) -
      ((Q * H : ℕ) : ℝ) * μ.law k u| ≤
      Q * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hle : Q * H ≤ (Q + 1) * H := Nat.mul_le_mul_right H (Nat.le_succ Q)
    rw [card_filter_Ico_split (Nat.zero_le (Q * H)) hle]
    have hq := painted_superblock_count_le μ s L H G g filler offset η r hL hH hrL hg hG
      k hk u Q
    rw [abs_le] at ih hq ⊢
    push_cast at ih hq ⊢
    constructor <;> nlinarith [ih.1, ih.2, hq.1, hq.2]

/-- The global block estimate for the painted sequence. -/
theorem painted_wordCount_bound
    {C : Type*} [Fintype C] [DecidableEq C]
    (μ : BlockFamily C) (s : ℕ → C) (L H : ℕ) (G : Finset (Fin L → C))
    (g : Fin L → C) (filler : C) (offset : ℕ → Fin L) (η : ℝ) (r : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hrL : r ≤ L) (hg : g ∈ G)
    (hG : ∀ v ∈ G, ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < η)
    (k : ℕ) (hk : k ≤ r) (u : Fin k → C) (N : ℕ) :
    |(wordCount (paintedSequence s L H G g filler offset) (List.ofFn u) N : ℝ) -
      (N : ℝ) * μ.law k u| ≤
      ((N / H : ℕ) : ℝ) * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k) + 2 * H := by
  set Q := N / H with hQ
  have hQH : Q * H ≤ N := Nat.div_mul_le_self N H
  have hNlt : N < Q * H + H := by
    have := Nat.lt_div_mul_add (a := N) hH
    rw [hQ]; linarith
  have hcomplete := painted_count_complete μ s L H G g filler offset η r hL hH hrL hg hG
    k hk u Q
  rw [wordCount_ofFn_eq_card, Finset.range_eq_Ico,
    card_filter_Ico_split (Nat.zero_le (Q * H)) hQH]
  have hrest : ((Finset.Ico (Q * H) N).filter
      (fun i => wordAt (paintedSequence s L H G g filler offset) i k = u)).card ≤ H := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  have hp0 : 0 ≤ μ.law k u := μ.nonneg k u
  have hp1 : μ.law k u ≤ 1 := by
    classical
    rw [← μ.normalized k]
    exact Finset.single_le_sum (fun v _ => μ.nonneg k v) (Finset.mem_univ u)
  have hrestR : (((Finset.Ico (Q * H) N).filter
      (fun i => wordAt (paintedSequence s L H G g filler offset) i k = u)).card : ℝ) ≤ H := by
    exact_mod_cast hrest
  have hNR : (N : ℝ) < (Q : ℝ) * H + H := by exact_mod_cast hNlt
  have hQHR : (Q : ℝ) * H ≤ N := by exact_mod_cast hQH
  rw [abs_le] at hcomplete ⊢
  push_cast at hcomplete ⊢
  have hc0 : (0 : ℝ) ≤ (((Finset.Ico (Q * H) N).filter
      (fun i => wordAt (paintedSequence s L H G g filler offset) i k = u)).card : ℝ) :=
    Nat.cast_nonneg _
  constructor <;> nlinarith [hcomplete.1, hcomplete.2]

/-- Along `S`, the density of starts whose window of length `L` is outside
`G` tends to the mass of the complement of `G`. -/
theorem bad_start_density
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (S : Set ℕ) (μ : BlockFamily C)
    (hprofile : IsLimitProfile s S μ) (L : ℕ) (G : Finset (Fin L → C)) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun i => wordAt s i L ∉ G)).card : ℝ) / N)
      (atTop ⊓ 𝓟 S) (𝓝 (∑ v ∈ Gᶜ, μ.law L v)) := by
  have hpt : ∀ N : ℕ,
      (((Finset.range N).filter (fun i => wordAt s i L ∉ G)).card : ℝ) / N =
        ∑ v ∈ Gᶜ, empiricalLaw s N L v := by
    intro N
    have hmaps : (((Finset.range N).filter (fun i => wordAt s i L ∉ G) : Finset ℕ) :
        Set ℕ).MapsTo (fun i => wordAt s i L) (Gᶜ : Finset (Fin L → C)) := by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      exact Finset.mem_compl.mpr hi'.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    unfold empiricalLaw
    rw [wordCount_ofFn_eq_card]
    congr 2
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [h3]; exact Finset.mem_compl.mp hv⟩, h3⟩
  simp_rw [hpt]
  exact tendsto_finsetSum _ (fun v _ => hprofile.2 L v)

private theorem sqrt_succ_div_tendsto :
    Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Tendsto (fun N : ℕ => Real.sqrt ((1 : ℝ) / N + ((1 : ℝ) / N) ^ 2))
      atTop (𝓝 0) := by
    have h := (h1.add (h1.pow 2)).sqrt
    simpa using h
  refine h2.congr' (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (1 : ℝ) / N + ((1 : ℝ) / N) ^ 2 = ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hNpos.le]

/-- Kamae (1973), proof of Theorem 1, one fixed accuracy: an ergodic limit
profile along `S` admits a sequence with eventually `ε`-accurate block
frequencies up to length `r` which agrees with `s` outside a set of upper
density below `ε` along `S`. -/
theorem exists_fixed_accuracy_approximation
    {C : Type*} [Fintype C] [DecidableEq C]
    (s : ℕ → C) (S : Set ℕ) (μ : BlockFamily C)
    (hprofile : IsLimitProfile s S μ)
    (herg : IsErgodicBlockFamily μ)
    (r : ℕ) (ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    Nonempty (FixedAccuracyApproximation s S μ r ε) := by
  classical
  have _hr := hr
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact lt_min hε one_pos
  have heε : e ≤ ε := by rw [he_def]; exact min_le_left _ _
  have he1 : e ≤ 1 := by rw [he_def]; exact min_le_right _ _
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = e / 16 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  obtain ⟨L0, hL0⟩ :=
    Filter.eventually_atTop.1 (finite_mean_ergodic_typical_words μ herg r η hη)
  obtain ⟨M1, hM1⟩ := exists_nat_gt (16 * (r : ℝ) / e)
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = max (max L0 r) M1 + 1 := ⟨_, rfl⟩
  have hLpos : 0 < L := by omega
  have hm1 := le_max_left L0 r
  have hm2 := le_max_right L0 r
  have hm3 := le_max_left (max L0 r) M1
  have hm4 := le_max_right (max L0 r) M1
  have hL0L : L0 ≤ L := by omega
  have hrL : r ≤ L := by omega
  have hM1L : M1 ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hrLR : (r : ℝ) ≤ L := by exact_mod_cast hrL
  have h16 : 16 * (r : ℝ) < e * L := by
    have h := (div_lt_iff₀ he).1 hM1
    have hM1L' : (M1 : ℝ) ≤ L := by exact_mod_cast hM1L
    nlinarith
  obtain ⟨H0, hH0⟩ := exists_nat_gt (64 * (L : ℝ) / e)
  obtain ⟨H, hH_def⟩ : ∃ H : ℕ, H = H0 + 1 := ⟨_, rfl⟩
  have hHpos : 0 < H := by omega
  have hHR : (0 : ℝ) < H := by exact_mod_cast hHpos
  have h64 : 64 * (L : ℝ) < e * H := by
    have h := (div_lt_iff₀ he).1 hH0
    have hH0H : (H0 : ℝ) ≤ H := by exact_mod_cast (by omega : H0 ≤ H)
    nlinarith
  obtain ⟨G, hG_def⟩ : ∃ G : Finset (Fin L → C), G = goodWords μ r η L := ⟨_, rfl⟩
  have hmass : ∑ v ∈ G, μ.law L v > 1 - η := by rw [hG_def]; exact hL0 L hL0L
  have hGne : G.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hmass
    have hη1 : η ≤ 1 / 16 := by rw [hη_def]; linarith
    linarith
  obtain ⟨g, hg⟩ := hGne
  have hG : ∀ v ∈ G, ∀ k ≤ r, ∀ u : Fin k → C,
      |internalWordFrequency L k v u - μ.law k u| < η :=
    fun v hv => (mem_goodWords_iff μ r η L v).1 (hG_def ▸ hv)
  obtain ⟨choice, hchoice⟩ := exists_balanced_offset_choice s L H G hLpos
  refine ⟨⟨paintedSequence s L H G g (g ⟨0, hLpos⟩) choice, ?_, ?_⟩⟩
  · obtain ⟨N1, hN1⟩ := exists_nat_gt (8 * (H : ℝ) / e)
    refine Filter.eventually_atTop.2 ⟨N1 + 1, fun N hN k hk u => ?_⟩
    have hNpos : (0 : ℝ) < N := by
      have h : 0 < N := by omega
      exact_mod_cast h
    have hb := painted_wordCount_bound μ s L H G g (g ⟨0, hLpos⟩) choice η r hLpos hHpos
      hrL hg hG k hk u N
    have hQ : ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / H := Nat.cast_div_le
    have hkr : (k : ℝ) ≤ r := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hE0 : 0 ≤ η * H + 2 * (k : ℝ) * H / L + 4 * L + k := by positivity
    have hkL : 2 * (k : ℝ) * H / L ≤ H * (e / 8) := by
      rw [div_le_iff₀ hLR]
      nlinarith
    have hEH : η * H + 2 * (k : ℝ) * H / L + 4 * L + k ≤ H * (17 * e / 64) := by
      rw [hη_def]
      nlinarith
    have h1 : ((N / H : ℕ) : ℝ) * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k) ≤
        (N : ℝ) / H * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k) :=
      mul_le_mul_of_nonneg_right hQ hE0
    have h2 : (N : ℝ) / H * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k) ≤
        N * (17 * e / 64) := by
      calc (N : ℝ) / H * (η * H + 2 * (k : ℝ) * H / L + 4 * L + k)
          ≤ (N : ℝ) / H * (H * (17 * e / 64)) :=
            mul_le_mul_of_nonneg_left hEH (by positivity)
        _ = N * (17 * e / 64) := by field_simp
    have h3 : 8 * (H : ℝ) < e * N := by
      have h := (div_lt_iff₀ he).1 hN1
      have hN1N : (N1 : ℝ) ≤ N := by
        have : N1 ≤ N := by omega
        exact_mod_cast this
      nlinarith
    unfold empiricalLaw
    have hfrac : (wordCount (paintedSequence s L H G g (g ⟨0, hLpos⟩) choice)
          (List.ofFn u) N : ℝ) / N - μ.law k u =
        ((wordCount (paintedSequence s L H G g (g ⟨0, hLpos⟩) choice)
          (List.ofFn u) N : ℝ) - N * μ.law k u) / N := by
      field_simp
    rw [hfrac, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    have h4 : e * N ≤ ε * N := mul_le_mul_of_nonneg_right heε hNpos.le
    have h5 : 0 < e * N := mul_pos he hNpos
    linarith only [hb, h1, h2, h3, h4, h5]
  · haveI : (atTop ⊓ 𝓟 S).NeBot := Filter.frequently_iff_neBot.1
      ((Nat.frequently_atTop_iff_infinite (p := fun n => n ∈ S)).2 hprofile.1)
    obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = ∑ v ∈ Gᶜ, μ.law L v := ⟨_, rfl⟩
    have hm : m < η := by
      have htot := Finset.sum_compl_add_sum G (fun v => μ.law L v)
      rw [μ.normalized L] at htot
      rw [hm_def]
      linarith
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * ((L : ℝ) * (H + 1 : ℝ)) := ⟨_, rfl⟩
    let bad : ℕ → ℝ := fun N =>
      (((Finset.range N).filter (fun i => wordAt s i L ∉ G)).card : ℝ)
    have hbad := bad_start_density s S μ hprofile L G
    rw [← hm_def] at hbad
    have hlim : Tendsto (fun N : ℕ => 2 * (L : ℝ) / H + 2 * (L : ℝ) / N + bad N / N +
        (H : ℝ) / N + K * (Real.sqrt ((N : ℝ) + 1) / N)) (atTop ⊓ 𝓟 S)
        (𝓝 (2 * (L : ℝ) / H + 0 + m + 0 + K * 0)) := by
      have hc := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 * (L : ℝ))).mono_left
        (inf_le_left : atTop ⊓ 𝓟 S ≤ atTop)
      have hh := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (H : ℝ)).mono_left
        (inf_le_left : atTop ⊓ 𝓟 S ≤ atTop)
      have hs := (sqrt_succ_div_tendsto.mono_left (inf_le_left : atTop ⊓ 𝓟 S ≤ atTop)).const_mul K
      exact (((tendsto_const_nhds.add hc).add hbad).add hh).add hs
    have hc_lt : 2 * (L : ℝ) / H + 0 + m + 0 + K * 0 < e := by
      have h2L : 2 * (L : ℝ) / H < e / 32 := by
        rw [div_lt_iff₀ hHR]
        nlinarith
      rw [hη_def] at hm
      linarith
    obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 2 * (L : ℝ) / H + 0 + m + 0 + K * 0 := ⟨_, rfl⟩
    rw [← hc_def] at hlim hc_lt
    have hev : ∀ᶠ N in atTop ⊓ 𝓟 S, 2 * (L : ℝ) / H + 2 * (L : ℝ) / N + bad N / N +
        (H : ℝ) / N + K * (Real.sqrt ((N : ℝ) + 1) / N) < (c + e) / 2 :=
      (tendsto_order.1 hlim).2 _ (by linarith)
    have hpt : ∀ᶠ N in atTop ⊓ 𝓟 S,
        (countBelow {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} N :
          ℝ) / (N : ℝ) ≤
        2 * (L : ℝ) / H + 2 * (L : ℝ) / N + bad N / N +
          (H : ℝ) / N + K * (Real.sqrt ((N : ℝ) + 1) / N) := by
      refine Filter.Eventually.filter_mono (inf_le_left : atTop ⊓ 𝓟 S ≤ atTop)
        (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      set Q := N / H + 1 with hQ_def
      have hNQ : N ≤ Q * H := by
        have h := Nat.lt_div_mul_add (a := N) hHpos
        rw [hQ_def, Nat.add_mul, one_mul]
        omega
      have hQHN : Q * H ≤ N + H := by
        rw [hQ_def, Nat.add_mul, one_mul]
        have h := Nat.div_mul_le_self N H
        omega
      have hD := painted_disagreement_le s L H G g (g ⟨0, hLpos⟩) hLpos hHpos choice
        hchoice Q
      have hmono := countBelow_mono
        {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} hNQ
      have hbadQ : (((Finset.range (Q * H)).filter (fun i => wordAt s i L ∉ G)).card : ℝ) ≤
          bad N + H := by
        simp only [bad]
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          card_filter_Ico_split (Nat.zero_le N) hNQ]
        have hrest : ((Finset.Ico N (Q * H)).filter (fun i => wordAt s i L ∉ G)).card ≤ H := by
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Nat.card_Ico]
          omega
        have hrestR : (((Finset.Ico N (Q * H)).filter
            (fun i => wordAt s i L ∉ G)).card : ℝ) ≤ H := by exact_mod_cast hrest
        push_cast
        linarith
      have hQR : (Q : ℝ) ≤ (N : ℝ) / H + 1 := by
        rw [hQ_def]
        push_cast
        have := (Nat.cast_div_le : ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / H)
        linarith
      have hQN : (Q : ℝ) ≤ (N : ℝ) + 1 := by
        rw [hQ_def]
        push_cast
        have : ((N / H : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N H
        linarith
      have hsqrt : Real.sqrt (Q : ℝ) ≤ Real.sqrt ((N : ℝ) + 1) := Real.sqrt_le_sqrt hQN
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      have hmonoR : (countBelow
          {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} N : ℝ) ≤
          countBelow
          {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} (Q * H) := by
        exact_mod_cast hmono
      have htotal : (countBelow
          {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} N : ℝ) ≤
          2 * (L : ℝ) * N / H + 2 * L + bad N + H + K * Real.sqrt ((N : ℝ) + 1) := by
        have hLQ : 2 * (L : ℝ) * Q ≤ 2 * (L : ℝ) * N / H + 2 * L := by
          have h := mul_le_mul_of_nonneg_left hQR (by positivity : (0 : ℝ) ≤ 2 * L)
          calc 2 * (L : ℝ) * Q ≤ 2 * L * ((N : ℝ) / H + 1) := h
            _ = 2 * (L : ℝ) * N / H + 2 * L := by ring
        have hKs := mul_le_mul_of_nonneg_left hsqrt hK0
        rw [hK] at hKs ⊢
        linarith
      rw [div_le_iff₀ hNpos]
      have hexp : (2 * (L : ℝ) / H + 2 * (L : ℝ) / N + bad N / N +
          (H : ℝ) / N + K * (Real.sqrt ((N : ℝ) + 1) / N)) * N =
          2 * (L : ℝ) * N / H + 2 * L + bad N + H + K * Real.sqrt ((N : ℝ) + 1) := by
        field_simp
      rw [hexp]
      exact htotal
    have hle : limsup (fun N : ℕ =>
        (countBelow {i : ℕ | s i ≠ paintedSequence s L H G g (g ⟨0, hLpos⟩) choice i} N :
          ℝ) / (N : ℝ)) (atTop ⊓ 𝓟 S) ≤ (c + e) / 2 := by
      refine Filter.limsup_le_of_le ?_ ?_
      · exact Filter.isCoboundedUnder_le_of_le (atTop ⊓ 𝓟 S) (x := 0) (fun N => by positivity)
      · filter_upwards [hpt, hev] with N h1 h2
        linarith
    linarith

end Agafonov.Kamae1973

#print axioms Agafonov.Kamae1973.wordCount_ofFn_eq_card
#print axioms Agafonov.Kamae1973.painted_wordCount_bound
#print axioms Agafonov.Kamae1973.bad_start_density
#print axioms Agafonov.Kamae1973.exists_fixed_accuracy_approximation
