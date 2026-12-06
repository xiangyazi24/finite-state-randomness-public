module
public import Agafonov.WeightedProduct
@[expose] public section

/-! All-length, all-phase finite-word concentration for HLMS Lemma 7.9. -/
namespace Agafonov
open scoped BigOperators

def phasePrefixCount {b : ℕ} (m : ℕ) (w u : List (Fin b)) (s : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, finiteBlockIndicator w u (s + j * w.length)

/-- The first m disjoint windows in a phase are among the actual contained starts. -/
theorem phasePrefixCount_le {b : ℕ} (m : ℕ) (w u : List (Fin b)) (s : ℕ)
    (hs : s < w.length) (hu : m * w.length + (w.length - 1) ≤ u.length) :
    phasePrefixCount m w u s ≤ finiteResidueCount w u s := by
  unfold phasePrefixCount finiteResidueCount
  have heq : (∑ j ∈ Finset.range m, finiteBlockIndicator w u (s + j * w.length)) =
      ∑ i ∈ Finset.range (m * w.length),
        if i % w.length = s then finiteBlockIndicator w u i else 0 := by
    rw [sum_range_mul_eq_blocks]
    apply Finset.sum_congr rfl
    intro j hj
    have hmod (r : ℕ) (hr : r ∈ Finset.range w.length) :
        (j * w.length + r) % w.length = r := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    symm
    calc
      _ = ∑ r ∈ Finset.range w.length,
          if r = s then finiteBlockIndicator w u (j * w.length + r) else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [hmod r hr]
      _ = _ := by simp [hs, Nat.add_comm]
  rw [heq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

namespace LetterDistribution
variable {b : ℕ}

/-- Exact phase-count variance in a window with `m` starts in every phase. -/
theorem variance_phasePrefixCount (α : LetterDistribution b)
    (w : List (Fin b)) (m s t : ℕ) (hs : s < w.length)
    (ht : m * w.length + (w.length - 1) ≤ t) :
    ∑ u : Fin t → Fin b,
      α.wordMass (List.ofFn u) *
        ((phasePrefixCount m w (List.ofFn u) s : ℝ) - m * α.wordMass w)^2 =
      (m : ℝ) * α.wordMass w * (1 - α.wordMass w) := by
  classical
  let X (j : Fin m) (u : Fin t → Fin b) : ℝ :=
    finiteBlockIndicator w (List.ofFn u) (s + j * w.length)
  have hinside (j : Fin m) : s + j * w.length + w.length ≤ t := by
    have hj := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt j.isLt)
    nlinarith [show 0 < w.length by omega, Nat.sub_add_cancel (show 1 ≤ w.length by omega)]
  have hX (j : Fin m) (u : Fin t → Fin b) : X j u = 0 ∨ X j u = 1 := by
    dsimp [X, finiteBlockIndicator]
    split_ifs <;> simp
  have hmean (j : Fin m) : ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * X j u =
      α.wordMass w := α.expect_finiteBlockIndicator w _ (hinside j)
  have hpair (i j : Fin m) (hij : i ≠ j) :
      ∑ u : Fin t → Fin b, α.wordMass (List.ofFn u) * (X i u * X j u) =
        (α.wordMass w)^2 := by
    apply α.expect_finiteBlockIndicator_mul w _ _ (hinside i) (hinside j)
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · left
      have hh := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h)
      nlinarith
    · right
      have hh := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt h)
      nlinarith
  have hc (u : Fin t → Fin b) :
      (phasePrefixCount m w (List.ofFn u) s : ℝ) = ∑ j : Fin m, X j u := by
    simp only [phasePrefixCount, Nat.cast_sum, X]
    exact (Fin.sum_univ_eq_sum_range (fun j =>
      (finiteBlockIndicator w (List.ofFn u) (s + j * w.length) : ℝ)) m).symm
  have hv := finite_weighted_bernoulli_variance
    (fun u : Fin t → Fin b => α.wordMass (List.ofFn u)) X (α.wordMass w)
    (α.sum_wordMass t) hX hmean hpair
  simpa only [← hc, Fintype.card_fin] using hv


/-- One common exceptional set controls every local phase simultaneously.
This repairs the phase-selection gap in the source's Niven argument. -/
theorem all_phasePrefix_bad_mass_le (α : LetterDistribution b)
    (w : List (Fin b)) (m t : ℕ) (ht : m * w.length + (w.length - 1) ≤ t)
    (δ : ℝ) (hδ : 0 < δ) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin t → Fin b =>
      ∃ s : Fin w.length,
        δ ≤ |(phasePrefixCount m w (List.ofFn u) s : ℝ) - m * α.wordMass w|),
      α.wordMass (List.ofFn u)) ≤ (w.length : ℝ) * m / δ^2 := by
  classical
  let Ω := Fin t → Fin b
  let Y (s : Fin w.length) (u : Ω) : ℝ :=
    (phasePrefixCount m w (List.ofFn u) s : ℝ) - m * α.wordMass w
  let B : Finset Ω := Finset.univ.filter (fun u => ∃ s : Fin w.length, δ ≤ |Y s u|)
  have hbound : δ^2 * (∑ u ∈ B, α.wordMass (List.ofFn u)) ≤
      (w.length : ℝ) * ((m : ℝ) * α.wordMass w * (1 - α.wordMass w)) := by
    calc
      _ = ∑ u ∈ B, α.wordMass (List.ofFn u) * δ^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ ≤ ∑ u ∈ B, α.wordMass (List.ofFn u) * ∑ s : Fin w.length, (Y s u)^2 := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hu).2
        have hsq : δ^2 ≤ (Y s u)^2 := by nlinarith [sq_abs (Y s u)]
        have hsingle : (Y s u)^2 ≤ ∑ r : Fin w.length, (Y r u)^2 :=
          Finset.single_le_sum (f := fun r : Fin w.length => (Y r u)^2)
            (fun r _ => sq_nonneg (Y r u)) (Finset.mem_univ s)
        exact mul_le_mul_of_nonneg_left (hsq.trans hsingle) (α.wordMass_nonneg _)
      _ ≤ ∑ u : Ω, α.wordMass (List.ofFn u) * ∑ s : Fin w.length, (Y s u)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro u _ _
        exact mul_nonneg (α.wordMass_nonneg _) (Finset.sum_nonneg (fun s _ => sq_nonneg _))
      _ = ∑ s : Fin w.length, ∑ u : Ω, α.wordMass (List.ofFn u) * (Y s u)^2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = _ := by
        have hv (s : Fin w.length) :
            ∑ u : Ω, α.wordMass (List.ofFn u) * (Y s u)^2 =
              (m : ℝ) * α.wordMass w * (1 - α.wordMass w) :=
          α.variance_phasePrefixCount w m s t s.isLt ht
        simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp0 := α.wordMass_nonneg w
  have hp1 := α.wordMass_le_one w
  have hp : α.wordMass w * (1 - α.wordMass w) ≤ 1 := by nlinarith [sq_nonneg (α.wordMass w)]
  have htotal : (w.length : ℝ) * ((m : ℝ) * α.wordMass w * (1 - α.wordMass w)) ≤
      (w.length : ℝ) * m := by
    have := mul_le_mul_of_nonneg_left hp (mul_nonneg (Nat.cast_nonneg w.length) (Nat.cast_nonneg m))
    nlinarith
  apply (le_div_iff₀ (sq_pos_of_pos hδ)).2
  exact (by simpa only [mul_comm] using hbound.trans htotal)

/-- An explicit all-phase lower-tail bound at an arbitrary length, with numerical
thresholds that will hold for all sufficiently large lengths. -/
theorem all_length_bad_mass_le (α : LetterDistribution b)
    (w : List (Fin b)) (hw : 0 < w.length) (m t : ℕ)
    (ht : m * w.length + (w.length - 1) ≤ t)
    (htu : t < (m + 2) * w.length) (ε : ℝ) (hε : 0 < ε)
    (hm : 2 < ε * m) (hbudget : (w.length : ℝ) ≤ ε^3 * m) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin t → Fin b =>
      ∃ s : Fin w.length, (finiteResidueCount w (List.ofFn u) s : ℝ) ≤
        (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length),
      α.wordMass (List.ofFn u)) ≤ ε := by
  classical
  have hk : (0 : ℝ) < w.length := by exact_mod_cast hw
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hmt : (m : ℝ) ≤ t / (w.length : ℝ) := by
    apply (le_div_iff₀ hk).2
    exact_mod_cast (show m * w.length ≤ t by omega)
  have htup : (t : ℝ) / w.length < m + 2 := by
    apply (div_lt_iff₀ hk).2
    exact_mod_cast htu
  have hp0 := α.wordMass_nonneg w
  have hp1 := α.wordMass_le_one w
  have hthreshold : (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length <
      m * α.wordMass w - ε * m := by
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt htup) hp0
    have h2 := mul_le_mul_of_nonneg_left hmt (show 0 ≤ 2 * ε by positivity)
    have hform : (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length =
        ((t : ℝ) / w.length) * α.wordMass w - (2 * ε) * ((t : ℝ) / w.length) := by ring
    rw [hform]
    nlinarith
  have hsubset : Finset.univ.filter (fun u : Fin t → Fin b =>
      ∃ s : Fin w.length, (finiteResidueCount w (List.ofFn u) s : ℝ) ≤
        (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length) ⊆
      Finset.univ.filter (fun u : Fin t → Fin b =>
        ∃ s : Fin w.length, ε * m ≤
          |(phasePrefixCount m w (List.ofFn u) s : ℝ) - m * α.wordMass w|) := by
    intro u hu
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hu).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, r, ?_⟩
    have hc : (phasePrefixCount m w (List.ofFn u) r : ℝ) ≤
        finiteResidueCount w (List.ofFn u) r := by
      exact_mod_cast phasePrefixCount_le m w (List.ofFn u) r r.isLt (by simpa using ht)
    have ha := neg_le_abs ((phasePrefixCount m w (List.ofFn u) r : ℝ) - m * α.wordMass w)
    linarith
  calc
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin t → Fin b =>
          ∃ s : Fin w.length, ε * m ≤
            |(phasePrefixCount m w (List.ofFn u) s : ℝ) - m * α.wordMass w|),
        α.wordMass (List.ofFn u) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun u _ _ => α.wordMass_nonneg _)
    _ ≤ (w.length : ℝ) * m / (ε * m)^2 :=
      α.all_phasePrefix_bad_mass_le w m t ht (ε * m) (mul_pos hε hm0)
    _ ≤ ε := by
      apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hε hm0))).2
      have h := mul_le_mul_of_nonneg_right hbudget (le_of_lt hm0)
      nlinarith

/-- HLMS Lemma 7.9 at every sufficiently large length, strengthened to one
exceptional set for all phases. No positivity of individual letter masses is used. -/
theorem hlms_lemma_7_9_all_phases (α : LetterDistribution b)
    (w : List (Fin b)) (hw : 0 < w.length) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (∑ u ∈ Finset.univ.filter (fun u : Fin t → Fin b =>
        ∃ s : Fin w.length, (finiteResidueCount w (List.ofFn u) s : ℝ) ≤
          (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length),
        α.wordMass (List.ofFn u)) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 / ε) ((w.length : ℝ) / ε^3))
  have hM1 : 2 / ε < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
  have hM2 : (w.length : ℝ) / ε^3 < M := lt_of_le_of_lt (le_max_right _ _) hM
  refine ⟨(M + 1) * w.length, fun t ht => ?_⟩
  let m := t / w.length - 1
  have hd : M + 1 ≤ t / w.length := (Nat.le_div_iff_mul_le hw).2 ht
  have hmM : M ≤ m := by dsimp [m]; omega
  have hdpos : 1 ≤ t / w.length := by omega
  have hdiv : m + 1 = t / w.length := by dsimp [m]; omega
  have hlo := Nat.div_mul_le_self t w.length
  have hmod := Nat.mod_lt t hw
  have heq := Nat.mod_add_div t w.length
  have htlo : m * w.length + (w.length - 1) ≤ t := by
    rw [← hdiv] at hlo
    have hk := Nat.sub_add_cancel (show 1 ≤ w.length by omega)
    nlinarith
  have hthi : t < (m + 2) * w.length := by
    rw [← hdiv] at heq
    nlinarith
  have hmr : (M : ℝ) ≤ m := by exact_mod_cast hmM
  apply α.all_length_bad_mass_le w hw m t htlo hthi ε hε
  · have h := (div_lt_iff₀ hε).mp hM1
    nlinarith [mul_le_mul_of_nonneg_left hmr (le_of_lt hε)]
  · have h := (div_lt_iff₀ (pow_pos hε 3)).mp hM2
    nlinarith [mul_le_mul_of_nonneg_left hmr (le_of_lt (pow_pos hε 3))]

/-- The printed Lemma 7.9 with one-based phase s=1,...,k. The complement of
this exceptional set satisfies the printed strict lower bound. -/
theorem hlms_lemma_7_9 (α : LetterDistribution b)
    (w : List (Fin b)) (s : ℕ) (hs0 : 1 ≤ s) (hs : s ≤ w.length)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (∑ u ∈ Finset.univ.filter (fun u : Fin t → Fin b =>
        (finiteResidueCount w (List.ofFn u) (s - 1) : ℝ) ≤
          (t : ℝ) * α.wordMass w / w.length - 2 * ε * t / w.length),
        α.wordMass (List.ofFn u)) ≤ ε := by
  classical
  obtain ⟨T, hT⟩ := α.hlms_lemma_7_9_all_phases w (by omega) ε hε
  refine ⟨T, fun t ht => le_trans ?_ (hT t ht)⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s - 1, by omega⟩,
      (Finset.mem_filter.mp hu).2⟩
  · intro u _ _
    exact α.wordMass_nonneg _

end LetterDistribution
end Agafonov
