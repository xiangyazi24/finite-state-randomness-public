module
public import Agafonov.Algthermo.SelectionOrder
public import Agafonov.Algthermo.SelectedLetterBias
public import Agafonov.Kamae1973.SectionFiveFactorEntropy
public import Agafonov.Kamae1973.CompleteDeterminism
public import Mathlib.Data.Nat.Log
@[expose] public section

/-!
# A completely deterministic staircase with incomparable ranks

The staircase construction for item 7, Theorem 2 has geometrically growing
runs in its mask. Dilation by two leaves an unbounded intercept on a fixed
fraction of the ranks along a subsequence.
-/

namespace Agafonov.Algthermo.Order

open Agafonov.Algthermo Agafonov.Kamae1973 Filter Topology

/-- The selector enumerates a run of consecutive cells at each geometric scale. -/
def staircase (t : ℕ) : ℕ :=
  t + 4 ^ Nat.log 4 t

private theorem staircase_scale {k t : ℕ} (hlo : 4 ^ k ≤ t) (hhi : t < 4 ^ (k + 1)) :
    Nat.log 4 t = k :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hhi))
    (Nat.le_log_of_pow_le (by decide) hlo)

/-- The staircase selector is strictly increasing. -/
theorem staircase_strictMono : StrictMono staircase := by
  intro t u htu
  exact Nat.add_lt_add_of_lt_of_le htu
    (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right htu.le))

/-- The staircase selector has a uniform linear growth bound. -/
theorem staircase_linearGrowth : HasLinearGrowth staircase := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have h := Nat.pow_log_le_self 4 (by omega : t ≠ 0)
  have h' : staircase t ≤ 2 * t := by dsimp [staircase]; omega
  exact_mod_cast h'

private theorem staircase_range_of_scale {k n : ℕ} (hlo : 2 * 4 ^ k ≤ n)
    (hhi : n < 8 * 4 ^ k) :
    n ∈ Set.range staircase ↔ n < 5 * 4 ^ k := by
  let p : ℕ := 4 ^ k
  have hnext : 4 ^ (k + 1) = 4 * p := by simp [p, pow_succ, Nat.mul_comm]
  have hp : 0 < p := by dsimp [p]; positivity
  have hfloor : staircase p = 2 * p := by
    have hh : p < 4 ^ (k + 1) := by rw [hnext]; omega
    rw [staircase, staircase_scale (show 4 ^ k ≤ p from le_rfl) hh]
    change p + p = 2 * p
    omega
  have hceil : staircase (4 * p) = 8 * p := by
    have hh : 4 * p < 4 ^ (k + 1 + 1) := by rw [pow_succ, hnext]; omega
    rw [staircase, staircase_scale hnext.le hh, hnext]
    omega
  constructor
  · rintro ⟨t, ht⟩
    have htlo : p ≤ t := by
      by_contra! h
      have H := staircase_strictMono h
      omega
    have hthi : t < 4 * p := by
      by_contra! h
      have H := staircase_strictMono.monotone h
      omega
    have htlog := staircase_scale htlo (hnext.symm ▸ hthi)
    rw [staircase, htlog] at ht
    omega
  · intro hh
    have htlo : p ≤ n - p := by omega
    have hthi : n - p < 4 ^ (k + 1) := by rw [hnext]; omega
    refine ⟨n - p, ?_⟩
    rw [staircase, staircase_scale htlo hthi]
    omega

private theorem staircase_hit_card {k : ℕ} (F : Finset (ℕ × ℕ × ℤ))
    (hF : ∀ v ∈ F, 0 < v.1 ∧ 0 < v.2.1)
    (hlarge : ∀ v ∈ F, |v.2.2| < ((4 ^ k : ℕ) : ℤ)) :
    let p : ℕ := 4 ^ k
    ((Finset.Ico p (2 * p)).filter (fun t =>
      ∃ v ∈ F, (v.1 : ℤ) * staircase (2 * t) - v.2.1 * (staircase t : ℤ) = v.2.2)).card
      ≤ F.card := by
  classical
  let p : ℕ := 4 ^ k
  let S := Finset.Ico p (2 * p)
  let hits (v : ℕ × ℕ × ℤ) := S.filter (fun t =>
    (v.1 : ℤ) * staircase (2 * t) - v.2.1 * (staircase t : ℤ) = v.2.2)
  have expr (t : ℕ) (ht : t ∈ S) :
      staircase t = t + p ∧ staircase (2 * t) = 2 * t + p := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    have he : 4 ^ (k + 1) = 4 * p := by simp [p, pow_succ, Nat.mul_comm]
    have hlarge₁ : t < 4 ^ (k + 1) := by omega
    have hlarge₂ : 2 * t < 4 ^ (k + 1) := by omega
    simp only [staircase, staircase_scale hlo hlarge₁,
      staircase_scale (show p ≤ 2 * t by omega) hlarge₂, p]
    exact ⟨trivial, trivial⟩
  have formula (v : ℕ × ℕ × ℤ) (t : ℕ) (ht : t ∈ hits v) :
      ((2 * (v.1 : ℤ) - v.2.1) * (t : ℤ)) +
        ((v.1 : ℤ) - v.2.1) * (p : ℤ) = v.2.2 := by
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp ht
    obtain ⟨h₁, h₂⟩ := expr t hm
    rw [h₁, h₂] at he
    push_cast at he
    linear_combination he
  have hcard (v : ℕ × ℕ × ℤ) (hv : v ∈ F) : (hits v).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    have ht' := formula v t ht
    have hu' := formula v u hu
    by_cases h : (2 * (v.1 : ℤ) - v.2.1) = 0
    · have H : ((v.1 : ℤ) - v.2.1) = -(v.1 : ℤ) := by omega
      rw [h, H, zero_mul, zero_add] at ht'
      have hvpos : (1 : ℤ) ≤ v.1 := by exact_mod_cast (hF v hv).1
      have hprod : (p : ℤ) ≤ (v.1 : ℤ) * (p : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right hvpos (Int.natCast_nonneg p)
      have hsmall := (abs_lt.mp (hlarge v hv)).1
      rw [neg_mul] at ht'
      omega
    · have heq : (2 * (v.1 : ℤ) - v.2.1) * (t : ℤ) =
          (2 * (v.1 : ℤ) - v.2.1) * (u : ℤ) := by omega
      exact_mod_cast mul_left_cancel₀ h heq
  have hcover :
      S.filter (fun t =>
        ∃ v ∈ F, (v.1 : ℤ) * staircase (2 * t) - v.2.1 * (staircase t : ℤ) = v.2.2)
          ⊆ F.biUnion hits := by
    intro t ht
    obtain ⟨hS, v, hF', hEq⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr ⟨v, hF', Finset.mem_filter.mpr ⟨hS, hEq⟩⟩
  calc
    _ ≤ (F.biUnion hits).card := Finset.card_le_card hcover
    _ ≤ ∑ v ∈ F, (hits v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ F, 1 := Finset.sum_le_sum hcard
    _ = F.card := by simp

/-- No finite set of affine equations covers dilation by two up to a small
upper-density exceptional set. -/
theorem staircase_not_comparable : ¬ ComparableRanks staircase := by
  classical
  intro H
  obtain ⟨F, hF, hsmall⟩ := H 2 (by decide) (1 / 4) (by norm_num)
  let bad (t : ℕ) := ∀ v ∈ F,
    (v.1 : ℤ) * staircase (2 * t) - v.2.1 * (staircase t : ℤ) ≠ v.2.2
  let : DecidablePred bad := fun t => Classical.propDecidable (bad t)
  change limsup (frequency bad) atTop < 1 / 4 at hsmall
  have hp : Tendsto (fun k : ℕ => (4 : ℕ) ^ k) atTop atTop := by
    apply StrictMono.tendsto_atTop
    apply strictMono_nat_of_lt_succ
    intro k
    rw [pow_succ]
    have h : 0 < (4 : ℕ) ^ k := by positivity
    omega
  have hhuge : ∀ᶠ k : ℕ in atTop, ∀ v : F, |v.val.2.2| < ((4 ^ k : ℕ) : ℤ) := by
    apply eventually_all.mpr
    intro v
    filter_upwards [hp.eventually (eventually_ge_atTop (|v.val.2.2|.toNat + 1))] with k hk
    omega
  have hcut : Tendsto (fun k : ℕ => 2 * (4 : ℕ)^k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hp.eventually (eventually_ge_atTop a)] with k hk
    omega
  have hfreq : ∃ᶠ N : ℕ in atTop, (1 / 4 : ℝ) ≤ frequency bad N := by
    apply hcut.frequently
    apply Eventually.frequently
    filter_upwards [hhuge, hp.eventually (eventually_ge_atTop (2 * F.card))] with k hk hf
    let p : ℕ := 4 ^ k
    let S := Finset.Ico p (2 * p)
    have hsub : S.filter bad ⊆ (Finset.range (2 * p)).filter bad := by
      intro t ht
      obtain ⟨hS, hb⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hS).2, hb⟩
    have hle : (S.filter (fun t => ¬ bad t)).card ≤ F.card := by
      have heq : S.filter (fun t => ¬ bad t) = S.filter (fun t =>
          ∃ v ∈ F, (v.1 : ℤ) * staircase (2 * t) - v.2.1 * (staircase t : ℤ) = v.2.2) := by
        ext t
        simp only [Finset.mem_filter]
        apply and_congr_right
        intro _
        constructor
        · intro h
          change ¬ (∀ v ∈ F, (v.1 : ℤ) * staircase (2 * t) -
            v.2.1 * (staircase t : ℤ) ≠ v.2.2) at h
          obtain ⟨v, hv⟩ := not_forall.mp h
          obtain ⟨hm, he⟩ := Classical.not_imp.mp hv
          exact ⟨v, hm, not_not.mp he⟩
        · rintro ⟨v, hm, he⟩ h
          exact h v hm he
      rw [heq]
      exact staircase_hit_card F hF (fun v hv => hk ⟨v, hv⟩)
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := bad)
    have hSp : S.card = p := by simp [S]; omega
    have hcount := Finset.card_le_card hsub
    have hhalf : p ≤ 2 * ((Finset.range (2 * p)).filter bad).card := by omega
    have ppos : 0 < p := by dsimp [p]; positivity
    change (1 / 4 : ℝ) ≤ frequency bad (2 * p)
    unfold frequency
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < 2 * p by omega))]
    have hh : (p : ℝ) ≤ 2 * ((Finset.range (2 * p)).filter bad).card := by exact_mod_cast hhalf
    change (1 / 4 : ℝ) * ((2 * p : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_ofNat, show (1 / 4 : ℝ) * (2 * (p : ℝ)) = (p : ℝ) / 2 by ring]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm]
    exact hh
  exact (not_le_of_gt hsmall)
    (le_limsup_of_frequently_le hfreq
      (isBoundedUnder_of_eventually_le (Eventually.of_forall (eventFrequency_le_one bad))))

private def stepWord (L : ℕ) (d : Bool × Fin (L + 1)) : Fin L → Bool :=
  fun i => if i.val < d.2.val then d.1 else !d.1

private theorem staircase_tail_step (L n : ℕ) (hn : 8 * L ≤ n) (hL : 0 < L) :
    (fun i : Fin L => rangeIndicator staircase (n + i.val)) ∈ Set.range (stepWord L) := by
  let k := Nat.log 4 (n / 2)
  let p : ℕ := 4 ^ k
  have hprev : p ≤ n / 2 := Nat.pow_log_le_self 4 (by omega)
  have hnext : n / 2 < 4 * p := by
    have H := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / 2)
    simpa [p, k, pow_succ, Nat.mul_comm] using H
  have hpL : L < p := by omega
  have hleft : 2 * p ≤ n := by omega
  have hright : n < 8 * p := by omega
  by_cases hwindow : n + L ≤ 8 * p
  · refine ⟨(true, ⟨min L (5 * p - n), by omega⟩), ?_⟩
    funext i
    have hr := staircase_range_of_scale (k := k) (n := n + i.val)
      (by omega) (by have := i.isLt; omega)
    have htest : (rangeIndicator staircase (n + i.val) = true) ↔ n + i.val < 5 * p :=
      (rangeIndicator_eq_true_iff _ _).trans hr
    have hi := i.isLt
    by_cases H : i.val < min L (5 * p - n)
    · simp only [stepWord, ite_eq_left H]
      exact (htest.mpr (by omega)).symm
    · simp only [stepWord, ite_eq_right H, Bool.not_true]
      exact (Bool.eq_false_iff.mpr fun h => by have := htest.mp h; omega).symm
  · refine ⟨(false, ⟨min L (8 * p - n), by omega⟩), ?_⟩
    funext i
    have hi := i.isLt
    by_cases H : i.val < min L (8 * p - n)
    · simp only [stepWord, ite_eq_left H]
      refine (Bool.eq_false_iff.mpr fun he => ?_).symm
      have hmem := (rangeIndicator_eq_true_iff _ _).mp he
      have hlt := (staircase_range_of_scale (k := k) (n := n + i.val)
        (by omega) (by omega)).mp hmem
      omega
    · simp only [stepWord, ite_eq_right H, Bool.not_false]
      apply Eq.symm
      apply (rangeIndicator_eq_true_iff _ _).mpr
      have hnext' : 4 ^ (k + 1) = 4 * p := by simp [p, pow_succ, Nat.mul_comm]
      exact (staircase_range_of_scale (k := k + 1) (n := n + i.val)
        (by rw [hnext']; omega) (by rw [hnext']; omega)).mpr
        (by rw [hnext']; omega)

private theorem staircase_complexity (L : ℕ) (hL : 0 < L) :
    factorComplexity (rangeIndicator staircase) L ≤ 10 * (L + 1) := by
  classical
  let early (i : Fin (8 * L)) (j : Fin L) := rangeIndicator staircase (i.val + j.val)
  let S := Set.range early
  let T := Set.range (stepWord L)
  have hcover : factorLanguage (rangeIndicator staircase) L ⊆ S ∪ T := by
    rintro w ⟨n, rfl⟩
    by_cases h : n < 8 * L
    · exact Or.inl ⟨⟨n, h⟩, rfl⟩
    · exact Or.inr (staircase_tail_step L n (by omega) hL)
  have hS : S.ncard ≤ 8 * L := by
    change (Set.range early).ncard ≤ _
    simpa [Set.image_univ] using
      (Set.ncard_image_le (s := (Set.univ : Set (Fin (8 * L)))) (f := early))
  have hT : T.ncard ≤ 2 * (L + 1) := by
    change (Set.range (stepWord L)).ncard ≤ _
    simpa [Set.image_univ] using
      (Set.ncard_image_le (s := (Set.univ : Set (Bool × Fin (L + 1)))) (f := stepWord L))
  change (factorLanguage (rangeIndicator staircase) L).ncard ≤ _
  calc
    _ ≤ (S ∪ T).ncard := Set.ncard_le_ncard hcover (Set.toFinite _)
    _ ≤ S.ncard + T.ncard := Set.ncard_union_le _ _
    _ ≤ 10 * (L + 1) := by omega

private theorem staircase_entropy_bound_tendsto :
    Tendsto (fun L : ℕ => Real.log (10 * ((L : ℝ) + 1)) / (L : ℝ)) atTop (𝓝 0) := by
  have hrecip (c : ℝ) : Tendsto (fun L : ℕ => c / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hlog : Tendsto (fun L : ℕ => Real.log ((L : ℝ) + 1) / ((L : ℝ) + 1))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun L : ℕ => 1 + (1 : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hrecip 1)
  have H := (hrecip (Real.log 10)).add (hlog.mul hratio)
  simp only [zero_mul, add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hp : 0 < (L : ℝ) + 1 := by positivity
  rw [Real.log_mul (by norm_num) hp.ne']
  field_simp

/-- The staircase mask has sublinear block entropy because its long runs
give only linearly many factors of any given length. -/
theorem staircase_conditionFour : ConditionFour staircase := by
  apply (completelyDeterministic_iff _).mpr
  intro ε hε
  obtain ⟨L, hL, hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (staircase_entropy_bound_tendsto.eventually
      (Iio_mem_nhds hε))).exists
  refine ⟨L, hL, ?_⟩
  let x := rangeIndicator staircase
  let U := fun N => finiteLawEntropy (empiricalLaw x N L) / (L : ℝ)
  have hpos : 0 < L := by omega
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hpos
  have hbound : ∀ᶠ N : ℕ in atTop, U N ≤ Real.log (10 * ((L : ℝ) + 1)) / L := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    apply (div_le_div_iff_of_pos_right hLp).mpr
    apply (empiricalLaw_entropy_le_log_factorComplexity x (by omega : 0 < N) L).trans
    apply Real.log_le_log
    · exact_mod_cast factorComplexity_pos x L
    · exact_mod_cast staircase_complexity L hpos
  have hnonneg : ∀ᶠ N : ℕ in atTop, 0 ≤ U N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact div_nonneg (finiteLawEntropy_nonneg _ (empiricalLaw_nonneg _ _ _)
      (empiricalLaw_sum_eq_one x (by omega : 0 < N) L)) hLp.le
  exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hnonneg)
    hbound).trans_lt hsmall

/-- The completely deterministic witness in the first clause of the
affine-order separation theorem. -/
theorem exists_cd_incomparable :
    ∃ e, StrictMono e ∧ HasLinearGrowth e ∧ ConditionFour e ∧ ¬ ComparableRanks e :=
  ⟨staircase, staircase_strictMono, staircase_linearGrowth, staircase_conditionFour,
    staircase_not_comparable⟩

end Agafonov.Algthermo.Order
