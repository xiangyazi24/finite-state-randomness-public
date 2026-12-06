module
public import Agafonov.FSD.StatementsBHV
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section

/-!
# Exponential growth of binary languages

The exponential summability threshold of Bourke, Hitchcock and Vinodchandran
(2005), Lemma 2.2, and count estimates for their Lemma 4.2.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter Topology
open scoped Classical

noncomputable section

/-- The length-`n` layer of a binary language is a finite type (BHV §2.2). -/
def WordLayer (A : Set Word) (n : ℕ) := {w : A // w.val.length = n}

def layerEquiv (A : Set Word) (n : ℕ) :
    ↥(Finset.univ.filter (fun f : Fin n → Bool => List.ofFn f ∈ A)) ≃ WordLayer A n :=
  Equiv.ofBijective
    (fun f => ⟨⟨List.ofFn f.val, (Finset.mem_filter.mp f.property).2⟩, List.length_ofFn⟩)
    (by
      constructor
      · intro f g h
        exact Subtype.ext (List.ofFn_inj.mp (congrArg (fun w : WordLayer A n => w.val.val) h))
      · rintro ⟨⟨w, hw⟩, hlen⟩
        change w.length = n at hlen
        subst n
        refine ⟨⟨w.get, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
        · simpa only [List.ofFn_get] using hw
        · exact Subtype.ext (Subtype.ext (List.ofFn_get w)))

/-- Finiteness of a length layer follows from its tuple representation (BHV §2.2). -/
noncomputable instance (A : Set Word) (n : ℕ) : Fintype (WordLayer A n) :=
  Fintype.ofEquiv _ (layerEquiv A n)

/-- Cardinality of the length layer agrees with the frozen language count (BHV §2.2). -/
@[simp] theorem card_wordLayer (A : Set Word) (n : ℕ) :
    Fintype.card (WordLayer A n) = languageCount A n := by
  rw [← Fintype.card_congr (layerEquiv A n), Fintype.card_coe]
  rfl

/-- Every layer contains at most all the binary words of its length (BHV §2.2). -/
theorem languageCount_le_full (A : Set Word) (n : ℕ) : languageCount A n ≤ 2 ^ n := by
  unfold languageCount
  exact (Finset.card_filter_le _ _).trans
    (by simp)

private theorem log_count_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

/-- The normalized log count at a positive length is between zero and one (BHV §2.2). -/
theorem logCount_bounds (A : Set Word) (n : ℕ) :
    0 ≤ Real.logb 2 (languageCount A (n + 1) : ℝ) / ((n : ℝ) + 1) ∧
    Real.logb 2 (languageCount A (n + 1) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨div_nonneg (log_count_nonneg _) hn.le, (div_le_one hn).mpr ?_⟩
  by_cases hc : languageCount A (n + 1) = 0
  · simpa [hc] using hn.le
  have hle : (languageCount A (n + 1) : ℝ) ≤ (2 : ℝ) ^ (n + 1 : ℕ) := by
    exact_mod_cast languageCount_le_full A (n + 1)
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast Nat.pos_of_ne_zero hc) hle
  simpa only [← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1), Nat.cast_add, Nat.cast_one] using h

/-- Binary language entropy lies in the unit interval (BHV §2.2). -/
theorem languageEntropy_bounds (A : Set Word) :
    0 ≤ languageEntropy A ∧ languageEntropy A ≤ 1 := by
  have hlo := Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).1)
  have hhi := Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).2)
  exact ⟨le_limsup_of_frequently_le hlo.frequently (isBoundedUnder_of_eventually_le hhi),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hlo).isCobounded_flip hhi⟩

private theorem count_le_rpow_of_log_le (A : Set Word) (n : ℕ) (s : ℝ)
    (h : Real.logb 2 (languageCount A n : ℝ) ≤ s) :
    (languageCount A n : ℝ) ≤ (2 : ℝ) ^ s := by
  by_cases hz : languageCount A n = 0
  · simp only [hz, Nat.cast_zero]
    positivity
  exact (Real.logb_le_iff_le_rpow (by norm_num)
    (by exact_mod_cast Nat.pos_of_ne_zero hz)).mp h

/-- Above the entropy, the corresponding exponential eventually bounds every layer (BHV §2.2). -/
theorem eventually_count_le_rpow {A : Set Word} {s : ℝ} (h : languageEntropy A < s) :
    ∀ᶠ n : ℕ in atTop, (languageCount A n : ℝ) ≤ (2 : ℝ) ^ (s * (n : ℝ)) := by
  have hb := isBoundedUnder_of_eventually_le
    (Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).2))
  have he := eventually_atTop.mp (eventually_lt_of_limsup_lt h hb)
  obtain ⟨N, hN⟩ := he
  apply eventually_atTop.mpr
  refine ⟨N + 1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    apply count_le_rpow_of_log_le
    have hlog := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
      (hN n (by omega))
    simpa only [Nat.cast_succ] using hlog.le

/-- An exponential lower bound on arbitrarily late layers bounds the entropy (BHV Lemma 4.2). -/
theorem le_languageEntropy_of_frequent_count {A : Set Word} {s : ℝ}
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
       (2 : ℝ) ^ (s * (n : ℝ)) ≤ (languageCount A n : ℝ)) :
    s ≤ languageEntropy A := by
  have hb := isBoundedUnder_of_eventually_le
    (Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).2))
  apply le_limsup_of_frequently_le _ hb
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hc⟩ := h (N + 1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n, by omega, ?_⟩
    have hp : (0 : ℝ) < (languageCount A (n + 1) : ℝ) :=
      (Real.rpow_pos_of_pos (by norm_num) _).trans_le hc
    apply (le_div_iff₀ (by positivity)).mpr
    have ht := (Real.le_logb_iff_rpow_le (by norm_num) hp).mpr hc
    simpa only [Nat.cast_succ] using ht

/-- A uniform log-count bound on all sufficiently late layers bounds the entropy (BHV §2.2). -/
theorem languageEntropy_le_of_eventual_logCount (A : Set Word) {s : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (languageCount A (n + 1) : ℝ) / ((n : ℝ) + 1) ≤ s) :
    languageEntropy A ≤ s :=
  limsup_le_of_le (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).1))).isCobounded_flip h

/-- Grouping the word weights by length gives the layer series (BHV Lemma 2.2). -/
theorem summable_wordWeight_iff (A : Set Word) (s : ℝ) :
    Summable (fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ))) ↔
      Summable (fun n : ℕ => (languageCount A n : ℝ) * (2 : ℝ) ^ (-s * (n : ℝ))) := by
  let layer (n : ℕ) : Set A := {w | w.val.length = n}
  have hp (w : A) : ∃! n, w ∈ layer n := ⟨w.val.length, rfl, fun _ hn => hn.symm⟩
  have h := summable_partition
    (f := fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ))) (fun _ => by positivity) hp
  rw [h]
  have he (n : ℕ) :
      (∑' w : layer n, (2 : ℝ) ^ (-s * (w.val.val.length : ℝ))) =
         (languageCount A n : ℝ) * (2 : ℝ) ^ (-s * (n : ℝ)) := by
    change (∑' w : WordLayer A n, (2 : ℝ) ^ (-s * (w.val.val.length : ℝ))) = _
    simp only [show ∀ w : WordLayer A n, w.val.val.length = n from fun w => w.property,
      tsum_fintype, Finset.sum_const, Finset.card_univ, card_wordLayer, nsmul_eq_mul]
  have hf (n : ℕ) : Summable (fun w : layer n =>
      (2 : ℝ) ^ (-s * (w.val.val.length : ℝ))) := by
    change Summable (fun w : WordLayer A n => (2 : ℝ) ^ (-s * (w.val.val.length : ℝ)))
    exact Summable.of_finite
  simp only [hf, he, forall_const, true_and]

/-- Every exponent strictly above the entropy gives a summable word weight (BHV Lemma 2.2). -/
theorem summable_wordWeight_of_entropy_lt {A : Set Word} {s : ℝ}
    (hs : languageEntropy A < s) :
    Summable (fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ))) := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_count_le_rpow ht)
  rw [summable_wordWeight_iff, ← summable_nat_add_iff N]
  have hg := summable_geometric_of_lt_one
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (t - s))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hts))
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_nat_add_iff N).2 hg)
  intro n
  calc
    _ ≤ (2 : ℝ) ^ (t * ((n + N : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-s * ((n + N : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (hN _ (by omega)) (by positivity)
    _ = ((2 : ℝ) ^ (t - s)) ^ (n + N) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring

/-- A nonnegative summable exponent cannot lie below the entropy (BHV Lemma 2.2). -/
theorem languageEntropy_le_of_summable_wordWeight {A : Set Word} {s : ℝ}
    (hs : 0 ≤ s) (h : Summable (fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ)))) :
    languageEntropy A ≤ s := by
  by_contra! hlt
  have hf := frequently_lt_of_lt_limsup
    (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (f := atTop) (fun n => (logCount_bounds A n).1))).isCobounded_flip hlt
  have hzero := ((summable_wordWeight_iff A s).mp h).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually (eventually_lt_nhds zero_lt_one))
  obtain ⟨n, hn, hc⟩ := frequently_atTop.mp hf N
  have hlog := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hc
  have hpos : (0 : ℝ) < (languageCount A (n + 1) : ℝ) := by
    by_contra! hz
    have h0 : (languageCount A (n + 1) : ℝ) = 0 := le_antisymm hz (by positivity)
    rw [h0, Real.logb_zero] at hlog
    exact (not_lt_of_ge (mul_nonneg hs (by positivity))) hlog
  have hr := (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).mp hlog
  have hge : (1 : ℝ) ≤
      (languageCount A (n + 1) : ℝ) * (2 : ℝ) ^ (-s * (((n + 1 : ℕ) : ℝ))) := by
    calc
      1 = (2 : ℝ) ^ (s * ((n : ℝ) + 1)) *
          (2 : ℝ) ^ (-s * ((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by norm_num), show s * ((n : ℝ) + 1) +
          -s * ((n : ℝ) + 1) = 0 by ring, Real.rpow_zero]
      _ ≤ _ := by
        simpa only [Nat.cast_succ] using mul_le_mul_of_nonneg_right hr.le
          (show 0 ≤ (2 : ℝ) ^ (-s * ((n : ℝ) + 1)) by positivity)
  exact not_lt_of_ge hge (hN _ (by omega))


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Language entropy is the nonnegative abscissa of word-weight summability (BHV Lemma 2.2). -/
theorem entropyAbscissa_holds : entropyAbscissaStatement := by
  intro A
  let E := {s : ℝ | 0 ≤ s ∧ Summable (fun w : A => (2 : ℝ) ^ (-s * (w.val.length : ℝ)))}
  have hb : BddBelow E := ⟨0, fun _ hs => hs.1⟩
  have hm {s : ℝ} (h : languageEntropy A < s) : s ∈ E :=
    ⟨(languageEntropy_bounds A).1.trans h.le, summable_wordWeight_of_entropy_lt h⟩
  have hne : E.Nonempty := ⟨languageEntropy A + 1, hm (lt_add_one _)⟩
  apply le_antisymm
  · exact le_csInf hne (fun _ hs => languageEntropy_le_of_summable_wordWeight hs.1 hs.2)
  · exact le_of_forall_gt_imp_ge_of_dense (fun s hs => csInf_le hb (hm hs))


end Agafonov.FSD.BHV
