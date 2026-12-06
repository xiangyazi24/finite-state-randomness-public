module
public import Agafonov.FSD.RegularEntropy.RegularCovers
public import Agafonov.FSD.BHVEntropyDimension
public import Agafonov.Kamae1973.SectionFiveFactorEntropy
@[expose] public section

/-!
# Finite-state strong dimension of regular covers

Bourke, Hitchcock and Vinodchandran (2005), Theorem 3.5. Within a
regular everywhere cover, all blocks belong to a bounded union of
translated language layers. Apply the entropy support bound and the
uniform block-entropy characterization from their Theorem 5.9.
-/

namespace Agafonov.FSD.RegularEntropy

open FSD FSD.BHV Filter Topology
open scoped BigOperators

noncomputable section

private theorem aligned_rate_le (S : Sequence) (l : ℕ) :
    lowerBlockRate S l ≤ upperBlockRate S l := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop
      (fun n => (empiricalBlockLaw (encodeBit ∘ S) l n).entropyBits) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (empirical_entropy_bounds S l n).1)
  have hhi : IsBoundedUnder (· ≤ ·) atTop
      (fun n => (empiricalBlockLaw (encodeBit ∘ S) l n).entropyBits) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (empirical_entropy_bounds S l n).2)
  exact div_le_div_of_nonneg_right (liminf_le_limsup hhi hlo) (by positivity)

private theorem upperClassRate_nonneg (X : Set Sequence) (l : ℕ) :
    0 ≤ ⨆ S : X, upperBlockRate S.val (l + 1) :=
  Real.iSup_nonneg (f := fun S : X => upperBlockRate S.val (l + 1))
    (fun S => (block_rate_bounds S.val (l + 1) (Nat.succ_pos l)).2.1)

private theorem upperClassRate_bdd (X : Set Sequence) :
    BddBelow (Set.range (fun l : ℕ => ⨆ S : X, upperBlockRate S.val (l + 1))) :=
  ⟨0, Set.forall_mem_range.mpr (upperClassRate_nonneg X)⟩

private theorem lowerClassRate_le_upper (X : Set Sequence) (l : ℕ) :
    (⨆ S : X, lowerBlockRate S.val (l + 1)) ≤ ⨆ S : X, upperBlockRate S.val (l + 1) := by
  have hb : BddAbove (Set.range (fun S : X => upperBlockRate S.val (l + 1))) :=
    ⟨1, Set.forall_mem_range.mpr (fun S => (block_rate_bounds S.val (l + 1) (Nat.succ_pos l)).2.2)⟩
  exact Real.iSup_le (fun S : X => (aligned_rate_le S.val (l + 1)).trans (le_ciSup hb S))
    (upperClassRate_nonneg X l)

/-- Ordinary finite-state dimension is at most strong finite-state dimension (BHV §2). -/
theorem dimension_le_strongDimension (X : Set Sequence) : dimension X ≤ strongDimension X := by
  have hb : BddBelow (Set.range (fun l : ℕ => ⨆ S : X, lowerBlockRate S.val (l + 1))) :=
    ⟨0, Set.forall_mem_range.mpr fun l => Real.iSup_nonneg (fun S : X =>
      (block_rate_bounds S.val (l + 1) (Nat.succ_pos l)).1.1)⟩
  calc
    dimension X = (⨅ l : ℕ, ⨆ S : X, lowerBlockRate S.val (l + 1)) :=
      (classDimensionBlockEntropy_holds X).1
    _ ≤ (⨅ l : ℕ, ⨆ S : X, upperBlockRate S.val (l + 1)) :=
      ciInf_mono hb (lowerClassRate_le_upper X)
    _ = strongDimension X := (classDimensionBlockEntropy_holds X).2.symm

private theorem empirical_mem_support (S : Sequence) (A : Set Word) (l n : ℕ)
    (hA : ∀ i, window S i l ∈ A) (j : Fin (Fintype.card (Fin l → Fin 2)))
    (hj : (empiricalBlockLaw (encodeBit ∘ S) l n).prob j ≠ 0) :
    ∃ w : WordLayer A l, (w.val.val.map encodeBit) = List.ofFn (blockWordEquiv 2 l j) := by
  let v := List.ofFn (blockWordEquiv 2 l j)
  have hcount : stepBlockCount (encodeBit ∘ S) v l 0 (n + 1) ≠ 0 := by
    intro h
    apply hj
    change (stepBlockCount (encodeBit ∘ S) v l 0 (n + 1) : ℝ) / ((n : ℝ) + 1) = 0
    rw [h, Nat.cast_zero, zero_div]
  have hocc : ∃ i, prefixList (fun a => encodeBit (S (i + a))) l = v := by
    by_contra! h
    apply hcount
    unfold stepBlockCount
    apply Finset.sum_eq_zero
    intro i _
    have hi := h (0 + i * l)
    simp only [blockIndicator, v, List.length_ofFn, Function.comp_apply, beq_iff_eq,
      ite_eq_right hi]
  obtain ⟨i, hi⟩ := hocc
  refine ⟨⟨⟨window S i l, hA i⟩, by simp [window]⟩, ?_⟩
  simpa only [window, List.map_ofFn, Function.comp_def, prefixList] using hi

private theorem upperBlockRate_le_logCount (S : Sequence) (A : Set Word) (l : ℕ)
    (hA : ∀ i, window S i l ∈ A) :
    upperBlockRate S l ≤ Real.logb 2 (languageCount A l : ℝ) / (l : ℝ) := by
  classical
  let support : Set (Fin (Fintype.card (Fin l → Fin 2))) :=
    {j | ∃ w : WordLayer A l, w.val.val.map encodeBit = List.ofFn (blockWordEquiv 2 l j)}
  let f (j : support) : WordLayer A l := j.property.choose
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply (blockWordEquiv 2 l).injective
    apply List.ofFn_inj.mp
    exact i.property.choose_spec.symm.trans
      ((congrArg (fun w : WordLayer A l => w.val.val.map encodeBit) hij).trans
        j.property.choose_spec)
  have hc : support.ncard ≤ languageCount A l := by
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_wordLayer] using
      Fintype.card_le_of_injective f hf
  have bound (n : ℕ) :
      (empiricalBlockLaw (encodeBit ∘ S) l n).entropyBits ≤
        Real.logb 2 (languageCount A l : ℝ) := by
    let P := empiricalBlockLaw (encodeBit ∘ S) l n
    have hP := Kamae1973.finiteLawEntropy_le_log_ncard_of_support P.prob support
      (Set.toFinite support) P.nonneg P.sum_eq_one (empirical_mem_support S A l n hA)
    have hne : support.Nonempty := by
      by_contra h
      apply (one_ne_zero : (1 : ℝ) ≠ 0)
      rw [← P.sum_eq_one]
      apply Finset.sum_eq_zero
      intro j _
      by_contra hj
      exact h ⟨j, empirical_mem_support S A l n hA j hj⟩
    have hp : (0 : ℝ) < support.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite support)).mpr hne
    have hcast : (support.ncard : ℝ) ≤ (languageCount A l : ℝ) := by exact_mod_cast hc
    have hlog := Real.log_le_log hp hcast
    unfold LetterDistribution.entropyBits Real.logb
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    simp only [finiteLawEntropy, Real.negMulLog, neg_mul, Finset.sum_neg_distrib] at hP
    exact hP.trans hlog
  unfold upperBlockRate upperBlockEntropy
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact limsup_le_of_le
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun n => (empiricalBlockLaw (encodeBit ∘ S) l n).entropyBits_nonneg))).isCobounded_flip
    (Eventually.of_forall bound)

private theorem count_union {Q : Type} [Fintype Q] (A : Q → Set Word) (l : ℕ) :
    languageCount {w | ∃ q, w ∈ A q} l ≤ ∑ q, languageCount (A q) l := by
  classical
  let f (w : WordLayer {w | ∃ q, w ∈ A q} l) : Σ q, WordLayer (A q) l :=
    ⟨w.val.property.choose, ⟨⟨w.val.val, w.val.property.choose_spec⟩, w.property⟩⟩
  have hf : Function.Injective f := by
    intro w v h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : Σ q, WordLayer (A q) l => x.2.val.val) h))
  simpa only [card_wordLayer, Fintype.card_sigma] using Fintype.card_le_of_injective f hf

private theorem count_from_reached {A : Set Word} (M : Readout Bool Bool)
    (hM : ∀ w, w ∈ A ↔ M.eval w = true) (w : Word) (l : ℕ) :
    languageCount {v | M.label (v.foldl M.step (w.foldl M.step M.start)) = true} l ≤
      languageCount A (w.length + l) := by
  let L : Set Word := {v | M.label (v.foldl M.step (w.foldl M.step M.start)) = true}
  let f (v : WordLayer L l) : WordLayer A (w.length + l) :=
    ⟨⟨w ++ v.val.val, (hM _).mpr (by
        have hv : M.label (v.val.val.foldl M.step (w.foldl M.step M.start)) = true :=
          v.val.property
        simpa only [Readout.eval, List.foldl_append] using hv)⟩,
      by rw [List.length_append, v.property]⟩
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (Subtype.ext (List.append_cancel_left
      (congrArg (fun x : WordLayer A (w.length + l) => x.val.val) h)))
  simpa only [card_wordLayer] using Fintype.card_le_of_injective f hf

private theorem exists_window_support_of_regular {A : Set Word} {X : Set Sequence}
    (hreg : IsRegular A) (hX : X ⊆ everywhereClass A) {s : ℝ} (hs : languageEntropy A < s) :
    ∃ (B : Set Word) (C : ℝ),
      0 < C ∧ (∀ S ∈ X, ∀ i l, window S i l ∈ B) ∧
        ∀ᶠ l : ℕ in atTop, (languageCount B l : ℝ) ≤ C * (2 : ℝ) ^ (s * (l : ℝ)) := by
  classical
  obtain ⟨M, hM⟩ := hreg
  let Q := {q : Fin M.states // ∃ w : Word, w.foldl M.step M.start = q}
  let w (q : Q) := q.property.choose
  have hw (q : Q) : (w q).foldl M.step M.start = q.val := q.property.choose_spec
  let A' (q : Q) : Set Word := {u | M.label (u.foldl M.step q.val) = true}
  let B : Set Word := {u | ∃ q, u ∈ A' q}
  let C : ℝ := 1 + ∑ q : Q, (2 : ℝ) ^ (s * ((w q).length : ℝ))
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg
    (fun _ _ => Real.rpow_nonneg (by norm_num) _))
  refine ⟨B, C, zero_lt_one.trans_le hC, ?_, ?_⟩
  · intro S hS i l
    let q : Q := ⟨(pref S i).foldl M.step M.start, pref S i, rfl⟩
    refine ⟨q, ?_⟩
    have hm := (hM _).mp (hX hS (i + l))
    change M.label ((window S i l).foldl M.step ((pref S i).foldl M.step M.start)) = true
    simpa only [pref_add_window, Readout.eval, List.foldl_append] using hm
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_count_le_rpow hs)
    apply eventually_atTop.mpr
    refine ⟨N, fun l hl => ?_⟩
    calc
      _ ≤ ∑ q : Q, (languageCount (A' q) l : ℝ) := by exact_mod_cast count_union A' l
      _ ≤ ∑ q : Q, (2 : ℝ) ^ (s * (((w q).length + l : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro q _
        have hq := count_from_reached M hM (w q) l
        rw [hw q] at hq
        have hcast : (languageCount (A' q) l : ℝ) ≤ (languageCount A ((w q).length + l) : ℝ) :=
          Nat.cast_le.mpr hq
        exact hcast.trans (hN _ (hl.trans (Nat.le_add_left _ _)))
      _ ≤ _ := by
        simp only [Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Finset.sum_mul, C]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg (by norm_num) _)

private theorem strongDimension_le_of_window_support {X : Set Sequence} {B : Set Word} {s : ℝ}
    (hs : 0 ≤ s) (hB : ∀ S ∈ X, ∀ i l, window S i l ∈ B) {C : ℝ} (hC : 0 < C)
    (hg : ∀ᶠ l : ℕ in atTop, (languageCount B l : ℝ) ≤ C * (2 : ℝ) ^ (s * (l : ℝ))) :
    strongDimension X ≤ s := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  have hT := tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 C)
  obtain ⟨l, hgl, hl1, hlt⟩ := (hg.and
    ((eventually_ge_atTop 1).and (hT.eventually (eventually_lt_nhds (sub_pos.mpr ht))))).exists
  have hlog : Real.logb 2 (languageCount B l : ℝ) / (l : ℝ) ≤ t := by
    by_cases hzero : languageCount B l = 0
    · simpa only [hzero, Nat.cast_zero, Real.logb_zero, zero_div] using hs.trans ht.le
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast Nat.pos_of_ne_zero hzero) hgl
    rw [Real.logb_mul hC.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hle
    have hpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hh := div_le_div_of_nonneg_right hle hpos.le
    rw [add_div, mul_div_cancel_right₀ _ hpos.ne'] at hh
    exact hh.trans (by linarith)
  have hsup : (⨆ S : X, upperBlockRate S.val l) ≤ t :=
    Real.iSup_le (fun S : X =>
      (upperBlockRate_le_logCount S.val B l (fun i => hB S.val S.property i l)).trans hlog)
      (hs.trans ht.le)
  calc
    strongDimension X = (⨅ k : ℕ, ⨆ S : X, upperBlockRate S.val (k + 1)) :=
      (classDimensionBlockEntropy_holds X).2
    _ ≤ (⨆ S : X, upperBlockRate S.val ((l - 1) + 1)) :=
      ciInf_le (upperClassRate_bdd X) (l - 1)
    _ ≤ t := by simpa only [Nat.sub_add_cancel hl1] using hsup

/-- The strong dimension of a class covered everywhere by a regular language is at most
the language entropy (BHV Theorem 3.5). -/
theorem strongDimension_le_of_everywhere_regular {A : Set Word} {X : Set Sequence}
    (hreg : IsRegular A) (hX : X ⊆ everywhereClass A) :
    strongDimension X ≤ languageEntropy A := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  obtain ⟨B, C, hC, hB, hg⟩ := exists_window_support_of_regular hreg hX hs
  exact strongDimension_le_of_window_support ((languageEntropy_bounds A).1.trans hs.le) hB hC hg


end
end Agafonov.FSD.RegularEntropy

namespace Agafonov.FSD.BHV

open Agafonov.FSD.RegularEntropy

/-- Regular entropy bounds finite-state strong dimension (BHV Theorem 3.5). -/
theorem strongDimensionLeRegularEntropy_holds : strongDimensionLeRegularEntropyStatement := by
  intro X
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  obtain ⟨A, ha, hx, hlt⟩ := exists_regular_cover_of_entropy_lt hs
  have h := strongDimension_le_of_everywhere_regular (isRegular_prefixClosure ha)
    (hx.trans (infinitelyOften_subset_everywhere_prefixClosure A))
  rw [← regularPrefixEntropy_holds A ha] at h
  exact h.trans hlt.le


end Agafonov.FSD.BHV
