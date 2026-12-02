import Agafonov.FSD.BHVMachineCompression
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Log loss and compression for sequence classes

Bourke, Hitchcock and Vinodchandran (2005), Theorem 5.5. Uniform
finite-word conversions compare the lower and upper rates. Each
comparison uses one machine on all the sequences in the class.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped ENNReal

noncomputable section

private def lossSample (P : Predictor) (S : Sequence) (n : ℕ) : ℝ≥0∞ :=
  P.logLoss (pref S (n + 1)) / ((n : ℝ≥0∞) + 1)

private theorem lims_ofReal {f : ℕ → ℝ} {M : ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ M) :
    liminf (fun n => ENNReal.ofReal (f n)) atTop = ENNReal.ofReal (liminf f atTop) ∧
      limsup (fun n => ENNReal.ofReal (f n)) atTop = ENNReal.ofReal (limsup f atTop) := by
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hf n).1)
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hf n).2)
  have hm : Monotone ENNReal.ofReal := fun _ _ h => ENNReal.ofReal_le_ofReal h
  exact ⟨(hm.map_limsInf_of_continuousAt (F := map f atTop)
      ENNReal.continuous_ofReal.continuousAt hu.isCobounded_flip hl).symm,
    (hm.map_limsSup_of_continuousAt (F := map f atTop)
      ENNReal.continuous_ofReal.continuousAt hu hl.isCobounded_flip).symm⟩

private theorem compressorRate_ofReal (C : Compressor) (S : Sequence) :
    liminf (fun n => ENNReal.ofReal (prefixRatio C S n)) atTop = ENNReal.ofReal (C.ratio S) ∧
      limsup (fun n => ENNReal.ofReal (prefixRatio C S n)) atTop = ENNReal.ofReal (upperRatio C S) := by
  obtain ⟨hi, hs⟩ := lims_ofReal (fun n => compressor_prefixRatio_bounds C S (n + 1))
  change _ = ENNReal.ofReal (liminf (C.prefixRatio S) atTop) ∧ _ = _
  rw [liminf_nat_add] at hi
  exact ⟨hi, hs⟩

private theorem ofReal_div_succ (a : ℝ) (n : ℕ) :
    ENNReal.ofReal (a / ((n + 1 : ℕ) : ℝ)) =
      ENNReal.ofReal a / ((n : ℝ≥0∞) + 1) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)),
    ENNReal.ofReal_natCast, Nat.cast_succ]

private theorem compressor_rates_of_predictor (P : FinitePredictor) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Compressor, C.IL ∧ ∀ S : Sequence,
      ENNReal.ofReal (C.ratio S) ≤ P.predictor.lowerLoss S + ENNReal.ofReal ε ∧
        ENNReal.ofReal (upperRatio C S) ≤ P.predictor.upperLoss S + ENNReal.ofReal ε := by
  obtain ⟨C, hC, hb⟩ := exists_compressor_of_predictor P hε
  refine ⟨C, hC, fun S => ?_⟩
  let f (n : ℕ) := ENNReal.ofReal (prefixRatio C S n)
  let u := lossSample P.predictor S
  let e := ENNReal.ofReal ε
  have h (n : ℕ) : f n ≤ u n + e := by
    let w := pref S (n + 1)
    have hw : w.length = n + 1 := prefix_length S (n + 1)
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have he : ENNReal.ofReal (ε * (w.length : ℝ)) / ((n : ℝ≥0∞) + 1) = e := by
      rw [← ofReal_div_succ, hw, mul_div_cancel_right₀ _ hn.ne']
    have hh := ENNReal.div_le_div_right (hb w) ((n : ℝ≥0∞) + 1)
    change ENNReal.ofReal ((C.encode w).length / ((n + 1 : ℕ) : ℝ)) ≤
      P.predictor.logLoss w / ((n : ℝ≥0∞) + 1) + e
    rw [ofReal_div_succ, ENNReal.ofReal_natCast, ← he, ← ENNReal.add_div]
    exact hh
  obtain ⟨hi, hs⟩ := compressorRate_ofReal C S
  change ENNReal.ofReal (C.ratio S) ≤ liminf u atTop + e ∧
    ENNReal.ofReal (upperRatio C S) ≤ limsup u atTop + e
  rw [← hi, ← hs, ← liminf_add_const atTop u e (by isBoundedDefault) (by isBoundedDefault),
    ← limsup_add_const atTop u e (by isBoundedDefault) (by isBoundedDefault)]
  exact ⟨liminf_le_liminf (Eventually.of_forall h), limsup_le_limsup (Eventually.of_forall h)⟩

private theorem predictor_rates_of_compressor (C : Compressor) (hC : C.IL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : FinitePredictor, ∀ S : Sequence,
      P.predictor.lowerLoss S ≤ ENNReal.ofReal (C.ratio S + ε) ∧
        P.predictor.upperLoss S ≤ ENNReal.ofReal (upperRatio C S + ε) := by
  obtain ⟨P, K, _, hb⟩ := exists_predictor_of_compressor C hC (half_pos hε)
  refine ⟨P, fun S => ?_⟩
  let f (n : ℕ) := ENNReal.ofReal (prefixRatio C S n)
  let u := lossSample P.predictor S
  let e := ENNReal.ofReal ε
  have hK := (tendsto_const_div_atTop_nhds_zero_nat K).comp (tendsto_add_atTop_nat 1)
  have h : ∀ᶠ n in atTop, u n ≤ f n + e := by
    filter_upwards [hK.eventually (eventually_lt_nhds (half_pos hε))] with n hn
    let w := pref S (n + 1)
    have hw : w.length = n + 1 := prefix_length S (n + 1)
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have he : ((C.encode w).length + ε / 2 * (w.length : ℝ) + K) /
        ((n + 1 : ℕ) : ℝ) ≤ prefixRatio C S n + ε := by
      change K / ((n + 1 : ℕ) : ℝ) < ε / 2 at hn
      rw [hw, add_div, add_div, mul_div_cancel_right₀ _ hN.ne']
      change _ / _ + ε / 2 + K / ((n + 1 : ℕ) : ℝ) ≤ _ / _ + ε
      linarith only [hn]
    have hh := ENNReal.div_le_div_right (hb w) ((n : ℝ≥0∞) + 1)
    rw [← ofReal_div_succ] at hh
    have hh' := hh.trans (ENNReal.ofReal_le_ofReal he)
    have h0 : 0 ≤ prefixRatio C S n := (compressor_prefixRatio_bounds C S (n + 1)).1
    rw [ENNReal.ofReal_add h0 hε.le] at hh'
    exact hh'
  obtain ⟨hi, hs⟩ := compressorRate_ofReal C S
  have hr := compressor_rates_bounded C S
  change liminf u atTop ≤ ENNReal.ofReal (C.ratio S + ε) ∧
    limsup u atTop ≤ ENNReal.ofReal (upperRatio C S + ε)
  rw [ENNReal.ofReal_add hr.1.1 hε.le, ENNReal.ofReal_add hr.2.1 hε.le,
    ← hi, ← hs, ← liminf_add_const atTop f e (by isBoundedDefault) (by isBoundedDefault),
    ← limsup_add_const atTop f e (by isBoundedDefault) (by isBoundedDefault)]
  exact ⟨liminf_le_liminf h, limsup_le_limsup h⟩

private theorem class_comparison {A P C : Type*} [Nonempty C]
    (p : P → A → ℝ≥0∞) (r : C → A → ℝ)
    (hlo : ∀ c x, 0 ≤ r c x) (hhi : ∀ c, BddAbove (Set.range (r c)))
    (hc : ∀ q ε, 0 < ε → ∃ c, ∀ x, ENNReal.ofReal (r c x) ≤ p q x + ENNReal.ofReal ε)
    (hp : ∀ c ε, 0 < ε → ∃ q, ∀ x, p q x ≤ ENNReal.ofReal (r c x + ε)) :
    (⨅ q, ⨆ x, p q x).toReal = (⨅ c, ⨆ x, r c x) := by
  classical
  by_cases hn : Nonempty A
  · letI : Nonempty A := hn
    obtain ⟨a⟩ := hn
    let R (c : C) := ⨆ x, r c x
    let D : ℝ≥0∞ := ⨅ q, ⨆ x, p q x
    have hR (c : C) : 0 ≤ R c := (hlo c a).trans (le_ciSup (hhi c) a)
    have hb : BddBelow (Set.range R) := ⟨0, Set.forall_mem_range.mpr hR⟩
    have hD (c : C) (ε : ℝ) (hε : 0 < ε) : D ≤ ENNReal.ofReal (R c + ε) := by
      obtain ⟨q, hq⟩ := hp c ε hε
      exact (iInf_le _ q).trans (iSup_le fun x =>
        (hq x).trans (ENNReal.ofReal_le_ofReal (add_le_add (le_ciSup (hhi c) x) le_rfl)))
    have hfin : D ≠ ∞ := ((hD (Classical.choice (inferInstance : Nonempty C)) 1 one_pos).trans_lt
      ENNReal.ofReal_lt_top).ne
    change D.toReal = ⨅ c, R c
    apply le_antisymm
    · apply le_ciInf
      intro c
      apply le_of_forall_pos_le_add
      intro ε hε
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD c ε hε)).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg (hR c) hε.le))
    · apply le_of_forall_pos_le_add
      intro ε hε
      have ht : D < ENNReal.ofReal (D.toReal + ε / 2) := by
        calc
          D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hfin).symm
          _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
            (lt_add_of_pos_right _ (half_pos hε))
      obtain ⟨q, hq⟩ := iInf_lt_iff.mp ht
      obtain ⟨c, h⟩ := hc q (ε / 2) (half_pos hε)
      apply (ciInf_le hb c).trans
      apply ciSup_le
      intro x
      have hx := (h x).trans (add_le_add ((le_iSup (p q) x).trans hq.le) le_rfl)
      rw [← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg (half_pos hε).le)
        (half_pos hε).le, add_assoc, add_halves] at hx
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hε.le)).mp hx
  · letI : IsEmpty A := not_nonempty_iff.mp hn
    have hP : Nonempty P := by
      obtain ⟨q, _⟩ := hp (Classical.choice (inferInstance : Nonempty C)) 1 one_pos
      exact ⟨q⟩
    letI : Nonempty P := hP
    have he (c : C) : (⨆ x, r c x) = 0 := by
      change sSup (Set.range (r c)) = _
      rw [Set.range_eq_empty, Real.sSup_empty]
    simp only [iSup_of_empty, iInf_const, he, ciInf_const, ENNReal.bot_eq_zero, ENNReal.toReal_zero]

/-- Both dimensions of a sequence class are the infima of its worst-case
rates over single information-lossless compressors (BHV Theorem 5.5). -/
theorem classDimensionCompression_holds : classDimensionCompressionStatement := by
  intro X
  letI : Nonempty {C : Compressor // C.IL} := ⟨⟨Compressor.copy, Compressor.copy_il⟩⟩
  constructor
  · apply class_comparison (fun (P : FinitePredictor) (S : X) => P.predictor.lowerLoss S.val)
      (fun (C : {C : Compressor // C.IL}) (S : X) => C.val.ratio S.val)
    · exact fun C S => (compressor_rates_bounded C.val S.val).1.1
    · exact fun C => ⟨C.val.maxOutputLength, Set.forall_mem_range.mpr
        fun S => (compressor_rates_bounded C.val S.val).1.2⟩
    · intro P ε hε
      obtain ⟨C, hC, h⟩ := compressor_rates_of_predictor P hε
      exact ⟨⟨C, hC⟩, fun S => (h S.val).1⟩
    · intro C ε hε
      obtain ⟨P, h⟩ := predictor_rates_of_compressor C.val C.property hε
      exact ⟨P, fun S => (h S.val).1⟩
  · apply class_comparison (fun (P : FinitePredictor) (S : X) => P.predictor.upperLoss S.val)
      (fun (C : {C : Compressor // C.IL}) (S : X) => upperRatio C.val S.val)
    · exact fun C S => (compressor_rates_bounded C.val S.val).2.1
    · exact fun C => ⟨C.val.maxOutputLength, Set.forall_mem_range.mpr
        fun S => (compressor_rates_bounded C.val S.val).2.2⟩
    · intro P ε hε
      obtain ⟨C, hC, h⟩ := compressor_rates_of_predictor P hε
      exact ⟨⟨C, hC⟩, fun S => (h S.val).2⟩
    · intro C ε hε
      obtain ⟨P, h⟩ := predictor_rates_of_compressor C.val C.property hε
      exact ⟨P, fun S => (h S.val).2⟩

#print axioms classDimensionCompression_holds

end
end Agafonov.FSD.BHV
