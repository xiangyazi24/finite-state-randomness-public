import Agafonov.FSD.BHVCompressorBasics
import Agafonov.Algthermo.FiniteKernelEntropy
import Agafonov.Becher.Bch33PrefixCodes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Entropy bounds for information-lossless compressors

Bourke, Hitchcock and Vinodchandran (2005), Theorem 5.3 and Lemma 5.7.
A description of a block specifies its initial control state, its final
control state, its output length and its output word. Distributing a
length law uniformly over the descriptions gives an empirical coding bound.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped BigOperators
open Agafonov.Algthermo.Storage (kernelSampleLaw sampleKernel_entropy_bound logBits)

noncomputable section

/-- Binary letter identification used in the aligned laws of Section 5. -/
def bitEquiv : Bool ≃ Fin 2 where
  toFun := encodeBit
  invFun i := i = 1
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- The sampled length-l word starting at j*l, as in Section 5.2. -/
def observedBlock (S : Sequence) (l j : ℕ) : Fin l → Fin 2 :=
  fun i => encodeBit (S (j * l + i))

private def binaryWord {l : ℕ} (u : Fin l → Fin 2) : Word :=
  List.ofFn (fun i => bitEquiv.symm (u i))

private theorem binaryWord_injective (l : ℕ) :
    Function.Injective (binaryWord (l := l)) := by
  intro u v h
  have he := List.ofFn_injective h
  funext i
  exact bitEquiv.symm.injective (congrFun he i)

private theorem binaryWord_observed (S : Sequence) (l j : ℕ) :
    binaryWord (observedBlock S l j) = pref (fun i => S (j * l + i)) l := by
  apply congrArg List.ofFn
  funext i
  exact bitEquiv.symm_apply_apply (S (j * l + i))

private theorem count_eq_card_filter {b : ℕ} (x : ℕ → Fin b) (l m : ℕ)
    (u : Fin l → Fin b) :
    stepBlockCount x (List.ofFn u) l 0 m =
      ((Finset.range m).filter (fun j => (fun i : Fin l => x (j * l + i)) = u)).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  unfold stepBlockCount
  apply Finset.sum_congr rfl
  intro j _
  simp only [Nat.zero_add, blockIndicator, List.length_ofFn, prefixList,
    beq_iff_eq, List.ofFn_inj, Fin.val_cast]

/-- Enumerating the aligned law by finite words gives the sample frequency
of each word, as in Section 5.2. -/
theorem empirical_probability_eq_kernel (S : Sequence) (l n : ℕ) (u : Fin l → Fin 2) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).prob
      ((blockWordEquiv 2 l).symm u) =
    kernelSampleLaw (Finset.range (n + 1)) (observedBlock S l) u := by
  simp only [empiricalBlockLaw, Equiv.apply_symm_apply, count_eq_card_filter,
    kernelSampleLaw, Finset.card_range, Nat.cast_add, Nat.cast_one]
  congr 2
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]
  rfl

/-- Shannon entropy of the aligned law is the entropy of its word frequencies
(Bourke, Hitchcock and Vinodchandran, 2005, Section 5.2). -/
theorem entropy_eq_kernel (S : Sequence) (l n : ℕ) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits =
      -(∑ u, kernelSampleLaw (Finset.range (n + 1)) (observedBlock S l) u *
        Real.log (kernelSampleLaw (Finset.range (n + 1)) (observedBlock S l) u)) /
        Real.log 2 := by
  unfold LetterDistribution.entropyBits
  rw [← (blockWordEquiv 2 l).symm.sum_comp]
  simp only [empirical_probability_eq_kernel]

private def Reachable (C : Compressor) :=
  { q : Fin C.states // ∃ v, C.endState v = q }

private def outputLength (C : Compressor) (q : Fin C.states) {l : ℕ}
    (u : Fin l → Fin 2) : ℕ :=
  (C.outputFrom q (binaryWord u)).length

private theorem count_outputLength_le (C : Compressor) (hC : C.IL)
    (q : Reachable C) (l j : ℕ) :
    ((Finset.univ : Finset (Fin l → Fin 2)).filter
      (fun u => outputLength C q.val u = j)).card ≤ C.states * 2 ^ j := by
  classical
  let s := (Finset.univ : Finset (Fin l → Fin 2)).filter
    (fun u => outputLength C q.val u = j)
  let code (u : s) := C.outputFrom q.val (binaryWord u.val)
  have hlen (u : s) : (code u).length = j := (Finset.mem_filter.mp u.property).2
  let f (u : s) : Fin C.states × (Fin j → Bool) :=
    (C.endStateFrom q.val (binaryWord u.val),
      fun i => (code u)[i.val]'(by rw [hlen]; exact i.isLt))
  have hf (u : s) : List.ofFn (f u).2 = code u := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen]
    · intro i hi _
      simp only [f, List.getElem_ofFn]
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply binaryWord_injective l
    obtain ⟨w, hw⟩ := q.property
    apply runFrom_injective_of_reachable C hC w
    rw [hw]
    apply Prod.ext
    · exact (hf u).symm.trans ((congrArg (fun z => List.ofFn z.2) huv).trans (hf v))
    · exact congrArg Prod.fst huv
  have h := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool] using h

private theorem lengthKernel_sum (C : Compressor) (hC : C.IL)
    (q : Reachable C) (l : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hsum : ∑ j ∈ Finset.range (C.maxOutputLength * l + 1), L j ≤ 1) :
    ∑ u : Fin l → Fin 2,
      L (outputLength C q.val u) /
        ((C.states : ℝ) * (2 : ℝ) ^ outputLength C q.val u) ≤ 1 := by
  classical
  let J := Finset.range (C.maxOutputLength * l + 1)
  let F (j : ℕ) := L j / ((C.states : ℝ) * (2 : ℝ) ^ j)
  have hσ : (0 : ℝ) < C.states := Nat.cast_pos.mpr C.start.isLt.pos
  have hm (u : Fin l → Fin 2) : outputLength C q.val u ∈ J := by
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    simpa only [outputLength, binaryWord, List.length_ofFn] using
      outputFrom_length_le C q.val (binaryWord u)
  change ∑ u : Fin l → Fin 2, F (outputLength C q.val u) ≤ 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := J) (g := outputLength C q.val)
    (fun u _ => hm u)]
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hsum
  calc
    _ = (((Finset.univ : Finset (Fin l → Fin 2)).filter
          (fun u => outputLength C q.val u = j)).card : ℝ) * F j := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro u hu
      rw [(Finset.mem_filter.mp hu).2]
    _ ≤ ((C.states : ℝ) * (2 : ℝ) ^ j) * F j := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hL j) (by positivity))
      exact_mod_cast count_outputLength_le C hC q l j
    _ = L j := by
      dsimp only [F]
      field_simp

/-- Joint descriptions by start state, end state and output word bound the
aligned empirical entropy against any comparison law for output lengths. -/
theorem aligned_entropy_le_length_charge (C : Compressor) (hC : C.IL)
    (S : Sequence) (l n : ℕ) (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hsum : ∑ j ∈ Finset.range (C.maxOutputLength * l + 1), L j ≤ 1) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ≤
      ((C.encode (pref S ((n + 1) * l))).length : ℝ) / (n + 1) +
      2 * Real.logb 2 (C.states : ℝ) -
      (∑ j ∈ Finset.range (n + 1),
        Real.logb 2 (L (outputLength C (C.endState (pref S (j * l)))
          (observedBlock S l j)))) / (n + 1) := by
  classical
  letI : Fintype (Reachable C) := by unfold Reachable; infer_instance
  let state (j : ℕ) : Reachable C :=
    ⟨C.endState (pref S (j * l)), ⟨_, rfl⟩⟩
  let K (q : Reachable C) (u : Fin l → Fin 2) :=
    L (outputLength C q.val u) /
      ((C.states : ℝ) * (2 : ℝ) ^ outputLength C q.val u)
  have hσ : (0 : ℝ) < C.states := Nat.cast_pos.mpr C.start.isLt.pos
  have hK (q : Reachable C) (u : Fin l → Fin 2) : 0 < K q u :=
    div_pos (hL _) (by positivity)
  have hcard : Fintype.card (Reachable C) ≤ C.states := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun q : Reachable C => q.val) Subtype.val_injective
  have hcardPos : (0 : ℝ) < Fintype.card (Reachable C) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨state 0⟩)
  have hcardLog : logBits (Fintype.card (Reachable C) : ℝ) ≤ Real.logb 2 (C.states : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log hcardPos (by exact_mod_cast hcard))
      (Real.log_nonneg (by norm_num))
  have h :=
    sampleKernel_entropy_bound (Finset.range (n + 1)) (by simp)
      (observedBlock S l) state K (fun q u => (hK q u).le)
      (fun q => lengthKernel_sum C hC q l L (fun j => (hL j).le) hsum)
      (fun j _ => hK _ _)
  rw [← entropy_eq_kernel S l n, Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  refine h.trans (add_le_add le_rfl hcardLog |>.trans ?_)
  have hlog (j : ℕ) :
      Real.log (K (state j) (observedBlock S l j)) =
        Real.log (L (outputLength C (state j).val (observedBlock S l j))) -
        Real.log (C.states : ℝ) -
        (outputLength C (state j).val (observedBlock S l j) : ℝ) * Real.log 2 := by
    dsimp only [K]
    rw [Real.log_div (hL _).ne' (by positivity), Real.log_mul hσ.ne' (by positivity),
      Real.log_pow]
    ring
  have hlen :
      (∑ j ∈ Finset.range (n + 1),
        (outputLength C (state j).val (observedBlock S l j) : ℝ)) =
        ((C.encode (pref S ((n + 1) * l))).length : ℝ) := by
    simp only [outputLength, state, binaryWord_observed, ← Nat.cast_sum,
      sum_aligned_output_lengths]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  change _ ≤ _ + _ - (∑ j ∈ Finset.range (n + 1),
    Real.logb 2 (L (outputLength C (state j).val (observedBlock S l j)))) / (n + 1)
  simp_rw [hlog, Real.logb, ← Finset.sum_div]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul, hlen,
    Nat.cast_add, Nat.cast_one]
  apply le_of_eq
  field_simp [hn, hl]
  ring

/-- A binary empirical law on length-l words has at most l bits of entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Section 5.2). -/
theorem empirical_entropy_bounds (S : Sequence) (l n : ℕ) :
    0 ≤ (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ∧
      (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ≤ l := by
  let P := empiricalBlockLaw (fun i => encodeBit (S i)) l n
  refine ⟨P.entropyBits_nonneg, ?_⟩
  have h := Becher.entropy_le_log_card P.prob P.nonneg P.sum_eq_one
  simp only [Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Real.negMulLog, neg_mul, Finset.sum_neg_distrib] at h
  exact (div_le_iff₀ (Real.log_pos (by norm_num))).mpr h

/-- The fixed-machine finite entropy bound of Lemma 5.7. -/
theorem entropy_le_compressor_max_output (C : Compressor) (hC : C.IL)
    (S : Sequence) (l n : ℕ) (hl : 0 < l) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ≤
      (l : ℝ) * C.prefixRatio S ((n + 1) * l) +
        (2 * Real.logb 2 (C.states : ℝ) + Real.logb 2 ((C.maxOutputLength : ℝ) + 1) +
          Real.logb 2 (l : ℝ)) := by
  let N := C.maxOutputLength * l + 1
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hsum : ∑ _j ∈ Finset.range N, (N : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  have h := aligned_entropy_le_length_charge C hC S l n (fun _ => (N : ℝ)⁻¹)
    (fun _ => inv_pos.mpr hN) hsum
  simp only [Real.logb_inv, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_div_cancel_left₀ _ hn.ne'] at h
  have hscale :
      (l : ℝ) * C.prefixRatio S ((n + 1) * l) =
        ((C.encode (pref S ((n + 1) * l))).length : ℝ) / (n + 1) := by
    unfold Compressor.prefixRatio
    push_cast
    field_simp
  have hNle : (N : ℝ) ≤ ((C.maxOutputLength : ℝ) + 1) * l := by
    dsimp only [N]
    push_cast
    have hlOne : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith only [hlOne]
  have hlog := Real.log_le_log hN hNle
  rw [Real.log_mul (by positivity) hlR.ne'] at hlog
  have hg := div_le_div_of_nonneg_right hlog (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  rw [add_div] at hg
  rw [hscale]
  simp only [Real.logb] at h ⊢
  linarith only [h, hg]

/-- A fixed lossless compressor controls the lower and upper aligned entropy
rates, with the logarithmic penalty of Bourke, Hitchcock and Vinodchandran
(2005), Lemma 5.7. -/
theorem compressorBlockEntropyBound_holds : compressorBlockEntropyBoundStatement := by
  intro C hC
  let c := 2 * Real.logb 2 (C.states : ℝ) + Real.logb 2 ((C.maxOutputLength : ℝ) + 1)
  have hs : (1 : ℝ) ≤ C.states := by exact_mod_cast C.start.isLt.pos
  have hc : 0 ≤ c := add_nonneg
    (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hs))
    (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine ⟨c, hc, ?_⟩
  intro l S hl
  let f (n : ℕ) := (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits
  let g (n : ℕ) := C.prefixRatio S ((n + 1) * l)
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  obtain ⟨hli, hls⟩ := limits_le_affine (f := f) (g := g) (b := c + Real.logb 2 l)
    hlR ⟨0, l, empirical_entropy_bounds S l⟩
    ⟨0, C.maxOutputLength, fun n => compressor_prefixRatio_bounds C S ((n + 1) * l)⟩
    (Eventually.of_forall (fun n => entropy_le_compressor_max_output C hC S l n hl))
  obtain ⟨hgi, hgs⟩ := compressor_aligned_rates C S hl
  change liminf g atTop = C.ratio S at hgi
  change limsup g atTop = upperRatio C S at hgs
  rw [hgi] at hli
  rw [hgs] at hls
  constructor
  · change liminf f atTop / l ≤ C.ratio S + _
    apply (div_le_iff₀ hlR).mpr
    rw [add_mul, div_mul_cancel₀ _ hlR.ne', mul_comm (C.ratio S)]
    exact hli
  · change limsup f atTop / l ≤ upperRatio C S + _
    apply (div_le_iff₀ hlR).mpr
    rw [add_mul, div_mul_cancel₀ _ hlR.ne', mul_comm (upperRatio C S)]
    exact hls

private theorem sum_geometric_length_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 - a) * a ^ j) ≤ 1 := by
  have hid : (∑ j ∈ Finset.range N, (1 - a) * a ^ j) = 1 - a ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hid]
  exact sub_le_self _ (pow_nonneg ha _)

private theorem log_geometric_length {l : ℝ} (hl : 0 < l) (j : ℕ) :
    Real.logb 2 ((1 - l / (l + 1)) * (l / (l + 1)) ^ j) =
      -Real.logb 2 (l + 1) - (j : ℝ) * Real.logb 2 (1 + 1 / l) := by
  have hl' : 0 < l + 1 := by positivity
  have h₁ : 1 - l / (l + 1) = (l + 1)⁻¹ := by field_simp; ring
  have h₂ : l / (l + 1) = (1 + 1 / l)⁻¹ := by field_simp
  rw [h₁, h₂, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_inv, Real.logb_inv, mul_neg, sub_eq_add_neg]

/-- The finite converse of Theorem 5.3, uniform in the transition output
lengths whenever the aligned input is encoded using at most its own length. -/
theorem entropy_le_compressor_of_output_le (C : Compressor) (hC : C.IL)
    (S : Sequence) (l n : ℕ) (hl : 0 < l)
    (hword : (C.encode (pref S ((n + 1) * l))).length ≤ (n + 1) * l) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ≤
      (l : ℝ) * C.prefixRatio S ((n + 1) * l) +
        (2 * Real.logb 2 (C.states : ℝ) + Real.logb 2 ((l : ℝ) + 1) + 1 / Real.log 2) := by
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hn : 0 < (n : ℝ) + 1 := by positivity
  let a := (l : ℝ) / ((l : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := by dsimp [a]; exact (div_lt_one (by positivity)).mpr (by linarith)
  let L (j : ℕ) := (1 - a) * a ^ j
  have h := aligned_entropy_le_length_charge C hC S l n L
    (fun j => mul_pos (sub_pos.mpr ha') (pow_pos ha j))
    (sum_geometric_length_le ha.le _)
  let E := ((C.encode (pref S ((n + 1) * l))).length : ℝ)
  have hscale : (l : ℝ) * C.prefixRatio S ((n + 1) * l) = E / (n + 1) := by
    dsimp only [E, Compressor.prefixRatio]
    push_cast
    field_simp
  have hsum :
      (∑ j ∈ Finset.range (n + 1),
        (outputLength C (C.endState (pref S (j * l))) (observedBlock S l j) : ℝ)) = E := by
    simp only [outputLength, binaryWord_observed, ← Nat.cast_sum, sum_aligned_output_lengths, E]
  change _ ≤ E / (n + 1) + _ - _ at h
  simp_rw [L, a, log_geometric_length hlR] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul, hsum, Nat.cast_add, Nat.cast_one] at h
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 : ℝ) + 1 / l)
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hb : (l : ℝ) * Real.logb 2 (1 + 1 / l) ≤ 1 / Real.log 2 := by
    rw [Real.logb, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hc.le
    have hlog' : Real.log (1 + 1 / (l : ℝ)) ≤ 1 / (l : ℝ) := by linarith only [hlog]
    calc
      _ ≤ (l : ℝ) * (1 / (l : ℝ)) := mul_le_mul_of_nonneg_left hlog' hlR.le
      _ = 1 := by field_simp
  have hE : E / ((n : ℝ) + 1) ≤ l := by
    apply (div_le_iff₀ hn).mpr
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm] using
      (show E ≤ (((n + 1) * l : ℕ) : ℝ) by dsimp only [E]; exact_mod_cast hword)
  have hterm := (mul_le_mul_of_nonneg_right hE
    (Real.logb_nonneg (by norm_num) (by have := one_div_nonneg.mpr hlR.le; linarith))).trans hb
  rw [hscale]
  refine h.trans ?_
  calc
    _ = E / (n + 1) + 2 * Real.logb 2 C.states + Real.logb 2 ((l : ℝ) + 1) +
        (E / (n + 1)) * Real.logb 2 (1 + 1 / l) := by
      field_simp
      ring
    _ ≤ _ := by linarith only [hterm]

private def copyWithStates (k : ℕ) : Compressor where
  states := k + 1
  start := ⟨0, Nat.succ_pos k⟩
  step q _ := q
  out _ b := [b]

private theorem copyWithStates_run (k : ℕ) (q : Fin (k + 1)) (w : Word) :
    (copyWithStates k).runFrom q w = (w, q) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change ([b] ++ ((copyWithStates k).runFrom q w).1,
      ((copyWithStates k).runFrom q w).2) = (b :: w, q)
    rw [ih]
    rfl

private theorem copyWithStates_IL (k : ℕ) : (copyWithStates k).IL := by
  intro u v he
  simp only [copyWithStates_run] at he
  exact congrArg Prod.fst he

/-- An exact-size machine attains the pointwise minimum in Theorem 5.3.
The minimum output is at most the input length by a copying machine. -/
theorem exists_horizon_minimizer (S : Sequence) (k n : ℕ) :
    ∃ C : {C : Compressor // C.IL ∧ C.states = k + 1},
      (C.val.encode (pref S (n + 1))).length ≤ n + 1 ∧
      prefixRatio C.val S n =
        ⨅ D : {D : Compressor // D.IL ∧ D.states = k + 1}, prefixRatio D.val S n := by
  classical
  let T := {C : Compressor // C.IL ∧ C.states = k + 1}
  let cp : T := ⟨copyWithStates k, copyWithStates_IL k, rfl⟩
  letI : Nonempty T := ⟨cp⟩
  let out (C : T) := (C.val.encode (pref S (n + 1))).length
  have h : ∃ j, ∃ C : T, out C = j := ⟨out cp, cp, rfl⟩
  obtain ⟨C, hC⟩ := Nat.find_spec h
  have hmin (D : T) : out C ≤ out D := by
    rw [hC]
    exact Nat.find_min' h ⟨D, rfl⟩
  have hcopy : out cp = n + 1 := by
    change ((copyWithStates k).runFrom _ (pref S (n + 1))).1.length = _
    simp only [copyWithStates_run, pref, List.length_ofFn]
  refine ⟨C, (hmin cp).trans_eq hcopy, ?_⟩
  have hbelow : BddBelow (Set.range (fun D : T => prefixRatio D.val S n)) :=
    ⟨0, Set.forall_mem_range.mpr (fun D => (compressor_prefixRatio_bounds D.val S _).1)⟩
  apply le_antisymm _ (ciInf_le hbelow C)
  apply le_ciInf
  intro D
  change (out C : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (out D : ℝ) / ((n + 1 : ℕ) : ℝ)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hmin D) (by positivity)

/-- Every positive state count gives the state-uniform finite estimate of
Theorem 5.3, with a logarithmic rather than a machine-output-dependent error. -/
theorem entropy_le_horizon_minimum (S : Sequence) (k l n : ℕ) (hl : 0 < l) :
    (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits ≤
      (l : ℝ) * (⨅ D : {D : Compressor // D.IL ∧ D.states = k + 1},
        prefixRatio D.val S (((n + 1) * l) - 1)) +
        (2 * Real.logb 2 ((k + 1 : ℕ) : ℝ) + Real.logb 2 ((l : ℝ) + 1) + 1 / Real.log 2) := by
  have hpos : 0 < (n + 1) * l := Nat.mul_pos (Nat.succ_pos n) hl
  obtain ⟨C, he, hmin⟩ := exists_horizon_minimizer S k ((n + 1) * l - 1)
  rw [Nat.sub_add_cancel hpos] at he
  exact (entropy_le_compressor_of_output_le C.val C.property.1 S l n hl he).trans_eq (by
    rw [C.property.2, ← hmin]
    simp only [prefixRatio, Nat.sub_add_cancel hpos])

/-- Each normalized aligned entropy rate lies between zero and one
(Bourke, Hitchcock and Vinodchandran, 2005, Section 5.2). -/
theorem block_rate_bounds (S : Sequence) (l : ℕ) (hl : 0 < l) :
    (0 ≤ lowerBlockRate S l ∧ lowerBlockRate S l ≤ 1) ∧
      (0 ≤ upperBlockRate S l ∧ upperBlockRate S l ≤ 1) := by
  let f (n : ℕ) := (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits
  have h0 : ∀ᶠ n in atTop, 0 ≤ f n :=
    Eventually.of_forall (fun n => (empirical_entropy_bounds S l n).1)
  have h1 : ∀ᶠ n in atTop, f n ≤ (l : ℝ) :=
    Eventually.of_forall (fun n => (empirical_entropy_bounds S l n).2)
  have hlo := isBoundedUnder_of_eventually_ge h0
  have hhi := isBoundedUnder_of_eventually_le h1
  have hi := liminf_le_limsup hhi hlo
  have hli : 0 ≤ liminf f atTop := le_liminf_of_le hhi.isCobounded_flip h0
  have hls : limsup f atTop ≤ l := limsup_le_of_le hlo.isCobounded_flip h1
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  exact ⟨⟨div_nonneg hli hlR.le, (div_le_one hlR).mpr (hi.trans hls)⟩,
    ⟨div_nonneg (hli.trans hi) hlR.le, (div_le_one hlR).mpr hls⟩⟩

/-- The logarithmic errors of Theorem 5.3 and Lemma 5.7 vanish under
normalization by the block length. -/
theorem logarithmic_penalty_tendsto (c d : ℝ) :
    Tendsto (fun n : ℕ => (c + Real.logb 2 ((n : ℝ) + d)) / (n : ℝ)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := d))
  have hlog := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-d) 1 one_ne_zero).comp hshift
  have he : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + d) / (n : ℝ))
      atTop (𝓝 0) := by
    convert hlog using 1
    funext n
    simp only [Function.comp_apply, pow_one, one_mul]
    rw [add_neg_cancel_right]
  simpa only [add_div, add_zero] using (tendsto_const_div_atTop_nhds_zero_nat c).add he

/-- The aligned upper entropy rate is a lower bound on the Ziv–Lempel
ratio, as in Theorem 5.3. -/
theorem upperBlockEntropyRate_le_zivLempelRatio (S : Sequence) :
    upperBlockEntropyRate S ≤ zivLempelRatio S := by
  unfold zivLempelRatio
  apply le_ciInf
  intro k
  let r (n : ℕ) := ⨅ C : {C : Compressor // C.IL ∧ C.states = k + 1}, prefixRatio C.val S n
  have hr (n : ℕ) : 0 ≤ r n ∧ r n ≤ 1 := by
    obtain ⟨C, hC, he⟩ := exists_horizon_minimizer S k n
    change prefixRatio C.val S n = r n at he
    rw [← he]
    refine ⟨(compressor_prefixRatio_bounds C.val S (n + 1)).1, ?_⟩
    unfold prefixRatio Compressor.prefixRatio
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hC)
  have main (l : ℕ) (hl : 0 < l) :
      upperBlockRate S l ≤ limsup r atTop +
        (2 * Real.logb 2 ((k + 1 : ℕ) : ℝ) + Real.logb 2 ((l : ℝ) + 1) + 1 / Real.log 2) / l := by
    let a (n : ℕ) := (n + 1) * l - 1
    let f (n : ℕ) := (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits
    let b := 2 * Real.logb 2 ((k + 1 : ℕ) : ℝ) + Real.logb 2 ((l : ℝ) + 1) + 1 / Real.log 2
    have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have ha : Tendsto a atTop atTop := (tendsto_sub_atTop_nat 1).comp (aligned_horizons_tendsto hl)
    have hsup : limsup (r ∘ a) atTop ≤ limsup r atTop :=
      ha.limsup_comp_le_limsup
        (isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n => (hr n).1))).isCobounded_flip
        (isBoundedUnder_of_eventually_le (Eventually.of_forall (fun n => (hr n).2)))
    have h := (limits_le_affine (f := f) (g := r ∘ a) (b := b) hlR
      ⟨0, l, empirical_entropy_bounds S l⟩ ⟨0, 1, fun n => hr (a n)⟩
      (Eventually.of_forall (fun n => entropy_le_horizon_minimum S k l n hl))).2
    have ht := h.trans (add_le_add (mul_le_mul_of_nonneg_left hsup hlR.le) le_rfl)
    change limsup f atTop / l ≤ limsup r atTop + b / l
    apply (div_le_iff₀ hlR).mpr
    rw [add_mul, div_mul_cancel₀ _ hlR.ne', mul_comm (limsup r atTop)]
    exact ht
  change upperBlockEntropyRate S ≤ limsup r atTop
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := 2 * Real.logb 2 ((k + 1 : ℕ) : ℝ) + 1 / Real.log 2
  have he := ((logarithmic_penalty_tendsto c 1).comp (tendsto_add_atTop_nat 1)).eventually
    (eventually_lt_nhds hε)
  obtain ⟨l, hL⟩ := he.exists
  have hbelow : BddBelow (Set.range (fun l : ℕ => upperBlockRate S (l + 1))) :=
    ⟨0, Set.forall_mem_range.mpr (fun l => (block_rate_bounds S (l + 1) (Nat.succ_pos l)).2.1)⟩
  have hi : upperBlockEntropyRate S ≤ upperBlockRate S (l + 1) := ciInf_le hbelow l
  refine hi.trans ((main (l + 1) (Nat.succ_pos l)).trans ?_)
  apply add_le_add le_rfl
  change (c + Real.logb 2 (((l + 1 : ℕ) : ℝ) + 1)) / ((l + 1 : ℕ) : ℝ) < ε at hL
  rw [show 2 * Real.logb 2 ((k + 1 : ℕ) : ℝ) +
      Real.logb 2 (((l + 1 : ℕ) : ℝ) + 1) + 1 / Real.log 2 =
        c + Real.logb 2 (((l + 1 : ℕ) : ℝ) + 1) by simp only [c]; ring]
  exact hL.le

#print axioms bitEquiv
#print axioms empirical_probability_eq_kernel
#print axioms entropy_eq_kernel
#print axioms aligned_entropy_le_length_charge
#print axioms empirical_entropy_bounds
#print axioms entropy_le_compressor_max_output
#print axioms compressorBlockEntropyBound_holds
#print axioms entropy_le_compressor_of_output_le
#print axioms exists_horizon_minimizer
#print axioms entropy_le_horizon_minimum
#print axioms block_rate_bounds
#print axioms logarithmic_penalty_tendsto
#print axioms upperBlockEntropyRate_le_zivLempelRatio

end
end Agafonov.FSD.BHV
