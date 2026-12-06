module
public import Agafonov.FSD.BHVCompressorEntropy
public import Agafonov.Algthermo.AlignedEntropyDimension
public import Agafonov.Algthermo.PushdownMassComparison
public import Agafonov.Becher.A2Infimum
@[expose] public section

/-!
# A common finite-state block code

Bourke, Hitchcock and Vinodchandran (2005), Lemma 5.6 and the upper bound
in Theorem 5.3. A positive Laplace law supplies a binary prefix code for
each complete superblock. The compressor stores the uncoded remainder.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped BigOperators
open Agafonov.Becher.A2 (SequentialTable blockTable blockTable_lossless blockTable_decomposition)
open Agafonov.Algthermo.Storage (Mass fsMasses finiteMass fairLaw logBits alignedEntropy
  alignedEntropy_prefix laplaceSuperblock_factors fsMass_bounds fsMass_append_le massCost_antitone)

noncomputable section

private def binaryCompressor {q : ℕ} (T : SequentialTable 2 2 1 q) : Compressor where
  states := q
  start := T.start
  step p b := (T.step p (encodeBit b)).1
  out p b := ((T.step p (encodeBit b)).2 0).map bitEquiv.symm

private theorem binaryCompressor_run {q : ℕ} (T : SequentialTable 2 2 1 q)
    (p : Fin q) (w : Word) :
    (binaryCompressor T).runFrom p w =
      (((T.runFrom p (w.map encodeBit)).2 0).map bitEquiv.symm,
        (T.runFrom p (w.map encodeBit)).1) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    simp only [Compressor.runFrom, List.map_cons, SequentialTable.runFrom]
    change (((T.step p (encodeBit b)).2 0).map bitEquiv.symm ++
        ((binaryCompressor T).runFrom (T.step p (encodeBit b)).1 w).1,
      ((binaryCompressor T).runFrom (T.step p (encodeBit b)).1 w).2) = _
    rw [ih, List.map_append]
    rfl

private theorem map_bit_injective : Function.Injective (List.map encodeBit) := by
  intro u v h
  have he := congrArg (List.map bitEquiv.symm) h
  simp only [List.map_map, Function.comp_def, show ∀ b : Bool,
    bitEquiv.symm (encodeBit b) = b from bitEquiv.symm_apply_apply] at he
  change List.map id u = List.map id v at he
  simpa only [List.map_id] using he

private theorem map_bit_inverse_injective : Function.Injective (List.map bitEquiv.symm) := by
  intro u v h
  have he := congrArg (List.map bitEquiv) h
  simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply] at he
  change List.map id u = List.map id v at he
  simpa only [List.map_id] using he

private theorem binaryCompressor_IL {q : ℕ} (T : SequentialTable 2 2 1 q)
    (hT : T.FiniteLossless) : (binaryCompressor T).IL := by
  intro u v he
  change (binaryCompressor T).runFrom T.start u = (binaryCompressor T).runFrom T.start v at he
  erw [binaryCompressor_run T T.start u, binaryCompressor_run T T.start v] at he
  apply map_bit_injective
  apply hT
  apply Prod.ext
  · exact congrArg Prod.snd he
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact map_bit_inverse_injective (congrArg Prod.fst he)

private theorem binaryCompressor_length {q : ℕ} (T : SequentialTable 2 2 1 q) (w : Word) :
    ((binaryCompressor T).encode w).length = (T.output (w.map encodeBit) 0).length := by
  change ((binaryCompressor T).runFrom T.start w).1.length =
    ((T.runFrom T.start (w.map encodeBit)).2 0).length
  have h := congrArg (fun x : Word × Fin q => x.1.length) (binaryCompressor_run T T.start w)
  simpa only [List.length_map] using h

/-- The conditional mass of all words of a fixed length sums to one (Section 5.3). -/
theorem weighted_word_mass_sum {Q : Type} (G : WeightedGambler fairLaw Q) (q : Q) (r : ℕ) :
    (∑ w : Fin r → Fin 2, fairLaw.wordMass (List.ofFn w) * G.capital q (List.ofFn w)) = 1 := by
  induction r generalizing q with
  | zero => simp [WeightedGambler.capital, LetterDistribution.wordMass]
  | succ r ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ a : Fin 2, (fairLaw.prob a * G.factor q a) *
          ∑ w : Fin r → Fin 2, fairLaw.wordMass (List.ofFn w) *
            G.capital (G.step q a) (List.ofFn w) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero,
          Fin.cons_succ, LetterDistribution.wordMass_cons, WeightedGambler.capital]
        ring
      _ = 1 := by simp only [ih, mul_one, G.fair]

private theorem sum_fsMass {μ : Mass} (hμ : μ ∈ fsMasses) (r : ℕ) :
    (∑ w : Fin r → Fin 2, μ (List.ofFn w)) = 1 := by
  obtain ⟨Q, _, G, _, rfl⟩ := hμ
  exact weighted_word_mass_sum G G.start r

private theorem fsMass_nil {μ : Mass} (hμ : μ ∈ fsMasses) : μ [] = 1 := by
  obtain ⟨Q, _, G, _, rfl⟩ := hμ
  simp [finiteMass, LetterDistribution.wordMass, WeightedGambler.capital]

private theorem word_surprisal_add {μ : Mass} (hμ : μ ∈ fsMasses) {r : ℕ}
    (hpos : ∀ u : Fin r → Fin 2, 0 < μ (List.ofFn u))
    (hmul : ∀ u v : List (Fin 2), u.length = r → μ (u ++ v) = μ u * μ v)
    (bs : List (Fin r → Fin 2)) :
    0 < μ (bs.flatMap List.ofFn) ∧
      logBits (1 / μ (bs.flatMap List.ofFn)) =
        (bs.map (fun b => logBits (1 / μ (List.ofFn b)))).sum := by
  induction bs with
  | nil => simp [fsMass_nil hμ, logBits]
  | cons b bs ih =>
    rw [List.flatMap_cons, hmul _ _ List.length_ofFn, List.map_cons, List.sum_cons]
    refine ⟨mul_pos (hpos b) ih.1, ?_⟩
    have he : (1 : ℝ) / (μ (List.ofFn b) * μ (bs.flatMap List.ofFn)) =
        (1 / μ (List.ofFn b)) * (1 / μ (bs.flatMap List.ofFn)) := by
      rw [div_mul_div_comm, one_mul]
    unfold logBits at *
    rw [he, Real.log_mul (one_div_pos.mpr (hpos b)).ne'
      (one_div_pos.mpr ih.1).ne', add_div, ← ih.2]

private theorem code_length_le_surprisal {r : ℕ} (hr : 0 < r) {μ : Mass}
    (hμ : μ ∈ fsMasses)
    (hpos : ∀ u : Fin r → Fin 2, 0 < μ (List.ofFn u)) :
    ∃ code : (Fin r → Fin 2) → List (Fin 2),
      Becher.PrefixFree code ∧ (∀ u, code u ≠ []) ∧
      ∀ u, ((code u).length : ℝ) ≤ logBits (1 / μ (List.ofFn u)) + 1 := by
  have hc : 2 ≤ Fintype.card (Fin r → Fin 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hr : 2 ^ 1 ≤ 2 ^ r)
  obtain ⟨code, hfree, hne, hlen, _⟩ := Becher.A2.positiveWeights_exactCode 2 (by decide)
    hc (fun u => μ (List.ofFn u)) hpos (sum_fsMass hμ r).le
  refine ⟨code, hfree, hne, ?_⟩
  intro u
  have hnn : 0 ≤ -Real.logb 2 (μ (List.ofFn u)) := by
    apply neg_nonneg.mpr
    exact Real.logb_nonpos (by norm_num) (hpos u).le (fsMass_bounds hμ _).2
  rw [hlen u, show logBits (1 / μ (List.ofFn u)) = -Real.logb 2 (μ (List.ofFn u)) by
    rw [one_div]
    exact Real.logb_inv _ _]
  exact (Nat.ceil_lt_add_one hnn).le

private theorem flat_length_le {r : ℕ} {μ : Mass} (hμ : μ ∈ fsMasses)
    (hpos : ∀ u : Fin r → Fin 2, 0 < μ (List.ofFn u))
    (hmul : ∀ u v : List (Fin 2), u.length = r → μ (u ++ v) = μ u * μ v)
    (code : (Fin r → Fin 2) → List (Fin 2))
    (hcode : ∀ u, ((code u).length : ℝ) ≤ logBits (1 / μ (List.ofFn u)) + 1)
    (bs : List (Fin r → Fin 2)) :
    ((bs.flatMap code).length : ℝ) ≤ logBits (1 / μ (bs.flatMap List.ofFn)) + bs.length := by
  rw [(word_surprisal_add hμ hpos hmul bs).2]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, hcode b]

private theorem prefix_map (S : Sequence) (n : ℕ) :
    (pref S n).map encodeBit = prefixList (fun i => encodeBit (S i)) n := by
  simp only [pref, prefixList, List.map_ofFn, Function.comp_def]

private theorem exists_small_overhead (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ((2 : ℝ)^l * logBits ((M : ℝ) + (2 : ℝ)^l) + 1) / (M : ℝ) < ε := by
  let d := (2 : ℝ) ^ l
  have h := (logarithmic_penalty_tendsto (1 / d) d).const_mul d
  have hsmall : Tendsto
      (fun n : ℕ => (d * logBits ((n : ℝ) + d) + 1) / n) atTop (𝓝 0) := by
    rw [mul_zero] at h
    convert h using 1
    funext n
    change (d * Real.logb 2 ((n : ℝ) + d) + 1) / n = _
    have hd : 0 < d := by dsimp [d]; positivity
    calc
      _ = (d * (1 / d + Real.logb 2 ((n : ℝ) + d))) / n := by
        congr 1
        have hd' : d * (1 / d) = 1 := by field_simp
        rw [mul_add, hd', add_comm]
      _ = _ := by ring
  obtain ⟨M, hM, he⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hsmall.eventually (eventually_lt_nhds hε))).exists
  exact ⟨M, hM, he⟩

private theorem laplace_output_bound {l M : ℕ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C : Compressor, C.IL ∧ ∀ S : Sequence, ∀ n : ℕ,
      let D := (2 : ℝ)^l * logBits ((M : ℝ) + (2 : ℝ)^l)
      (C.encode (pref S ((n + 1) * l))).length ≤
        ((n : ℝ) + 1) * (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits +
          ((n : ℝ) + 1) * ((D + 1) / M) + D := by
  obtain ⟨μ, hμ, hmul, hbound⟩ := laplaceSuperblock_factors l M hl hM
  let K := M * l
  have hK : 0 < K := Nat.mul_pos hM hl
  have hpos (u : Fin K → Fin 2) : 0 < μ (List.ofFn u) :=
    (hbound M _ hM List.length_ofFn).1
  obtain ⟨code, hfree, hne, hcode⟩ := code_length_le_surprisal hK hμ hpos
  let T := blockTable hK code
  let C := binaryCompressor T
  refine ⟨C, binaryCompressor_IL T (blockTable_lossless hK code hfree hne), ?_⟩
  intro S n
  let w := prefixList (fun i => encodeBit (S i)) ((n + 1) * l)
  let D := (2 : ℝ)^l * logBits ((M : ℝ) + (2 : ℝ)^l)
  let E := (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits
  change _ ≤ ((n : ℝ) + 1) * E + ((n : ℝ) + 1) * ((D + 1) / M) + D
  have hw : w.length = (n + 1) * l := prefix_length _ _
  obtain ⟨bs, v, _, hword, hout, hlen⟩ := blockTable_decomposition hK code w
  have hout' : (C.encode (pref S ((n + 1) * l))).length = (bs.flatMap code).length := by
    rw [binaryCompressor_length, prefix_map]
    exact congrArg List.length hout
  have hcharge := flat_length_le hμ hpos hmul code hcode bs
  have hμw : 0 < μ w := (hbound (n + 1) w (Nat.succ_pos n) hw).1
  have hmono : μ w ≤ μ (bs.flatMap List.ofFn) := by
    rw [hword]
    exact fsMass_append_le hμ _ _
  have hcompare := massCost_antitone hμw hmono
  have hμcost := (hbound (n + 1) w (Nat.succ_pos n) hw).2.1
  rw [mul_assoc] at hμcost
  change _ ≤ ((n + 1 : ℕ) : ℝ) * alignedEntropy w l (n + 1) +
    ((((n + 1 + M - 1) / M : ℕ)) : ℝ) * D at hμcost
  rw [alignedEntropy_prefix] at hμcost
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hD : 0 ≤ D := by
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hg : 1 ≤ (M : ℝ) + (2 : ℝ)^l := hm.trans (le_add_of_nonneg_right (by positivity))
    exact mul_nonneg (by positivity)
      (div_nonneg (Real.log_nonneg hg) (Real.log_nonneg (by norm_num)))
  have hblocks : (bs.length : ℝ) ≤ ((n : ℝ) + 1) / (M : ℝ) := by
    apply (le_div_iff₀ hMR).mpr
    apply le_of_mul_le_mul_right _ hlR
    have hn : bs.length * (M * l) ≤ (n + 1) * l := by
      rw [hw] at hlen
      change (n + 1) * l = bs.length * (M * l) + v.length at hlen
      omega
    have hnr : ((bs.length * (M * l) : ℕ) : ℝ) ≤ (((n + 1) * l : ℕ) : ℝ) := by
      exact_mod_cast hn
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using hnr
  have hceil : (((n + 1 + M - 1) / M : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / M + 1 := by
    rw [show ((n : ℝ) + 1) / M + 1 = ((n : ℝ) + 1 + M) / M by
      symm
      rw [add_div, div_self hMR.ne']]
    apply (le_div_iff₀ hMR).mpr
    have h := (Nat.div_mul_le_self (n + 1 + M - 1) M).trans
      (Nat.sub_le (n + 1 + M) 1)
    exact_mod_cast h
  have hceilD := mul_le_mul_of_nonneg_right hceil hD
  rw [hout']
  push_cast at hμcost
  dsimp only [E]
  calc
    _ ≤ logBits (1 / μ w) + bs.length := hcharge.trans (add_le_add hcompare le_rfl)
    _ ≤ ((n : ℝ) + 1) * (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits +
        (((n : ℝ) + 1) / M + 1) * D + ((n : ℝ) + 1) / M := by
      linarith only [hμcost, hceilD, hblocks]
    _ = _ := by ring

/-- At every positive block length one lossless compressor approximates both
aligned entropy rates within any prescribed positive uniform error, as in
Bourke, Hitchcock and Vinodchandran (2005), Lemma 5.6. -/
theorem exists_uniform_block_compressor (l : ℕ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Compressor, C.IL ∧ ∀ S : Sequence,
      C.ratio S ≤ lowerBlockRate S l + ε ∧
        upperRatio C S ≤ upperBlockRate S l + ε := by
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  obtain ⟨M, hM, hsmall⟩ := exists_small_overhead l (mul_pos hε hlR)
  obtain ⟨C, hC, hout⟩ := laplace_output_bound hl hM
  let D := (2 : ℝ)^l * logBits ((M : ℝ) + (2 : ℝ)^l)
  have hsmall' : (D + 1) / (M : ℝ) ≤ ε * l := hsmall.le
  refine ⟨C, hC, ?_⟩
  intro S
  let f (n : ℕ) := (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits
  let g (n : ℕ) := C.prefixRatio S ((n + 1) * l)
  have err : Tendsto (fun n : ℕ => (D / (l : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (D / (l : ℝ))).comp (tendsto_add_atTop_nat 1)
  have ha (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      g n ≤ (1 / (l : ℝ)) * f n + (ε + δ) := by
    filter_upwards [err.eventually (eventually_lt_nhds hδ)] with n hn
    have hN : 0 < (n : ℝ) + 1 := by positivity
    have houtput := hout S n
    change ((C.encode (pref S ((n + 1) * l))).length : ℝ) ≤
      ((n : ℝ) + 1) * f n + ((n : ℝ) + 1) * ((D + 1) / M) + D at houtput
    have he : (D / (l : ℝ)) / ((n : ℝ) + 1) < δ := hn
    have hD := (div_lt_iff₀ (mul_pos hlR hN)).mp (by
      rwa [← div_div] : D / ((l : ℝ) * ((n : ℝ) + 1)) < δ)
    change ((C.encode (pref S ((n + 1) * l))).length : ℝ) /
      (((n + 1) * l : ℕ) : ℝ) ≤ _
    push_cast
    apply (div_le_iff₀ (mul_pos hN hlR)).mpr
    have hmul := mul_le_mul_of_nonneg_left hsmall' hN.le
    have hcancel : ((1 / (l : ℝ)) * f n + (ε + δ)) * (((n : ℝ) + 1) * l) =
        ((n : ℝ) + 1) * f n + ((n : ℝ) + 1) * (ε * l) + δ * (l * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [hcancel]
    linarith only [hmul, hD, houtput]
  obtain ⟨hgi, hgs⟩ := compressor_aligned_rates C S hl
  constructor
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have h := (limits_le_affine (one_div_pos.mpr hlR)
      ⟨0, C.maxOutputLength, fun n => compressor_prefixRatio_bounds C S ((n + 1) * l)⟩
      ⟨0, l, empirical_entropy_bounds S l⟩ (ha δ hδ)).1
    change liminf g atTop = _ at hgi
    rw [hgi] at h
    linarith only [h, show (1 / (l : ℝ)) * liminf f atTop = lowerBlockRate S l by
      change _ = liminf f atTop / l
      ring]
  · apply le_of_forall_pos_le_add
    intro δ hδ
    have h := (limits_le_affine (one_div_pos.mpr hlR)
      ⟨0, C.maxOutputLength, fun n => compressor_prefixRatio_bounds C S ((n + 1) * l)⟩
      ⟨0, l, empirical_entropy_bounds S l⟩ (ha δ hδ)).2
    change limsup g atTop = _ at hgs
    rw [hgs] at h
    linarith only [h, show (1 / (l : ℝ)) * limsup f atTop = upperBlockRate S l by
      change _ = limsup f atTop / l
      ring]

/-- A single finite-state compressor per block length gives both bounds in
Bourke, Hitchcock and Vinodchandran (2005), Lemma 5.6. -/
theorem uniformBlockCompressor_holds : uniformBlockCompressorStatement := by
  intro l hl
  exact exists_uniform_block_compressor l hl _ (div_pos (by norm_num) (Nat.cast_pos.mpr hl))

private theorem zivLempelRatio_le_upperRatio (S : Sequence) (C : Compressor) (hC : C.IL) :
    zivLempelRatio S ≤ upperRatio C S := by
  let r (k n : ℕ) := ⨅ D : {D : Compressor // D.IL ∧ D.states = k + 1}, prefixRatio D.val S n
  have r_nonneg (k n : ℕ) : 0 ≤ r k n := by
    obtain ⟨D, _, hD⟩ := exists_horizon_minimizer S k n
    rw [show r k n = prefixRatio D.val S n from hD.symm]
    exact (compressor_prefixRatio_bounds D.val S _).1
  let k := C.states - 1
  have hstates : C.states = k + 1 := (Nat.sub_add_cancel C.start.isLt.pos).symm
  let D : {D : Compressor // D.IL ∧ D.states = k + 1} := ⟨C, hC, hstates⟩
  have hbelow : BddBelow (Set.range (fun i => limsup (r i) atTop)) := by
    refine ⟨0, Set.forall_mem_range.mpr (fun i => ?_)⟩
    exact le_limsup_of_le (by
      apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
      apply Eventually.of_forall
      intro n
      obtain ⟨E, hE, he⟩ := exists_horizon_minimizer S i n
      rw [show r i n = prefixRatio E.val S n from he.symm]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hE))
      (fun z hz => by
        obtain ⟨n, hn⟩ := hz.exists
        exact (r_nonneg i n).trans hn)
  have h := ciInf_le hbelow k
  refine h.trans (limsup_le_limsup (Eventually.of_forall (fun n => ?_)) ?_ ?_)
  · have hb : BddBelow (Set.range (fun E : {E : Compressor // E.IL ∧ E.states = k + 1} =>
        prefixRatio E.val S n)) :=
      ⟨0, Set.forall_mem_range.mpr (fun E => (compressor_prefixRatio_bounds E.val S _).1)⟩
    exact ciInf_le hb D
  · exact (isBoundedUnder_of_eventually_ge (Eventually.of_forall (r_nonneg k))).isCobounded_flip
  · exact isBoundedUnder_of_eventually_le (Eventually.of_forall
      (fun n => (compressor_prefixRatio_bounds C S (n + 1)).2))

/-- The Ziv–Lempel ratio equals upper aligned block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.3). -/
theorem zivLempelBlockEntropy_holds : zivLempelBlockEntropyStatement := by
  intro S
  apply le_antisymm _ (upperBlockEntropyRate_le_zivLempelRatio S)
  change zivLempelRatio S ≤ ⨅ l : ℕ, upperBlockRate S (l + 1)
  apply le_ciInf
  intro l
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC, h⟩ := exists_uniform_block_compressor (l + 1) (Nat.succ_pos l) ε hε
  exact (zivLempelRatio_le_upperRatio S C hC).trans (h S).2


end
end Agafonov.FSD.BHV
