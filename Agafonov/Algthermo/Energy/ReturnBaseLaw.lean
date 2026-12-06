module
public import Agafonov.Algthermo.Energy.ReturnFullRates
public import Agafonov.Algthermo.Energy.ReturnLengthMoments
public import Agafonov.Algthermo.Energy.ReturnPlantingLaw
public import Agafonov.Algthermo.Energy.UniformMeanFromReturnRate
public import Agafonov.Algthermo.Energy.ReturnExpectedRates
@[expose] public section

/-!
# The maximal orbit rate under uniform input

The return law of §4 of *Partition functions of finite-state energies and
loss of normality* identifies the largest expected orbit rate with the
original uniform per-letter energy times the mean return length.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo Filter Topology
open scoped BigOperators Classical

/-- The original normalized first-return law. -/
noncomputable def firstReturnLaw {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ []) :
    PlantingLaw (ReturnLetter v) (fun y => (y.val.length : ℝ)) :=
  returnPlantingLaw hb hv (firstReturnWeight_length_summable hb hv)

/-- Macro length agrees with the sum of the lengths of its return slots. -/
theorem returnMacroLength_eq_slots {b p : ℕ} {v : List (Fin b)} (X : Fin p → ReturnLetter v) :
    returnMacroLength X = ((List.ofFn X).map fun x => (x.val.length : ℝ)).sum := by
  simp only [returnMacroLength, List.length_flatten, Nat.cast_list_sum, List.map_map]
  rfl

/-- A base macro contains independent first returns, with one charge
per letter. -/
noncomputable def baseReturnMacroLaw {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (p : ℕ) : PlantingLaw (Fin p → ReturnLetter v) returnMacroLength where
  mass := plantingTupleWeight (firstReturnLaw hb hv)
  nonneg := plantingTupleWeight_nonneg _
  total := (plantingIIDTupleLaw (firstReturnLaw hb hv) (fun _ => Nat.cast_nonneg _) p).total
  moment_summable := by
    simpa only [returnMacroLength_eq_slots, plantingIIDTupleLaw] using
      (plantingIIDTupleLaw (firstReturnLaw hb hv) (fun _ => Nat.cast_nonneg _) p).moment_summable

/-- Every fixed macro is possible under the original input. -/
theorem baseReturnMacroLaw_pos {b p : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) (Y : Fin p → ReturnLetter v) : 0 < (baseReturnMacroLaw hb hv p).mass Y := by
  change 0 < ∏ i, firstReturnWeight (Y i)
  have hbase : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Finset.prod_pos fun i _ => inv_pos.mpr (pow_pos hbase _)

/-- Grouping preserves the finite second length moment of the original law. -/
theorem baseReturnMacroLaw_length_sq_summable {b p : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) :
    Summable (fun Y : Fin p → ReturnLetter v =>
      (baseReturnMacroLaw hb hv p).mass Y * (returnMacroLength Y)^2) := by
  simpa only [baseReturnMacroLaw, returnMacroLength_eq_slots, plantingIIDTupleLaw] using
    plantingIIDTupleLaw_length_sq_summable (firstReturnLaw hb hv)
      (fun _ => Nat.cast_nonneg _) (firstReturnWeight_length_sq_summable hb hv) p

/-- Reindexing base macros leaves the expected observable on the flat
return concatenation exactly unchanged. -/
theorem baseReturnMacro_expect_eq {b p : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ [])
    (n : ℕ) (f : List (Fin b) → ℝ)
    (hF : PlantingLengthBound (fun y : ReturnLetter v => (y.val.length : ℝ))
      (fun Y => f (Y.map Subtype.val).flatten)) :
    plantingWeightedExpect (List.replicate n (baseReturnMacroLaw hb hv p))
      (fun X => f ((X.map returnMacroLetterWord).flatten)) = returnExpectation v (n*p) f := by
  let Q := firstReturnLaw hb hv
  let μ := baseReturnMacroLaw hb hv p
  have hgroup : PlantingLengthBound returnMacroLength
      (fun X : List (Fin p → ReturnLetter v) => f ((X.map returnMacroLetterWord).flatten)) := by
    obtain ⟨C,D,h⟩ := hF
    refine ⟨C,D,fun X => ?_⟩
    change |f ((X.map returnMacroLetterWord).flatten)| ≤ C + D * (X.map returnMacroLength).sum
    rw [← returnMacroConcat_eq]
    have hlen : ((((X.map List.ofFn).flatten).map fun y : ReturnLetter v => (y.val.length : ℝ)).sum) =
        (X.map returnMacroLength).sum := by
      induction X with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons,
          ih, returnMacroLength_eq_slots]
    rw [← hlen]
    exact h _
  have he : returnExpectation v (n*p) f =
      plantingWeightedExpect (List.replicate (n*p) Q)
        (fun ys => f (ys.map Subtype.val).flatten) :=
    returnExpectation_eq_plantingWeightedExpect hb hv (firstReturnWeight_length_summable hb hv)
      (n*p) f hF
  change plantingWeightedExpect (List.replicate n μ)
    (fun X => f ((X.map returnMacroLetterWord).flatten)) = returnExpectation v (n*p) f
  rw [← (plantingWeightedExpect_iid_hasSum μ n _ hgroup).2.tsum_eq, he,
    ← (plantingWeightedExpect_iid_hasSum Q (n*p) _ hF).2.tsum_eq,
    ← (returnTupleUngrouping n p).tsum_eq]
  apply tsum_congr
  intro X
  have hw : ((List.ofFn (returnTupleUngrouping n p X)).map Subtype.val).flatten =
      ((List.ofFn X).map returnMacroLetterWord).flatten := by
    have hword (x : Fin p → ReturnLetter v) :
        returnMacroLetterWord x = (List.ofFn fun j => (x j).val).flatten :=
      congrArg List.flatten (List.ofFn_comp' x Subtype.val).symm
    rw [List.map_ofFn, List.map_ofFn]
    change (List.ofFn fun i => (returnTupleUngrouping n p X i).val).flatten =
      (List.ofFn fun i => returnMacroLetterWord (X i)).flatten
    simp_rw [hword]
    exact returnTupleUngrouping_word X
  change plantingTupleWeight μ X * f ((List.ofFn X).map returnMacroLetterWord).flatten =
    plantingTupleWeight Q (returnTupleUngrouping n p X) *
      f ((List.ofFn (returnTupleUngrouping n p X)).map Subtype.val).flatten
  rw [hw, show plantingTupleWeight Q (returnTupleUngrouping n p X) = plantingTupleWeight μ X from
    (returnTupleUngrouping_prod Q.mass X).symm]

/-- The base macro word has exactly the uniform letter-cylinder weight. -/
theorem baseReturnMacro_tupleWeight_eq {b p n : ℕ} (hb : 2 ≤ b) {v : List (Fin b)}
    (hv : v ≠ []) (X : Fin n → Fin p → ReturnLetter v) :
    plantingTupleWeight (baseReturnMacroLaw hb hv p) X =
      ∏ i, firstReturnWeight (returnTupleUngrouping n p X i) := by
  exact returnTupleUngrouping_prod (firstReturnWeight (v := v)) X

/-- A single-return macro has the same mean as the frozen one-return
expectation. Its mean length is positive since each return is nonempty. -/
theorem baseReturnMacro_one_mean {b : ℕ} (hb : 2 ≤ b) {v : List (Fin b)} (hv : v ≠ []) :
    (baseReturnMacroLaw hb hv 1).meanLength = returnExpectation v 1 (fun w => w.length) ∧
      0 < (baseReturnMacroLaw hb hv 1).meanLength := by
  let Q := baseReturnMacroLaw hb hv 1
  have hlen (Y : List (ReturnLetter v)) :
      (((Y.map Subtype.val).flatten.length : ℕ) : ℝ) =
        (Y.map fun y => (y.val.length : ℝ)).sum := by
    simp only [List.length_flatten, Nat.cast_list_sum, List.map_map]
    rfl
  have hF : PlantingLengthBound (fun y : ReturnLetter v => (y.val.length : ℝ))
      (fun Y => ((Y.map Subtype.val).flatten.length : ℝ)) := by
    refine ⟨0,1,fun Y => ?_⟩
    change |((Y.map Subtype.val).flatten.length : ℝ)| ≤
      0 + 1 * (Y.map fun y => (y.val.length : ℝ)).sum
    have h0 : (0 : ℝ) ≤ ((Y.map Subtype.val).flatten.length : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg h0, hlen, one_mul, zero_add]
  have he := baseReturnMacro_expect_eq (p := 1) hb hv 1 (fun w => (w.length : ℝ)) hF
  have he' : Q.meanLength = returnExpectation v 1 (fun w => w.length) := by
    simpa only [Q, PlantingLaw.meanLength, List.replicate_succ, List.replicate_zero,
      plantingWeightedExpect, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Nat.one_mul, returnMacroLength, returnMacroLetterWord] using he
  refine ⟨he', ?_⟩
  have hunit (X : Fin 1 → ReturnLetter v) : (1 : ℝ) ≤ returnMacroLength X := by
    rw [returnMacroLength_eq_slots, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_one]
    change (1 : ℝ) ≤ ((X 0).val.length : ℝ)
    exact_mod_cast Nat.succ_le_of_lt
      (List.length_pos_iff.mpr (firstReturnWord_ne_nil hv (X 0).property))
  have h := Q.total.summable.tsum_le_tsum (fun X => by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hunit X) (Q.nonneg X)) Q.moment_summable
  rw [Q.total.tsum_eq] at h
  exact zero_lt_one.trans_le h

/-- The base orbit rates have a nonempty active set and bounded
centered expectation errors uniformly over the finite set of classes. -/
theorem baseOrbitRates {b d : ℕ} (M : WeightedEdges b d) (mode : EnergyAggregation)
    (hb : 2 ≤ b) (hM : M.Complete) {v : List (Fin b)} (hv : M.ReturnMarker v) :
    let m := uniformMeanEnergy (M.energy mode)
    ∃ (a : ↥(returnClasses M v) → ℝ) (K : ℝ), 0 ≤ K ∧
      (∃ c, a c = 0) ∧ (∀ c, a c ≤ 0) ∧
      (∀ c, M.ActiveOrbit mode v c.val ↔ a c = 0) ∧
      ∀ c (n : ℕ),
        let F := fun w => M.orbitEnergy mode c.val.1 c.val.2 w - m * w.length
        (n : ℝ) * a c ≤ returnExpectation v n F ∧
        returnExpectation v n F ≤ (n : ℝ) * a c + K := by
  classical
  let Q := baseReturnMacroLaw hb hv.1 1
  let m := uniformMeanEnergy (M.energy mode)
  have hB : IsWordEnergy (M.energy mode) := by
    cases mode with
    | matrixProduct => exact matrixWordEnergy M hM
    | tropical => exact M.tropical_isWordEnergy hM
  obtain ⟨B, hB⟩ := hB.2.2
  obtain ⟨hμ, hμpos⟩ := baseReturnMacro_one_mean hb hv.1
  obtain ⟨θ, best, hmax, hθ, htyp⟩ := returnFullRates M mode (by omega) hM hv Nat.one_pos Q
    (baseReturnMacroLaw_pos hb hv.1) (baseReturnMacroLaw_length_sq_summable hb hv.1)
  have htyp' : ReturnRateTypicalAffine (M.energy mode) v Q.meanLength (θ best) := by
    intro ε hε
    obtain ⟨L,k,hL,hk,hgood⟩ := htyp ε hε
    refine ⟨L*k,L,Nat.mul_pos hL hk,fun η hη => ?_⟩
    filter_upwards [hgood η hη] with n hn
    let N := L*(n*k+1)
    have he : (L*k)*n+L = N := by dsimp [N]; ring
    obtain ⟨S, hS, hw⟩ := hn
    have hidx : N * 1 = (L*k)*n+L := (Nat.mul_one N).trans he.symm
    let e₀ : (Fin N → Fin 1 → ReturnLetter v) ≃ (Fin (N*1) → ReturnLetter v) :=
      returnTupleUngrouping N 1
    let e := e₀.trans ((finCongr hidx).arrowCongr (Equiv.refl (ReturnLetter v)))
    have hword (Y : Fin N → Fin 1 → ReturnLetter v) :
        returnTupleCylinderWord (e Y) =
          ((List.ofFn Y).map returnMacroLetterWord).flatten := by
      change (List.ofFn (fun i => (e₀ Y (Fin.cast hidx.symm i)).val)).flatten = _
      rw [← List.ofFn_congr hidx (fun i => (e₀ Y i).val)]
      have hslots (x : Fin 1 → ReturnLetter v) :
          returnMacroLetterWord x = (List.ofFn fun i => (x i).val).flatten :=
        congrArg List.flatten (List.ofFn_comp' x Subtype.val).symm
      rw [← List.ofFn_comp' Y returnMacroLetterWord]
      simp only [hslots]
      exact returnTupleUngrouping_word Y
    refine ⟨S.map e.toEmbedding, ?_, ?_⟩
    · rw [Finset.sum_map]
      apply hS.le.trans_eq
      apply Finset.sum_congr rfl
      intro Y _
      rw [baseReturnMacro_tupleWeight_eq hb hv.1]
      change (∏ i, firstReturnWeight (e₀ Y i)) =
        ∏ j, firstReturnWeight (e₀ Y ((finCongr hidx).symm j))
      exact ((finCongr hidx).symm.prod_comp (fun i => firstReturnWeight (e₀ Y i))).symm
    · intro Z hZ
      obtain ⟨Y,hY,rfl⟩ := Finset.mem_map.mp hZ
      have hg := hw Y hY
      have hencoded : returnTupleCylinderWord (e.toEmbedding Y) =
          ((List.ofFn Y).map returnMacroLetterWord).flatten := hword Y
      rw [hencoded, he]
      obtain ⟨hL',hA'⟩ := hg
      obtain ⟨hLlo,hLhi⟩ := abs_le.mp hL'
      obtain ⟨hAlo,hAhi⟩ := abs_le.mp hA'
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hLlo,hLhi,hAlo,hAhi]
  have hA : IsWordEnergy (M.energy mode) := by
    cases mode with
    | matrixProduct => exact matrixWordEnergy M hM
    | tropical => exact M.tropical_isWordEnergy hM
  have hm : m * Q.meanLength = θ best :=
    (eq_div_iff hμpos.ne').mp (uniformMeanEnergy_eq_of_typicalReturnRate hb hv.1 _ (max B 0)
      Q.meanLength (θ best) (le_max_right _ _) hμpos hA.2.1
      (fun w => (hB w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))) htyp')
  have hclass (c : ↥(returnClasses M v)) :
      M.CompleteComponent c.val.1 ∧ ∃ C : ↥(M.columnClusters c.val.1 v),
        c.val.2 = M.returnOrbit c.val.1 v C.val := by
    have h := (Finset.mem_filter.mp c.property).2
    obtain ⟨C, hC, he⟩ := h.2
    exact ⟨h.1, ⟨⟨C,hC⟩, he⟩⟩
  have hrates (c : ↥(returnClasses M v)) :
      ∃ K : ℝ, 0 ≤ K ∧
        Tendsto (fun n : ℕ => returnExpectation v n (M.orbitEnergy mode c.val.1 c.val.2) / n)
          atTop (𝓝 (θ c)) ∧
        ∀ n : ℕ, (n : ℝ) * θ c ≤ returnExpectation v n (M.orbitEnergy mode c.val.1 c.val.2) ∧
          returnExpectation v n (M.orbitEnergy mode c.val.1 c.val.2) ≤ (n : ℝ)*θ c+K := by
    obtain ⟨hJ,C,hC⟩ := hclass c
    let f := M.orbitEnergy mode c.val.1 c.val.2
    have hF : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ))
        (fun Y => f (Y.map Subtype.val).flatten) := by
      simpa only [f, hC, zero_mul, sub_zero] using
        centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C 0
    have he (n : ℕ) : plantingWeightedExpect (List.replicate n Q)
        (returnClassGroupedOrbitEnergy M mode c) = returnExpectation v n f := by
      have hword : returnClassGroupedOrbitEnergy (p := 1) M mode c =
          fun X => f ((X.map returnMacroLetterWord).flatten) := by
        funext X
        unfold returnClassGroupedOrbitEnergy f
        rw [returnMacroConcat_eq]
      rw [hword, show Q = baseReturnMacroLaw hb hv.1 1 from rfl,
        baseReturnMacro_expect_eq hb hv.1 n f hF, Nat.mul_one]
    have hθc := hθ c
    simp_rw [he] at hθc
    obtain ⟨a,K,hK,hlim,hbounds⟩ := returnOrbit_expectedRate M hb hM mode hJ hv C
    have hlim' : Tendsto (fun n : ℕ => returnExpectation v n f / n) atTop (𝓝 a) := by
      simpa only [f, hC] using hlim
    have ha : a = θ c := tendsto_nhds_unique hlim' hθc
    exact ⟨K,hK,hθc,by simpa only [hC,ha] using hbounds⟩
  choose Ks hKs hlimits hbounds using hrates
  let K := ∑ c, Ks c
  let a (c : ↥(returnClasses M v)) := θ c - θ best
  refine ⟨a,K,Finset.sum_nonneg (fun c _ => hKs c),⟨best,sub_self _⟩,
    fun c => sub_nonpos.mpr (hmax c),?_,?_⟩
  · intro c
    rw [activeOrbit_iff_rate M mode v c.val (θ c) (hlimits c), and_iff_right c.property,
      ← hμ, hm]
    exact sub_eq_zero.symm
  · intro c n
    let f := M.orbitEnergy mode c.val.1 c.val.2
    let ℓ (y : ReturnLetter v) : ℝ := y.val.length
    let len (Y : List (ReturnLetter v)) : ℝ := (Y.map Subtype.val).flatten.length
    let P := firstReturnLaw hb hv.1
    let S := List.replicate n P
    have hℓ (y : ReturnLetter v) : 0 ≤ ℓ y := Nat.cast_nonneg _
    have hlen : len = fun Y => (Y.map ℓ).sum := by
      funext Y
      induction Y with
      | nil => simp only [len, List.map_nil, List.flatten_nil, List.length_nil, Nat.cast_zero, List.sum_nil]
      | cons y ys ih =>
        simpa only [len, List.map_cons, List.flatten_cons, List.length_append,
          Nat.cast_add, List.sum_cons, ℓ] using congrArg (fun r : ℝ => ℓ y + r) ih
    obtain ⟨hJ,C,hC⟩ := hclass c
    have hF : PlantingLengthBound (fun x : ReturnLetter v => (x.val.length : ℝ))
        (fun Y => f (Y.map Subtype.val).flatten) := by
      simpa only [f, hC, zero_mul, sub_zero] using
        centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C 0
    have hL : PlantingLengthBound ℓ len := by
      refine ⟨0,1,fun Y => ?_⟩
      have h0 : 0 ≤ len Y := Nat.cast_nonneg _
      rw [abs_of_nonneg h0, hlen, zero_add, one_mul]
    have hLm : PlantingLengthBound ℓ (fun Y => m * len Y) := by
      obtain ⟨B₁,B₂,h⟩ := hL
      refine ⟨|m| * B₁, |m| * B₂, fun Y => ?_⟩
      rw [abs_mul, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h Y) (abs_nonneg m)
    have hOne : returnExpectation v 1 (fun w => (w.length : ℝ)) =
        plantingWeightedExpect (List.replicate 1 P) len :=
      returnExpectation_eq_plantingWeightedExpect hb hv.1
        (firstReturnWeight_length_summable hb hv.1) 1 (fun w => (w.length : ℝ)) hL
    have hμ' : Q.meanLength = returnExpectation v 1 (fun w => (w.length : ℝ)) := hμ
    have hP : P.meanLength = Q.meanLength := by
      rw [hμ', hOne, hlen, plantingWeightedExpect_sum_length P hℓ 1, Nat.cast_one, one_mul]
    have hlenMean : plantingWeightedExpect S len = (n : ℝ) * Q.meanLength := by
      rw [hlen]
      exact (plantingWeightedExpect_sum_length P hℓ n).trans (congrArg ((n : ℝ) * ·) hP)
    let F (w : List (Fin b)) := f w - m * w.length
    have hcent : PlantingLengthBound ℓ (fun Y => F (Y.map Subtype.val).flatten) := by
      simpa only [F, f, hC] using
        centeredReturnOrbitEnergy_plantingLengthBound M hM mode hJ hv C m
    have hf : plantingWeightedExpect S (fun Y => f (Y.map Subtype.val).flatten) =
        returnExpectation v n f :=
      (returnExpectation_eq_plantingWeightedExpect hb hv.1
        (firstReturnWeight_length_summable hb hv.1) n f hF).symm
    have hmean : returnExpectation v n F = returnExpectation v n f - (n : ℝ) * θ best := by
      rw [returnExpectation_eq_plantingWeightedExpect hb hv.1
        (firstReturnWeight_length_summable hb hv.1) n F hcent]
      change plantingWeightedExpect S (fun Y => f (Y.map Subtype.val).flatten - m * len Y) = _
      rw [plantingWeightedExpect_sub S _ _ hF hLm, plantingWeightedExpect_const_mul,
        hf, hlenMean, ← hm]
      ring
    change (n : ℝ) * a c ≤ returnExpectation v n F ∧
      returnExpectation v n F ≤ (n : ℝ) * a c + K
    rw [hmean]
    have hk : Ks c ≤ K := Finset.single_le_sum (fun i _ => hKs i) (Finset.mem_univ c)
    have hx := hbounds c n
    change (n : ℝ) * (θ c - θ best) ≤ returnExpectation v n f - (n : ℝ) * θ best ∧
      returnExpectation v n f - (n : ℝ) * θ best ≤ (n : ℝ) * (θ c - θ best) + K
    constructor <;> nlinarith only [hx.1,hx.2,hk]


end Agafonov.Algthermo.Energy
