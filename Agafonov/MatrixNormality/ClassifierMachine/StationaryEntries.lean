module
public import Agafonov.MatrixNormality.ClassifierMachine.PolynomialWriter
public import Agafonov.MatrixNormality.ClassifierMachine.StationaryEquations
public import Agafonov.MatrixNormality.ClassifierMachine.SupportRead
public import Agafonov.MatrixNormality.ClassifierQueries.StationaryEncoding
@[expose] public section

/-! # Isolated-root atoms from physically read entry records

Integer polynomial trees are translated by the bounded rose-tree writer.
Both rational interval bounds are written using cross-multiplication by
their positive denominators. The pure mathematical semantics agrees with
the original isolated-root clause, without copying its denominator trees.
-/
namespace Agafonov.MatrixNormality.ClassifierMachine

open LeanCanny LeanCanny.ETR LeanCanny.Encoding.Brackets
open Agafonov.MatrixNormality.ClassifierQueries
open NatWriter TermWriter FormulaWriter

@[simp] theorem nativeData_bit (b : Bool) :
    nativeData (Canny.ETR.Codec.bit b) = Codec.bit b := by
  cases b <;> simp [Canny.ETR.Codec.bit, Codec.bit, nativeData]

@[simp] theorem nativeData_natural (n : ℕ) :
    nativeData (Canny.ETR.Codec.natural n) = Codec.natural n := by
  simp [Canny.ETR.Codec.natural, Codec.natural, nativeData, List.map_map, Function.comp_def]

@[simp] theorem nativeData_integer (z : ℤ) :
    nativeData (Canny.ETR.Codec.integer z) = Codec.integer z := by
  cases z <;> simp [Canny.ETR.Codec.integer, Codec.integer, nativeData]

/-- Read the specified fixed field of a physically read entry. -/
def entryField (field : ℕ) (z : Word) : Word :=
  indexedChild (pair (entryWord z) (List.replicate field true))

theorem entryField_mem_FP (field : ℕ) : entryField field ∈ FP :=
  indexedChild_pair_mem_FP entryWord_mem_FP (constFn_mem_FP _)

private theorem entryWord_payload {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    ∃ d : Canny.Data,
      EncodedPolynomialField (I.entries.entries a i j).polynomial d ∧
      entryWord (signQuery (inputBits I) a.val i.val j.val) =
        (Canny.Data.l [d,
          .l [Canny.ETR.Codec.integer (I.entries.entries a i j).lower.num,
            Canny.ETR.Codec.natural (I.entries.entries a i j).lower.den],
          .l [Canny.ETR.Codec.integer (I.entries.entries a i j).upper.num,
            Canny.ETR.Codec.natural (I.entries.entries a i j).upper.den],
          Canny.ETR.Codec.unary (match (I.entries.entries a i j).sign with
            | .negative => 0 | .zero => 1 | .positive => 2)]).toBits := by
  obtain ⟨p, hp, he⟩ := inputBits_entryPayloadTree I
  refine ⟨p a i j, hp a i j, ?_⟩
  unfold signQuery entryWord signInput signLetterIndex signSourceIndex
  simp only [pairFst_pair, pairSnd_pair, he, entriesField_header,
    indexedChild_local, List.length_ofFn, List.getElem_ofFn, a.isLt, i.isLt, j.isLt]
  rfl

/-- The integer expression corresponding to a polynomial with one indexed variable. -/
def indexedIntegerPolynomial (k : ℕ) : IntegerPolynomial → Term
  | .constant c => .const c
  | .indeterminate => .var k
  | .add p q => .add (indexedIntegerPolynomial k p) (indexedIntegerPolynomial k q)
  | .multiply p q => .mul (indexedIntegerPolynomial k p) (indexedIntegerPolynomial k q)
  | .negate p => .mul (.const (-1)) (indexedIntegerPolynomial k p)

theorem indexedIntegerPolynomial_eval (k : ℕ) (p : IntegerPolynomial) (v : ℕ → ℝ) :
    (indexedIntegerPolynomial k p).eval v = p.eval (v k) := by
  induction p <;> simp_all [indexedIntegerPolynomial, Term.eval, IntegerPolynomial.eval]

private theorem translated_polynomialField (k : ℕ) {p : IntegerPolynomial} {d : Canny.Data}
    (hd : EncodedPolynomialField p d) :
    PolynomialWriter.translate k (nativeData d) = (indexedIntegerPolynomial k p).toData := by
  induction hd <;> simp_all [nativeData, PolynomialWriter.translate,
    PolynomialWriter.unary_eq_iff, indexedIntegerPolynomial, Term.toData, NNF.two]

/-- The requested entry's original variable index in the stationary formula. -/
def entryVariableIndex : NatWriter :=
  let m := dimensions 3
  coordinate 2 * (m*m) + coordinate 1*m + coordinate 0

-- Keep the source reader and serializer abstract while composing their
-- certificates: elaboration need not unfold the physical indexed reader.
theorem termReader_mem_FP (read : Word → Word) (f : Word → Term)
    (hr : read ∈ FP) (hf : (fun z => (f z).toData.toBits) ∈ FP) :
    (fun z => (f (read z)).toData.toBits) ∈ FP :=
  mem_FP_comp (f := read) (g := fun z => (f z).toData.toBits) hr hf

theorem termView_mem_FP :
    (fun z => (TermView.term z).toData.toBits) ∈ FP :=
  mem_FP_of_eq (f := TermView.normalize)
    (g := fun z => (TermView.term z).toData.toBits)
    TermView.normalize_mem_FP TermView.normalize_eq_term

/-- A polynomial field together with its unary variable index. -/
def entryPolynomialPacket (z : Word) : Word :=
  pair (entryField 0 z) (List.replicate (entryVariableIndex.value z) true)

theorem entryPolynomialPacket_mem_FP : entryPolynomialPacket ∈ FP := by
  unfold entryPolynomialPacket
  exact mem_FP_pair (f := entryField 0)
    (g := fun z => List.replicate (entryVariableIndex.value z) true)
    (entryField_mem_FP 0) entryVariableIndex.unary.mem_FP

/-- Numeric polynomial writer, composing the physical tree reader with the
bounded dynamic-stack translation and validated ETR term view. -/
noncomputable def entryPolynomial : TermWriter :=
  ⟨fun z => PolynomialWriter.term (entryPolynomialPacket z),
    termReader_mem_FP entryPolynomialPacket PolynomialWriter.term
      entryPolynomialPacket_mem_FP PolynomialWriter.term_mem_FP⟩

/-- Physical numerator field of the selected rational entry. -/
def intervalNumeratorField (field : ℕ) : Word → Word :=
  firstChild ∘ entryField field

private theorem intervalNumeratorField_mem_FP (field : ℕ) :
    intervalNumeratorField field ∈ FP := by
  unfold intervalNumeratorField
  exact mem_FP_comp (f := entryField field) (g := firstChild)
    (entryField_mem_FP field) firstChild_mem_FP

/-- Wrap the integer payload as an ETR constant. -/
def intervalNumeratorBits (field : ℕ) (z : Word) : Word :=
  Codec.taggedOne 0 (intervalNumeratorField field z)

theorem intervalNumeratorBits_mem_FP (field : ℕ) :
    intervalNumeratorBits field ∈ FP := by
  unfold intervalNumeratorBits
  exact Codec.taggedOne_mem_FP 0 (field := intervalNumeratorField field)
    (intervalNumeratorField_mem_FP field)

/-- Numerator of one of the two rational intervals, with the integer payload
reused verbatim inside an ETR constant term. -/
noncomputable def intervalNumerator (field : ℕ) : TermWriter :=
  ⟨fun z => TermView.term (intervalNumeratorBits field z),
    termReader_mem_FP (intervalNumeratorBits field) TermView.term
      (intervalNumeratorBits_mem_FP field) termView_mem_FP⟩

/-- Physical unsigned denominator field. -/
def intervalDenominatorField (field : ℕ) : Word → Word :=
  NNF.second ∘ entryField field

private theorem intervalDenominatorField_mem_FP (field : ℕ) :
    intervalDenominatorField field ∈ FP := by
  unfold intervalDenominatorField
  exact mem_FP_comp (f := entryField field) (g := NNF.second)
    (entryField_mem_FP field) NNF.second_mem_FP

/-- Prepend the nonnegative integer sign. -/
def intervalDenominatorInteger (field : ℕ) (z : Word) : Word :=
  Codec.taggedOne 0 (intervalDenominatorField field z)

private theorem intervalDenominatorInteger_mem_FP (field : ℕ) :
    intervalDenominatorInteger field ∈ FP := by
  unfold intervalDenominatorInteger
  exact Codec.taggedOne_mem_FP 0 (field := intervalDenominatorField field)
    (intervalDenominatorField_mem_FP field)

/-- Wrap the positive-denominator integer as an ETR constant. -/
def intervalDenominatorBits (field : ℕ) (z : Word) : Word :=
  Codec.taggedOne 0 (intervalDenominatorInteger field z)

theorem intervalDenominatorBits_mem_FP (field : ℕ) :
    intervalDenominatorBits field ∈ FP := by
  unfold intervalDenominatorBits
  exact Codec.taggedOne_mem_FP 0 (field := intervalDenominatorInteger field)
    (intervalDenominatorInteger_mem_FP field)

/-- Positive denominator, with sign zero prepended to its natural payload. -/
noncomputable def intervalDenominator (field : ℕ) : TermWriter :=
  ⟨fun z => TermView.term (intervalDenominatorBits field z),
    termReader_mem_FP (intervalDenominatorBits field) TermView.term
      (intervalDenominatorBits_mem_FP field) termView_mem_FP⟩

noncomputable def isolatedEntry : FormulaWriter :=
  conj (conj (eqZero entryPolynomial)
    (ltZero (intervalNumerator 1 - intervalDenominator 1 * TermWriter.var entryVariableIndex)))
    (ltZero (intervalDenominator 2 * TermWriter.var entryVariableIndex - intervalNumerator 2))

/-- The exact algebraic entries are pinned by one physically generated root
equation and two cleared interval inequalities for every coordinate. -/
noncomputable def stationaryEntries : FormulaWriter :=
  rangeConj (letters 0) (rangeConj (dimensions 1) (rangeConj (dimensions 2) isolatedEntry))

private theorem entryVariableIndex_inputBits {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    entryVariableIndex.value (signQuery (inputBits I) a.val i.val j.val) =
      (t36StationaryEntryVar a i j).val := by
  simp [entryVariableIndex, signQuery, dimensions, coordinate, ancestor,
    t36StationaryEntryVar, t36EntryVar, t36EntryIndex]

-- The four-field record has fixed width; provide these bounds explicitly
-- rather than asking simp to discharge the dependent indexedChild premises.
private theorem entryField_at0 {z : Word} {p l u t : Canny.Data}
    (h : entryWord z = (Canny.Data.l [p,l,u,t]).toBits) :
    entryField 0 z = p.toBits := by
  unfold entryField
  rw [h]
  exact indexedChild_local [p,l,u,t] 0 (by simp)

private theorem entryField_at1 {z : Word} {p l u t : Canny.Data}
    (h : entryWord z = (Canny.Data.l [p,l,u,t]).toBits) :
    entryField 1 z = l.toBits := by
  unfold entryField
  rw [h]
  exact indexedChild_local [p,l,u,t] 1 (by simp)

private theorem entryField_at2 {z : Word} {p l u t : Canny.Data}
    (h : entryWord z = (Canny.Data.l [p,l,u,t]).toBits) :
    entryField 2 z = u.toBits := by
  unfold entryField
  rw [h]
  exact indexedChild_local [p,l,u,t] 2 (by simp)

private theorem entryPolynomial_at {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    entryPolynomial.value (signQuery (inputBits I) a.val i.val j.val) =
      indexedIntegerPolynomial (t36StationaryEntryVar a i j).val
        (I.entries.entries a i j).polynomial := by
  obtain ⟨d, hd, he⟩ := entryWord_payload I a i j
  have hf := entryField_at0 (z := signQuery (inputBits I) a.val i.val j.val) he
  simp only [entryPolynomial, entryPolynomialPacket, hf, entryVariableIndex_inputBits]
  unfold PolynomialWriter.term
  rw [← nativeData_bits d, PolynomialWriter.transform_toBits,
    translated_polynomialField _ hd, TermView.term_toBits]

private theorem lowerNumerator_at {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (intervalNumerator 1).value (signQuery (inputBits I) a.val i.val j.val) =
      .const (I.entries.entries a i j).lower.num := by
  obtain ⟨d, _, he⟩ := entryWord_payload I a i j
  have hf := entryField_at1 (z := signQuery (inputBits I) a.val i.val j.val) he
  simp only [intervalNumerator, intervalNumeratorBits, intervalNumeratorField,
    Function.comp_apply, hf, firstChild_local]
  rw [← nativeData_bits (Canny.ETR.Codec.integer _), nativeData_integer,
    Codec.taggedOne_toBits]
  simpa only [Term.toData] using
    (TermView.term_toBits (Term.const (I.entries.entries a i j).lower.num))

private theorem upperNumerator_at {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (intervalNumerator 2).value (signQuery (inputBits I) a.val i.val j.val) =
      .const (I.entries.entries a i j).upper.num := by
  obtain ⟨d, _, he⟩ := entryWord_payload I a i j
  have hf := entryField_at2 (z := signQuery (inputBits I) a.val i.val j.val) he
  simp only [intervalNumerator, intervalNumeratorBits, intervalNumeratorField,
    Function.comp_apply, hf, firstChild_local]
  rw [← nativeData_bits (Canny.ETR.Codec.integer _), nativeData_integer,
    Codec.taggedOne_toBits]
  simpa only [Term.toData] using
    (TermView.term_toBits (Term.const (I.entries.entries a i j).upper.num))

private theorem lowerDenominator_at {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (intervalDenominator 1).value (signQuery (inputBits I) a.val i.val j.val) =
      .const ((I.entries.entries a i j).lower.den : ℤ) := by
  obtain ⟨d, _, he⟩ := entryWord_payload I a i j
  have hf := entryField_at1 (z := signQuery (inputBits I) a.val i.val j.val) he
  simp only [intervalDenominator, intervalDenominatorBits, intervalDenominatorInteger,
    intervalDenominatorField, Function.comp_apply, hf, NNF.second,
    remainingChildren_local, firstChild_local]
  rw [← nativeData_bits (Canny.ETR.Codec.natural _), nativeData_natural,
    Codec.taggedOne_toBits, Codec.taggedOne_toBits]
  rw [← Int.ofNat_eq_natCast]
  simpa only [Term.toData, Codec.integer] using
    (TermView.term_toBits (Term.const (Int.ofNat (I.entries.entries a i j).lower.den)))

private theorem upperDenominator_at {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) :
    (intervalDenominator 2).value (signQuery (inputBits I) a.val i.val j.val) =
      .const ((I.entries.entries a i j).upper.den : ℤ) := by
  obtain ⟨d, _, he⟩ := entryWord_payload I a i j
  have hf := entryField_at2 (z := signQuery (inputBits I) a.val i.val j.val) he
  simp only [intervalDenominator, intervalDenominatorBits, intervalDenominatorInteger,
    intervalDenominatorField, Function.comp_apply, hf, NNF.second,
    remainingChildren_local, firstChild_local]
  rw [← nativeData_bits (Canny.ETR.Codec.natural _), nativeData_natural,
    Codec.taggedOne_toBits, Codec.taggedOne_toBits]
  rw [← Int.ofNat_eq_natCast]
  simpa only [Term.toData, Codec.integer] using
    (TermView.term_toBits (Term.const (Int.ofNat (I.entries.entries a i j).upper.den)))

private theorem lower_cleared (r : ℚ) (x : ℝ) :
    (r.num : ℝ) - (r.den : ℝ) * x < 0 ↔ (r : ℝ) < x := by
  rw [sub_lt_zero]
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  simpa [Rat.cast_def, mul_comm] using
    (div_lt_iff₀ hd : ((r.num : ℝ) / (r.den : ℝ)) < x ↔ _).symm

private theorem upper_cleared (r : ℚ) (x : ℝ) :
    (r.den : ℝ) * x - (r.num : ℝ) < 0 ↔ x < (r : ℝ) := by
  rw [sub_lt_zero]
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  simpa [Rat.cast_def, mul_comm] using
    (lt_div_iff₀ hd : x < ((r.num : ℝ) / (r.den : ℝ)) ↔ _).symm

private theorem isolatedEntry_holds {q m : ℕ} (I : T36InputCode q m)
    (a : Fin q) (i j : Fin m) (v : ℕ → ℝ) :
    (isolatedEntry.value (signQuery (inputBits I) a.val i.val j.val)).Holds v ↔
      T36ETREval (t36StationaryEntryAtom (I.entries.entries a i j) a i j)
        (fun k => v k.val) := by
  simp only [isolatedEntry, holds_conj, holds_eqZero, holds_ltZero, eval_sub, eval_mul,
    eval_variable, entryVariableIndex_inputBits, entryPolynomial_at, indexedIntegerPolynomial_eval,
    lowerNumerator_at, upperNumerator_at, lowerDenominator_at, upperDenominator_at,
    Term.eval, Int.cast_natCast, lower_cleared, upper_cleared]
  simp [t36StationaryEntryAtom, T36ETREval, t36IntegerPolynomialPoly_eval,
    T36Poly.eval_sub, T36Poly.eval_var, T36Poly.eval_const]

/-- Choose the actual finite range before descending beneath its binder. -/
private theorem holds_entry_range (n : NatWriter) (f : FormulaWriter)
    (z : Word) (v : ℕ → ℝ) {k : ℕ} (h : n.value z = k) :
    ((rangeConj n f).value z).Holds v ↔
      ∀ i : Fin k, (f.value (pair z (List.replicate i.val true))).Holds v := by
  rw [holds_rangeConj]
  exact Iff.intro (fun H i => H (Fin.cast h.symm i)) (fun H i => H (Fin.cast h i))

theorem stationaryEntries_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryEntries.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryEntries I) (fun i => v i.val) := by
  have hletters (f : FormulaWriter) :
      ((rangeConj (letters 0) f).value (inputBits I)).Holds v ↔
      ∀ a : Fin q, (f.value (pair (inputBits I) (List.replicate a.val true))).Holds v :=
    holds_entry_range _ _ _ _ (by simp [letters, ancestor])
  have hdimensions1 (z0 : Word) (f : FormulaWriter) :
      ((rangeConj (dimensions 1) f).value (pair (inputBits I) z0)).Holds v ↔
      ∀ i : Fin m,
        (f.value (pair (pair (inputBits I) z0) (List.replicate i.val true))).Holds v :=
    holds_entry_range _ _ _ _ (by simp [dimensions, ancestor])
  have hdimensions2 (z0 z1 : Word) (f : FormulaWriter) :
      ((rangeConj (dimensions 2) f).value (pair (pair (inputBits I) z0) z1)).Holds v ↔
      ∀ j : Fin m, (f.value (pair (pair (pair (inputBits I) z0) z1)
        (List.replicate j.val true))).Holds v :=
    holds_entry_range _ _ _ _ (by simp [dimensions, ancestor])
  simp only [stationaryEntries, hletters, hdimensions1, hdimensions2,
    t36StationaryEntries, t36StationaryAndFin_eval]
  exact forall_congr' (fun a => forall_congr' (fun i => forall_congr'
    (fun j => isolatedEntry_holds I a i j v)))

/-- The complete semantically equivalent ETR formula, built by native FP
machines. The writer accepts arbitrary binary inputs and always terminates. -/
noncomputable def stationaryFormulaWriter : FormulaWriter :=
  conj stationaryEntries stationaryLinearClauses

noncomputable def nativeStationaryQuery (bits : Word) : Word :=
  (stationaryFormulaWriter.value bits).encode

theorem nativeStationaryQuery_mem_FP : nativeStationaryQuery ∈ FP :=
  stationaryFormulaWriter.certified

theorem nativeStationaryFormula_holds {q m : ℕ} (I : T36InputCode q m) (v : ℕ → ℝ) :
    (stationaryFormulaWriter.value (inputBits I)).Holds v ↔
      T36ETREval (t36StationaryOpenETR I) (fun i => v i.val) := by
  simp [stationaryFormulaWriter, stationaryLinearClauses, stationaryEntries_holds,
    stationaryRows_holds, stationaryMass_holds, stationaryInvariants_holds,
    stationaryDefects_holds, stationaryAnnihilators_holds, t36StationaryOpenETR,
    t36AndList_eval]

/-- The alternative ETR syntax has exactly the original stationary query's
membership semantics on every certified input. -/
theorem nativeStationaryQuery_inputBits {q m : ℕ} (I : T36InputCode q m) :
    nativeStationaryQuery (inputBits I) ∈ LeanCanny.ETR.language ↔
      stationaryQueryBits I ∈ Canny.ETR.language := by
  unfold nativeStationaryQuery
  rw [LeanCanny.ETR.encode_mem_language, Formula.Satisfiable,
    stationaryQueryBits_mem_iff, t36StationaryETR_satisfiable_iff_open]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i => v i.val, (nativeStationaryFormula_holds I v).mp hv⟩
  · rintro ⟨v, hv⟩
    let w : ℕ → ℝ := fun i => if hi : i < t36StationaryVars q m then v ⟨i, hi⟩ else 0
    refine ⟨w, (nativeStationaryFormula_holds I w).mpr ?_⟩
    have hr : (fun i : Fin (t36StationaryVars q m) => w i.val) = v := by
      funext i
      simp [w, i.isLt]
    rwa [hr]

end Agafonov.MatrixNormality.ClassifierMachine
