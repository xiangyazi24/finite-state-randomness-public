module
public import Agafonov.MatrixNormality.ClassifierQueries.InputEncoding
public import Agafonov.MatrixNormality.ClassifierQueries.StationaryEncoding
public import Agafonov.MatrixNormality.ClassifierQueries.SupportMasks
@[expose] public section

/-!
# Classifier queries from the binary input

The finite payload suffices to generate the support query and the
canonical stationary query of Bienvenu, Cifuentes and Gimbert, Theorem 36
(arXiv:2604.12457v1). The input promises are used in correctness only.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open Canny.ETR

def isolatedRootFormula {q m : ℕ} (e : EntryPayload)
    (a : Fin q) (i j : Fin m) : T36ETRFormula (t36StationaryVars q m) :=
  let k := t36StationaryEntryVar a i j
  .and
    (.and
      (.eqZero (t36IntegerPolynomialPoly e.polynomial k))
      (.ltZero (T36Poly.sub (.const e.lower) (.var k))))
    (.ltZero (T36Poly.sub (.var k) (.const e.upper)))

def entriesFormula (x : InputPayload) :
    T36ETRFormula (t36StationaryVars x.letters x.dimension) :=
  t36StationaryAndFin fun a : Fin x.letters =>
    t36StationaryAndFin fun i : Fin x.dimension =>
      t36StationaryAndFin fun j : Fin x.dimension =>
        match x.entry? a.val i.val j.val with
        | some e => isolatedRootFormula e a i j
        | none => t36ConstFalse _

/-- Build the canonical ETR query from the parsed dimensions and entries. -/
def InputPayload.stationaryBits (x : InputPayload) : List Bool :=
  let q := x.letters
  let m := x.dimension
  (integerFormula (t36AndList
    [entriesFormula x,
     t36StationaryRowEquations q m,
     t36StationaryMassEquation q m,
     t36StationaryInvariantEquations q m,
     t36StationaryDefectEquations q m,
     t36StationaryAnnihilatorEquations q m])).encode

/-- Build the positivity table from the stored sign tags. -/
def InputPayload.positiveTable (x : InputPayload) : T36PositiveTable x.letters x.dimension :=
  fun a i j =>
    match x.entry? a.val i.val j.val with
    | some e => decide (e.sign = AlgebraicRealSign.positive)
    | none => false

private theorem payload_positiveTable {q m : ℕ} (I : T36InputCode q m) :
    (InputPayload.ofCode I).positiveTable = t36PositiveTable I.entries.entries := by
  funext a i j
  change Fin q at a
  change Fin m at i j
  change (match (InputPayload.ofCode I).entry? a.val i.val j.val with
          | some e => decide (e.sign = AlgebraicRealSign.positive)
          | none => false) = _
  rw [InputPayload.entry?_ofCode I a i j]
  change decide ((I.entries.entries a i j).sign = AlgebraicRealSign.positive) =
    (match (I.entries.entries a i j).sign with
    | .positive => true
    | .negative => false
    | .zero => false)
  cases (I.entries.entries a i j).sign <;> decide

private theorem payload_entriesFormula {q m : ℕ} (I : T36InputCode q m) :
    entriesFormula (InputPayload.ofCode I) = t36StationaryEntries I := by
  unfold entriesFormula t36StationaryEntries
  congr 1
  funext a
  congr 1
  funext i
  congr 1
  funext j
  change Fin q at a
  change Fin m at i j
  rw [InputPayload.entry?_ofCode I a i j]
  rfl

private theorem payload_stationaryBits {q m : ℕ} (I : T36InputCode q m) :
    (InputPayload.ofCode I).stationaryBits = stationaryQueryBits I := by
  unfold InputPayload.stationaryBits stationaryQueryBits t36StationaryOpenETR
  rw [payload_entriesFormula]
  rfl

/-- Read a binary input and produce the support test and the ETR instance. -/
def classifierQueries (bits : List Bool) : Option (Bool × List Bool) := do
  let x ← InputPayload.decode bits
  return (caseZeroViaMasks x.positiveTable, x.stationaryBits)

/-- For every certified input the binary frontend produces its two queries. -/
theorem classifierQueries_inputBits {q m : ℕ} (I : T36InputCode q m) :
    classifierQueries (inputBits I) =
      some ((t36ExactFlags I).caseZero, stationaryQueryBits I) := by
  simp [classifierQueries, inputBits_decode, payload_positiveTable, payload_stationaryBits]
  exact caseZeroViaMasks_correct I

/-- Recover the three flags from the answers to the support and stationary queries. -/
def flagsOfAnswers (zero stationary : Bool) : T36CaseFlags :=
  ⟨zero, !zero && !stationary, stationary⟩

/-- A correct answer to the canonical stationary query completes the flag calculation. -/
theorem flagsOfAnswers_correct {q m : ℕ} (I : T36InputCode q m) {stationary : Bool}
    (h : stationary = true ↔ stationaryQueryBits I ∈ language) :
    flagsOfAnswers (caseZeroViaMasks (t36PositiveTable I.entries.entries)) stationary =
      t36ExactFlags I := by
  rw [caseZeroViaMasks_correct]
  obtain ⟨hz, ho, ht⟩ := t36EncodedReduction I
  have htwo : stationary = (t36ExactFlags I).caseTwo := Bool.eq_iff_iff.mpr (h.trans ht.symm)
  have hnot : stationary = false ↔ stationaryQueryBits I ∉ language := by
    cases stationary <;> simp_all
  have hone : (!(t36ExactFlags I).caseZero && !stationary) = (t36ExactFlags I).caseOne := by
    apply Bool.eq_iff_iff.mpr
    have he : (!(t36ExactFlags I).caseZero && !stationary) = true ↔
        (t36ExactFlags I).caseZero = false ∧ stationary = false := by
      cases (t36ExactFlags I).caseZero <;> cases stationary <;> decide
    exact he.trans ((and_congr Iff.rfl hnot).trans (by simpa only [hz] using ho.symm))
  generalize hFlags : t36ExactFlags I = flags at htwo hone ⊢
  cases flags with
  | mk zero one two =>
    exact congrArg₂ (T36CaseFlags.mk zero) hone htwo

end Agafonov.MatrixNormality.ClassifierQueries
