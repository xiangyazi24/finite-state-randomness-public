module
public import Agafonov.MatrixNormality.Classifier.BoundedReduction
public import Agafonov.MatrixNormality.ClassifierQueries.Canny.Encoding
public import Agafonov.MatrixNormality.ClassifierQueries.RationalTerm
@[expose] public section

/-!
# The stationary query in the canonical ETR language

For Bienvenu, Cifuentes and Gimbert, Theorem 36 (arXiv:2604.12457v1),
the open stationary formula can be supplied to the integer-term ETR codec.
The language existentially quantifies all variables in that body.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

open Canny.ETR

/-- Translate a quantifier-free body to the integer-term formula grammar.
An inner existential is outside the admitted fragment. -/
def integerFormula : {n : ℕ} → T36ETRFormula n → Formula
  | _, .eqZero p => .eqZero (integerTerms p).numerator
  | _, .ltZero p => .ltZero (integerTerms p).numerator
  | _, .and p q => .and (integerFormula p) (integerFormula q)
  | _, .or p q => .or (integerFormula p) (integerFormula q)
  | _, .not p => .not (integerFormula p)
  | _, .exists _ => .falsum

/-- Integer translation preserves truth at every valuation of the free variables. -/
theorem integerFormula_holds {n : ℕ} {p : T36ETRFormula n}
    (hp : T36ETRQuantifierFree p) (v : ℕ → ℝ) :
    (integerFormula p).Holds v ↔ T36ETREval p (fun i => v i.val) := by
  induction hp with
  | eqZero p =>
    have hd := (integerTerms_denominator_pos p v).ne'
    simp [integerFormula, Formula.Holds, T36ETREval, integerTerms_numerator_eval, hd]
  | ltZero p =>
    change (integerTerms p).numerator.eval v < 0 ↔ p.eval (fun i => v i.val) < 0
    rw [integerTerms_numerator_eval]
    simpa only [zero_mul] using
      (mul_lt_mul_iff_left₀ (integerTerms_denominator_pos p v) :
        p.eval (fun i => v i.val) * (integerTerms p).denominator.eval v <
          0 * (integerTerms p).denominator.eval v ↔ _)
  | conj _ _ ihp ihq => exact and_congr ihp ihq
  | disj _ _ ihp ihq => exact or_congr ihp ihq
  | neg _ ih => exact not_congr ih

/-- The stationary query as a canonical binary ETR instance. -/
def stationaryQueryBits {q m : ℕ} (I : T36InputCode q m) : List Bool :=
  (integerFormula (t36StationaryOpenETR I)).encode

/-- The binary instance is satisfiable exactly when the stationary query is. -/
theorem stationaryQueryBits_mem_iff {q m : ℕ} (I : T36InputCode q m) :
    stationaryQueryBits I ∈ language ↔ T36ETRSatisfiable (t36StationaryETR I) := by
  unfold stationaryQueryBits
  rw [encode_mem_language, t36StationaryETR_satisfiable_iff_open, Formula.Satisfiable]
  have hp := t36StationaryOpenETR_quantifierFree I
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i => v i.val, (integerFormula_holds hp v).mp hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨Formula.extend v, (integerFormula_holds hp _).mpr ?_⟩
    have he : (fun i : Fin (t36StationaryVars q m) => Formula.extend v i.val) = v := by
      funext i
      simp [Formula.extend, i.isLt]
    rwa [he]

/-- One binary ETR membership query and one Boolean support scan recover all flags. -/
theorem t36EncodedReduction {q m : ℕ} (I : T36InputCode q m) :
    Classifier.caseZeroViaSupports I = (t36ExactFlags I).caseZero ∧
    ((t36ExactFlags I).caseOne = true ↔
      Classifier.caseZeroViaSupports I = false ∧ stationaryQueryBits I ∉ language) ∧
    ((t36ExactFlags I).caseTwo = true ↔ stationaryQueryBits I ∈ language) := by
  obtain ⟨_, _, _, hz, ho, ht⟩ := Classifier.t36BoundedReduction I
  simp only [stationaryQueryBits_mem_iff]
  exact ⟨hz, ho, ht⟩

end Agafonov.MatrixNormality.ClassifierQueries
