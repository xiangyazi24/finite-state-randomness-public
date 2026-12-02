import Agafonov.MatrixNormality.T36CaseZeroTable
import Agafonov.MatrixNormality.PseudoMixingLengthBound
import Mathlib.Data.List.Sublists

/-!
# Executable bottom-component certificates for Theorem 36

For Bienvenu, Cifuentes, and Gimbert, Theorem 36
(arXiv:2604.12457v1, pp. 33--35), the support and pseudo-mixing
conditions depend only on the strict-positivity table.

The finite certificate below follows the six clauses of
T36BottomComponentCertificate. In particular, that formal specification
uses the bound 2^m - 1 for its two bounded access clauses. For arbitrary
support-to-support reachability the same bound is sufficient. The
unbounded pseudo-mixing clause uses the configuration bound
2^(m*(m+1)) - 1. Sentence witnesses are enumerated separately with
length at most 2^(m*(m+1)).
-/

namespace Agafonov

/-- Every subset of the finite coordinate type, enumerated without
a noncomputable conversion from a finset to a list. -/
def t36AllSupports (m : ℕ) : List (Finset (Fin m)) :=
  ((List.finRange m).sublists).map List.toFinset

/-- Every support occurs in the constructive powerset list.
Its type already ensures that every listed element is a finite support. -/
theorem t36AllSupports_complete {m : ℕ}
    (E : Finset (Fin m)) :
    E ∈ t36AllSupports m := by
  let L : List (Fin m) :=
    (List.finRange m).filter (fun i => decide (i ∈ E))
  have hSub : List.Sublist L (List.finRange m) := by
    dsimp [L]
    exact List.filter_sublist
  have hSet : L.toFinset = E := by
    ext i
    simp [L]
  change E ∈ ((List.finRange m).sublists).map List.toFinset
  exact List.mem_map.mpr
    ⟨L, (List.mem_sublists).mpr hSub, hSet⟩

/-- A table word stabilizes a support and sends each of its singleton
subsupports either to that support or to the empty support
(Bienvenu--Cifuentes--Gimbert, Lemma 25). -/
def listPseudoMixesBool {q m : ℕ}
    (P : T36PositiveTable q m)
    (F : Finset (Fin m)) (w : List (Fin q)) : Bool :=
  decide
    ((supportSelectorOfTable P).run F w = F ∧
      ∀ i : Fin m, i ∈ F →
        (supportSelectorOfTable P).run {i} w = F ∨
          (supportSelectorOfTable P).run {i} w = ∅)

/-- Table pseudo-mixing agrees with the decoded algebraic family. -/
theorem listPseudoMixesBool_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (F : Finset (Fin m)) (w : List (Fin q)) :
    listPseudoMixesBool (t36PositiveTable C) F w = true ↔
      ListPseudoMixes (decodeAlgebraicMatrixFamily C) F w := by
  simp only [listPseudoMixesBool, decide_eq_true_eq, ListPseudoMixes,
    supportSelector_decode_eq_table C]

/-- Reachability between arbitrary table supports is decidable by
checking words of length at most 2^m - 1. -/
theorem t36ReachesBetweenBool_full_correct {q m : ℕ}
    (P : T36PositiveTable q m) (E F : Finset (Fin m)) :
    t36ReachesBetweenBool P E F (2 ^ m - 1) = true ↔
      (supportSelectorOfTable P).Reaches E F := by
  constructor
  · intro h
    obtain ⟨w, _hlen, hw⟩ :=
      (t36ReachesBetweenBool_correct P E F _).mp h
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hvlen, hvrun⟩ :=
      Selector.exists_word_satisfying_length_le_card_sub_one
        (supportSelectorOfTable P) E (fun G => G = F) ⟨w, hw⟩
    have hcard : Fintype.card (Finset (Fin m)) = 2 ^ m := by
      simp
    rw [hcard] at hvlen
    exact (t36ReachesBetweenBool_correct P E F _).mpr
      ⟨v, hvlen, hvrun⟩

/-- The full finite graph search is equivalent to unbounded
reachability for a decoded matrix family. -/
theorem t36ReachesBetweenBool_decoded_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (E F : Finset (Fin m)) :
    t36ReachesBetweenBool (t36PositiveTable C) E F (2 ^ m - 1) = true ↔
      (supportSelector (decodeAlgebraicMatrixFamily C)).Reaches E F := by
  rw [supportSelector_decode_eq_table C]
  exact t36ReachesBetweenBool_full_correct (t36PositiveTable C) E F

/-- The bounded table path is equivalent to the exact bounded path
predicate used in Theorem 36's finite certificate. -/
theorem t36ReachesBetweenBool_path_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (E F : Finset (Fin m)) (K : ℕ) :
    t36ReachesBetweenBool (t36PositiveTable C) E F K = true ↔
      T36BoundedSupportPath (decodeAlgebraicMatrixFamily C) E F K := by
  unfold T36BoundedSupportPath
  rw [t36ReachesBetweenBool_correct (t36PositiveTable C) E F K]
  constructor
  · rintro ⟨w, hwlen, hwrun⟩
    refine ⟨⟨w, hwlen⟩, ?_⟩
    rw [supportSelector_decode_eq_table C]
    exact hwrun
  · rintro ⟨⟨w, hwlen⟩, hwrun⟩
    refine ⟨w, hwlen, ?_⟩
    rw [← supportSelector_decode_eq_table C]
    exact hwrun

/-- Singleton-start bounded paths use the already executable
singleton reachability function. -/
theorem t36ReachesWithinBool_path_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (i : Fin m) (F : Finset (Fin m)) (K : ℕ) :
    t36ReachesWithinBool (t36PositiveTable C) i F K = true ↔
      T36BoundedSupportPath (decodeAlgebraicMatrixFamily C) {i} F K := by
  change t36ReachesBetweenBool (t36PositiveTable C) {i} F K = true ↔
    T36BoundedSupportPath (decodeAlgebraicMatrixFamily C) {i} F K
  exact t36ReachesBetweenBool_path_correct C {i} F K

/-- Existence of a pseudo-mixing word is tested at the uniform
configuration length bound of Lemma 25 and Theorem 36. -/
def t36HasPseudoMixerBool {q m : ℕ}
    (P : T36PositiveTable q m) (E : Finset (Fin m)) : Bool :=
  (t36WordsUpTo (q := q) (2 ^ (m * (m + 1)) - 1)).any
    (fun w => listPseudoMixesBool P E w)

/-- Every pseudo-mixer has a representative in the computed finite
list, by pseudoMixing_short_word. No positive-length premise is used. -/
theorem t36HasPseudoMixerBool_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (E : Finset (Fin m)) :
    t36HasPseudoMixerBool (t36PositiveTable C) E = true ↔
      ∃ w : List (Fin q),
        ListPseudoMixes (decodeAlgebraicMatrixFamily C) E w := by
  unfold t36HasPseudoMixerBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, _hw, htest⟩
    exact ⟨w, (listPseudoMixesBool_correct C E w).mp htest⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, hvlen⟩ :=
      pseudoMixing_short_word (decodeAlgebraicMatrixFamily C) E w hw
    refine ⟨v, t36WordsUpTo_complete _ v hvlen, ?_⟩
    exact (listPseudoMixesBool_correct C E v).mpr hv

/-- Six computable clauses of the bottom-component certificate:
nonemptiness, closedness, coordinate coverage, singleton access,
return from reachable nonempty closed supports, and existence of a
pseudo-mixer at each reachable support (Lemma 25, Theorem 36).

The two bounded path clauses use 2^m - 1 as in the formal
T36BottomComponentCertificate, rather than replacing its statement
by the sharper singleton-to-nonempty variant. -/
def t36BottomComponentCertificateBool {q m : ℕ}
    (P : T36PositiveTable q m) (F : Finset (Fin m)) : Bool :=
  decide
    (F.Nonempty ∧
      t36ClosedStateBool P F = true ∧
      (∀ i : Fin m, ∃ E : Finset (Fin m),
        t36ReachesBetweenBool P F E (2 ^ m - 1) = true ∧ i ∈ E) ∧
      (∀ i : Fin m,
        t36ReachesWithinBool P i F (2 ^ m - 1) = true) ∧
      (∀ i : Fin m, ∀ E : Finset (Fin m),
        t36ReachesBetweenBool P {i} E (2 ^ m - 1) = true →
          t36ClosedStateBool P E = true →
          E ≠ ∅ →
          t36ReachesBetweenBool P E F (2 ^ m - 1) = true) ∧
      (∀ E : Finset (Fin m),
        t36ReachesBetweenBool P F E (2 ^ m - 1) = true →
          t36HasPseudoMixerBool P E = true))

/-- The six Boolean clauses are exactly the six formal clauses of
the bottom-component certificate of Theorem 36. -/
theorem t36BottomComponentCertificateBool_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (F : Finset (Fin m)) :
    t36BottomComponentCertificateBool (t36PositiveTable C) F = true ↔
      T36BottomComponentCertificate (decodeAlgebraicMatrixFamily C) F := by
  unfold t36BottomComponentCertificateBool T36BottomComponentCertificate
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hNonempty, hClosed, hCover, hSingle, hReturn, hMix⟩
    refine ⟨hNonempty, (t36ClosedStateBool_correct C F).mp hClosed,
      ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨E, hPath, hi⟩ := hCover i
      exact ⟨E, (t36ReachesBetweenBool_path_correct C F E _).mp hPath, hi⟩
    · intro i
      exact (t36ReachesWithinBool_path_correct C i F _).mp (hSingle i)
    · intro i E hReach hClosedE hNe
      exact (t36ReachesBetweenBool_decoded_correct C E F).mp
        (hReturn i E
          ((t36ReachesBetweenBool_decoded_correct C {i} E).mpr hReach)
          ((t36ClosedStateBool_correct C E).mpr hClosedE)
          hNe)
    · intro E hReach
      exact (t36HasPseudoMixerBool_correct C E).mp
        (hMix E
          ((t36ReachesBetweenBool_decoded_correct C F E).mpr hReach))
  · rintro ⟨hNonempty, hClosed, hCover, hSingle, hReturn, hMix⟩
    refine ⟨hNonempty, (t36ClosedStateBool_correct C F).mpr hClosed,
      ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨E, hPath, hi⟩ := hCover i
      exact ⟨E, (t36ReachesBetweenBool_path_correct C F E _).mpr hPath, hi⟩
    · intro i
      exact (t36ReachesWithinBool_path_correct C i F _).mpr (hSingle i)
    · intro i E hReach hClosedE hNe
      exact (t36ReachesBetweenBool_decoded_correct C E F).mpr
        (hReturn i E
          ((t36ReachesBetweenBool_decoded_correct C {i} E).mp hReach)
          ((t36ClosedStateBool_correct C E).mp hClosedE)
          hNe)
    · intro E hReach
      exact (t36HasPseudoMixerBool_correct C E).mpr
        (hMix E
          ((t36ReachesBetweenBool_decoded_correct C F E).mp hReach))

/-- Enumerate all pairs of supports and words of length at most
2^(m*(m+1)), the BoundedSupportWord cap of the Case 1/2 sentences. -/
def t36SupportWordPairsTable (q m : ℕ) :
    List (Finset (Fin m) × List (Fin q)) :=
  (t36AllSupports m).flatMap (fun F =>
    (t36WordsUpTo (q := q) (2 ^ (m * (m + 1)))).map
      (fun w => (F, w)))

/-- Every support and every word satisfying the sentence's inclusive
length bound appears in the pair enumeration. -/
theorem t36SupportWordPairsTable_complete {q m : ℕ}
    (F : Finset (Fin m)) (w : List (Fin q))
    (hw : w.length ≤ 2 ^ (m * (m + 1))) :
    (F, w) ∈ t36SupportWordPairsTable q m := by
  unfold t36SupportWordPairsTable
  apply List.mem_flatMap.mpr
  refine ⟨F, t36AllSupports_complete F, ?_⟩
  exact List.mem_map.mpr
    ⟨w, t36WordsUpTo_complete _ w hw, rfl⟩

/-- The finite constant clause attached to a support-word pair:
bottom-component certificate, positive word length, and pseudo-mixing.
Theorem 36, Cases 1 and 2. -/
def t36PairClauseBool {q m : ℕ}
    (P : T36PositiveTable q m)
    (F : Finset (Fin m)) (w : List (Fin q)) : Bool :=
  (t36BottomComponentCertificateBool P F && decide (0 < w.length)) &&
    listPseudoMixesBool P F w

/-- The executable pair clause is the exact constant clause from the
finite Case 1/2 sentences of Theorem 36. -/
theorem t36PairClauseBool_correct {q m : ℕ}
    (C : AlgebraicMatrixFamilyCode q m)
    (F : Finset (Fin m)) (w : List (Fin q)) :
    t36PairClauseBool (t36PositiveTable C) F w = true ↔
      T36BottomComponentCertificate (decodeAlgebraicMatrixFamily C) F ∧
        0 < w.length ∧
        ListPseudoMixes (decodeAlgebraicMatrixFamily C) F w := by
  unfold t36PairClauseBool
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hCert, hLen⟩, hMix⟩
    exact ⟨(t36BottomComponentCertificateBool_correct C F).mp hCert,
      (decide_eq_true_eq).mp hLen,
      (listPseudoMixesBool_correct C F w).mp hMix⟩
  · rintro ⟨hCert, hLen, hMix⟩
    exact ⟨⟨(t36BottomComponentCertificateBool_correct C F).mpr hCert,
      (decide_eq_true_eq).mpr hLen⟩,
      (listPseudoMixesBool_correct C F w).mpr hMix⟩

end Agafonov

#print axioms Agafonov.t36AllSupports_complete
#print axioms Agafonov.listPseudoMixesBool_correct
#print axioms Agafonov.t36ReachesBetweenBool_full_correct
#print axioms Agafonov.t36ReachesBetweenBool_decoded_correct
#print axioms Agafonov.t36ReachesBetweenBool_path_correct
#print axioms Agafonov.t36ReachesWithinBool_path_correct
#print axioms Agafonov.t36HasPseudoMixerBool_correct
#print axioms Agafonov.t36BottomComponentCertificateBool_correct
#print axioms Agafonov.t36SupportWordPairsTable_complete
#print axioms Agafonov.t36PairClauseBool_correct
