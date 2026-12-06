module
public import Agafonov.MatrixNormality.T36CertificateTable
@[expose] public section

/-!
# Predecessor layers for the Case 0 test

For Theorem 36 of Bienvenu, Cifuentes, and Gimbert (arXiv:2604.12457v1),
compute backward reachability from the empty support. The finite capacity
bound counts one Boolean slot per support rather than listing words.
-/

namespace Agafonov.MatrixNormality.Classifier

/-- Supports that can reach the target after at most the given number of letters. -/
def supportLayer {q m : ℕ} (P : T36PositiveTable q m) (target : Finset (Fin m)) :
    ℕ → Finset (Finset (Fin m))
  | 0 => {target}
  | k + 1 =>
    let prev := supportLayer P target k
    Finset.univ.filter fun E =>
      E ∈ prev ∨ ∃ a : Fin q, (supportSelectorOfTable P).step E a ∈ prev

/-- A predecessor layer recognizes the bounded support paths in Theorem 36. -/
theorem mem_supportLayer_iff {q m : ℕ} (P : T36PositiveTable q m)
    (target E : Finset (Fin m)) (k : ℕ) :
    E ∈ supportLayer P target k ↔
      ∃ w : List (Fin q), w.length ≤ k ∧ (supportSelectorOfTable P).run E w = target := by
  induction k generalizing E with
  | zero =>
      constructor
      · intro h
        exact ⟨[], Nat.le_refl 0, Finset.mem_singleton.mp h⟩
      · rintro ⟨w, hlen, hrun⟩
        have hw : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
        subst w
        exact Finset.mem_singleton.mpr hrun
  | succ k ih =>
      simp only [supportLayer, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨a, ha⟩)
        · obtain ⟨w, hw, hrun⟩ := (ih E).mp h
          exact ⟨w, Nat.le_succ_of_le hw, hrun⟩
        · obtain ⟨w, hw, hrun⟩ := (ih _).mp ha
          exact ⟨a :: w, Nat.succ_le_succ hw, hrun⟩
      · rintro ⟨w, hw, hrun⟩
        cases w with
        | nil => exact Or.inl ((ih E).mpr ⟨[], Nat.zero_le _, hrun⟩)
        | cons a w =>
            exact Or.inr ⟨a, (ih _).mpr ⟨w, Nat.le_of_succ_le_succ hw, hrun⟩⟩

/-- At the finite support bound, the layer captures all support paths. -/
theorem mem_saturatedSupportLayer_iff {q m : ℕ} (P : T36PositiveTable q m)
    (target E : Finset (Fin m)) :
    E ∈ supportLayer P target (2 ^ m - 1) ↔ (supportSelectorOfTable P).Reaches E target := by
  rw [mem_supportLayer_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · intro h
    obtain ⟨w, hlen, hw⟩ :=
      Selector.exists_word_satisfying_length_le_card_sub_one
        (supportSelectorOfTable P) E (fun G => G = target) h
    exact ⟨w, by simpa using hlen, hw⟩

/-- The Boolean membership slots in the constructive support enumeration. -/
def supportLayerBits {m : ℕ} (layer : Finset (Finset (Fin m))) : List Bool :=
  (t36AllSupports m).map fun E => decide (E ∈ layer)

/-- Look up a support in a membership vector in the constructive support enumeration. -/
def readSupportBit {m : ℕ} (bits : List Bool) (E : Finset (Fin m)) : Bool :=
  (bits[(t36AllSupports m).findIdx (fun G => decide (G = E))]?).getD false

/-- Looking up an encoded layer recovers the corresponding membership bit. -/
theorem readSupportBit_correct {m : ℕ} (layer : Finset (Finset (Fin m)))
    (E : Finset (Fin m)) :
    readSupportBit (supportLayerBits layer) E = decide (E ∈ layer) := by
  let xs := t36AllSupports m
  let isTarget := fun G => decide (G = E)
  have hi : xs.findIdx isTarget < xs.length :=
    List.findIdx_lt_length_of_exists ⟨E, t36AllSupports_complete E, by simp [isTarget]⟩
  have hE : xs[xs.findIdx isTarget] = E :=
    of_decide_eq_true (List.findIdx_getElem (w := hi))
  have hslot : xs[xs.findIdx isTarget]? = some E := by
    rw [List.getElem?_eq_getElem hi, hE]
  change ((xs.map (fun G => decide (G ∈ layer)))[xs.findIdx isTarget]?).getD false = _
  simp only [List.getElem?_map, hslot, Option.map_some, Option.getD_some]

/-- Build each predecessor layer from the membership bits of the previous layer. -/
def packedSupportLayer {q m : ℕ} (P : T36PositiveTable q m) (target : Finset (Fin m)) :
    ℕ → List Bool
  | 0 => supportLayerBits {target}
  | k + 1 =>
    let prev := packedSupportLayer P target k
    (t36AllSupports m).map fun E =>
      decide (readSupportBit prev E = true ∨
        ∃ a : Fin q, readSupportBit prev ((supportSelectorOfTable P).step E a) = true)

/-- The packed predecessor scan encodes the corresponding logical layer. -/
theorem packedSupportLayer_eq {q m : ℕ} (P : T36PositiveTable q m)
    (target : Finset (Fin m)) (k : ℕ) :
    packedSupportLayer P target k = supportLayerBits (supportLayer P target k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [packedSupportLayer, ih]
      apply List.map_congr_left
      intro E _
      simp only [readSupportBit_correct, decide_eq_true_eq, supportLayer, Finset.mem_filter,
        Finset.mem_univ, true_and]

/-- Exactly one bit is allocated per support, including the empty support. -/
theorem supportLayerBits_length {m : ℕ} (layer : Finset (Finset (Fin m))) :
    (supportLayerBits layer).length = 2 ^ m := by
  simp [supportLayerBits, t36AllSupports]

/-- The membership bits of adjacent layers fit in two buffers. -/
theorem supportLayerBuffers_length {q m : ℕ} (P : T36PositiveTable q m)
    (target : Finset (Fin m)) (k : ℕ) :
    (packedSupportLayer P target k ++ packedSupportLayer P target (k + 1)).length =
      2 * 2 ^ m := by
  simp [packedSupportLayer_eq, supportLayerBits_length, two_mul]

/-- The support test for Theorem 36 checks whether the full support can die. -/
def caseZeroViaSupports {q m : ℕ} (I : T36InputCode q m) : Bool :=
  readSupportBit (packedSupportLayer (t36PositiveTable I.entries.entries) ∅ (2 ^ m - 1))
    (Finset.univ : Finset (Fin m))

/-- The support-layer test recognizes the Case 0 sentence of Theorem 36. -/
theorem caseZeroViaSupports_correct {q m : ℕ} (I : T36InputCode q m) :
    caseZeroViaSupports I = true ↔ T36CaseZeroSentence I := by
  let M := decodeAlgebraicMatrixFamily I.entries.entries
  have hM := (t36_input_nonneg_superfair I).1
  rw [caseZeroViaSupports, packedSupportLayer_eq, readSupportBit_correct, decide_eq_true_eq,
    mem_saturatedSupportLayer_iff,
    ← supportSelector_decode_eq_table, t36_caseZero_sentence_iff]
  change (supportSelector M).Reaches Finset.univ ∅ ↔ CaseZero M
  constructor
  · rintro ⟨w, hw⟩ i E _hreach hclosed
    have hkill : (supportSelector M).run E w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      rw [supportSelector_run M hM E w] at hj
      have hjfull : j ∈ (supportSelector M).run Finset.univ w := by
        rw [supportSelector_run M hM Finset.univ w]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨i, _, hi⟩ := hj
        exact ⟨i, hi⟩
      simp [hw] at hjfull
    obtain ⟨v, hv⟩ := hclosed ∅ ⟨w, hkill⟩
    rw [supportSelector_run_empty] at hv
    exact hv.symm
  · intro hz
    obtain ⟨w, hw⟩ := caseZero_killing_word M hM hz
    exact ⟨w, by simp [supportSelector_run M hM, hw]⟩

end Agafonov.MatrixNormality.Classifier
