module
public import Agafonov.MatrixNormality.Classifier.BoundedReduction
public import Init.Data.BitVec.Lemmas
public import Init.Data.Vector.OfFn
@[expose] public section

/-!
# Indexed support layers for the full-support test

For Bienvenu, Cifuentes and Gimbert, Theorem 36 (arXiv:2604.12457v1),
encode supports as binary masks. The predecessor scan addresses the
old layer directly and uses the new layer as the next iteration's input.
-/

namespace Agafonov.MatrixNormality.ClassifierQueries

/-- Read the set represented by a fixed-width mask. -/
def supportOfMask {m : ℕ} (bits : BitVec m) : Finset (Fin m) :=
  Finset.univ.filter fun j => bits.getLsbD j.val = true

/-- Store the indicator of a support in a fixed-width mask. -/
def maskOfSupport {m : ℕ} (E : Finset (Fin m)) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin m => decide (j ∈ E))).cast (by simp)

/-- A support is recovered by reading the bits of its mask. -/
@[simp] theorem supportOfMask_maskOfSupport {m : ℕ} (E : Finset (Fin m)) :
    supportOfMask (maskOfSupport E) = E := by
  ext j
  simp only [supportOfMask, Finset.mem_filter, Finset.mem_univ, true_and, maskOfSupport,
    BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dite_eq_left j.isLt, Option.getD_some, decide_eq_true_eq]

/-- The all-ones mask represents the full support. -/
@[simp] theorem supportOfMask_allOnes (m : ℕ) :
    supportOfMask (BitVec.allOnes m) = Finset.univ := by
  ext j
  simp [supportOfMask]

/-- Membership vector of the initial layer, indexed by the numerical mask. -/
def maskLayerStart {m : ℕ} (target : Finset (Fin m)) : Vector Bool (2 ^ m) :=
  Vector.ofFn fun i => decide (supportOfMask (BitVec.ofFin i) = target)

/-- Update one whole layer by looking up each successor's mask in the old layer. -/
def maskLayerStep {q m : ℕ} (P : T36PositiveTable q m) (old : Vector Bool (2 ^ m)) :
    Vector Bool (2 ^ m) :=
  Vector.ofFn fun i =>
    let E := supportOfMask (BitVec.ofFin i)
    old.get i || (List.finRange q).any (fun a =>
      let G := (supportSelectorOfTable P).step E a
      old.get (maskOfSupport G).toFin)

/-- Advance a fixed number of layers, keeping the current layer as an accumulator. -/
def maskLayerAdvance {q m : ℕ} (P : T36PositiveTable q m) :
    ℕ → Vector Bool (2 ^ m) → Vector Bool (2 ^ m)
  | 0, old => old
  | k + 1, old => maskLayerAdvance P k (maskLayerStep P old)

@[simp] private theorem vectorOfFn_get {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem maskLayerStep_correct {q m : ℕ} (P : T36PositiveTable q m)
    (target : Finset (Fin m)) (k : ℕ) (old : Vector Bool (2 ^ m))
    (hold : ∀ i : Fin (2 ^ m), old.get i = true ↔
      supportOfMask (BitVec.ofFin i) ∈ Classifier.supportLayer P target k)
    (i : Fin (2 ^ m)) :
    (maskLayerStep P old).get i = true ↔
      supportOfMask (BitVec.ofFin i) ∈ Classifier.supportLayer P target (k + 1) := by
  simp [maskLayerStep, hold, Classifier.supportLayer]

private theorem maskLayerAdvance_correct {q m : ℕ} (P : T36PositiveTable q m)
    (target : Finset (Fin m)) (count k : ℕ) (old : Vector Bool (2 ^ m))
    (hold : ∀ i : Fin (2 ^ m), old.get i = true ↔
      supportOfMask (BitVec.ofFin i) ∈ Classifier.supportLayer P target k)
    (i : Fin (2 ^ m)) :
    (maskLayerAdvance P count old).get i = true ↔
      supportOfMask (BitVec.ofFin i) ∈ Classifier.supportLayer P target (k + count) := by
  induction count generalizing k old with
  | zero => exact hold i
  | succ count ih =>
    rw [maskLayerAdvance, show k + (count + 1) = (k + 1) + count by omega]
    exact ih _ _ (maskLayerStep_correct P target k old hold)

/-- The mask-indexed support scan recognizes the first flag of Theorem 36. -/
def caseZeroViaMasks {q m : ℕ} (P : T36PositiveTable q m) : Bool :=
  let saturated := maskLayerAdvance P (2 ^ m - 1) (maskLayerStart ∅)
  saturated.get (BitVec.allOnes m).toFin

/-- The accumulator scan computes precisely the certified Case 0 flag. -/
theorem caseZeroViaMasks_correct {q m : ℕ} (I : T36InputCode q m) :
    caseZeroViaMasks (t36PositiveTable I.entries.entries) = (t36ExactFlags I).caseZero := by
  let P := t36PositiveTable I.entries.entries
  have hInit (i : Fin (2 ^ m)) : (maskLayerStart (∅ : Finset (Fin m))).get i = true ↔
      supportOfMask (BitVec.ofFin i) ∈ Classifier.supportLayer P ∅ 0 := by
    simp [maskLayerStart, Classifier.supportLayer]
  have hMask := maskLayerAdvance_correct P ∅ (2 ^ m - 1) 0 (maskLayerStart ∅)
    hInit (BitVec.allOnes m).toFin
  simp only [Nat.zero_add, BitVec.ofFin_toFin, supportOfMask_allOnes] at hMask
  apply Bool.eq_iff_iff.mpr
  change caseZeroViaMasks P = true ↔ _
  have hZero := (Classifier.t36BoundedReduction I).2.2.2.1
  rw [← hZero]
  exact hMask.trans (by
    unfold Classifier.caseZeroViaSupports
    rw [Classifier.packedSupportLayer_eq]
    simp only [Classifier.readSupportBit_correct, decide_eq_true_eq]
    rfl)

/-- The old and new membership vectors contain exactly two bits per support. -/
theorem maskLayerStep_bits {q m : ℕ} (P : T36PositiveTable q m) (old : Vector Bool (2 ^ m)) :
    (old.toList ++ (maskLayerStep P old).toList).length = 2 * 2 ^ m := by
  simp [two_mul]

end Agafonov.MatrixNormality.ClassifierQueries
