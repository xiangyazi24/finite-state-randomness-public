import Agafonov.Holzer.GeneralProgramStatement
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.OfFn

namespace Agafonov.Holzer

/-- Holzer, Lemma 20: positive packing exponents determine
the original length uniquely. -/
theorem holzerPack_length_injective {k n m : ℕ} (hk : 0 < k)
    (h : (n + 2) ^ k = (m + 2) ^ k) : n = m := by
  have hnm := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp h.le
  have hmn := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp h.ge
  omega

/-- Holzer, Lemma 20: every base cell occurs among the packed cells. -/
def holzerPackBase {n k : ℕ} (hk : 0 < k) (p : Fin (n + 2)) :
    Fin ((n + 2) ^ k) :=
  ⟨p.val, lt_of_lt_of_le p.isLt (Nat.le_pow hk)⟩

def holzerPackFirst {k : ℕ} (hk : 0 < k) : Fin k := ⟨0, hk⟩

def holzerPackInterior {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

/-- The marked tape associated to an assignment, without dependent
transports through a list length (Holzer, Lemma 20). -/
def holzerPackMark {α : Type} {n : ℕ} (y : Fin n → α)
    (p : Fin (n + 2)) : HolzerTapeSym α :=
  if hz : p.val = 0 then .left
  else if hr : p.val = n + 1 then .right
  else .letter (y ⟨p.val - 1, by have := p.isLt; omega⟩)

theorem holzerPackMark_interior {α : Type} {n : ℕ}
    (y : Fin n → α) (i : Fin n) :
    holzerPackMark y (holzerPackInterior i) = .letter (y i) := by
  have hi : i.val ≠ n := Nat.ne_of_lt i.isLt
  simp [holzerPackMark, holzerPackInterior, hi]

theorem holzerPackMark_ofFn {α : Type} {n : ℕ}
    (y : Fin n → α) (p : Fin (n + 2))
    (q : Fin ((List.ofFn y).length + 2)) (hq : q.val = p.val) :
    HolzerRead (List.ofFn y) q = holzerPackMark y p := by
  have hl : (List.ofFn y).length = n := List.length_ofFn
  have hp := p.isLt
  by_cases hz : p.val = 0
  · have hqz : q.val = 0 := by omega
    simp [HolzerRead, holzerPackMark, hz, hqz]
  · have hqz : q.val ≠ 0 := by omega
    by_cases hr : p.val = n + 1
    · have hqr : q.val = (List.ofFn y).length + 1 := by omega
      simp [HolzerRead, holzerPackMark, hr, hqr]
    · have hqr : q.val ≠ (List.ofFn y).length + 1 := by omega
      simp only [HolzerRead, holzerPackMark, dif_neg hqz, dif_neg hqr,
        dif_neg hz, dif_neg hr, List.getElem_ofFn]
      apply congrArg HolzerTapeSym.letter
      apply congrArg y
      apply Fin.ext
      show q.val - 1 = p.val - 1
      omega

/-- Assignment-level form of the frozen radix packing. -/
def holzerPackVector {α : Type} {n : ℕ} (k : ℕ) (y : Fin n → α) :
    Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k :=
  fun j r => holzerPackMark y
    (HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1)) j.val r.val)

/-- The assignment-level packing agrees with the frozen list map. -/
theorem holzerPackWord_ofFn {α : Type} {n : ℕ}
    (k : ℕ) (y : Fin n → α) :
    HolzerPackWord k (List.ofFn y) = List.ofFn (holzerPackVector k y) := by
  unfold HolzerPackWord
  apply List.ext_getElem (by simp)
  intro j hj hq
  simp only [List.getElem_ofFn]
  funext r
  simp only [HolzerPackedCell, holzerPackVector]
  apply holzerPackMark_ofFn
  simp [HolzerPackingDigit]

/-- The first component of a base cell is its marked tape letter. -/
theorem holzerPackVector_base {α : Type} {n k : ℕ}
    (hk : 0 < k) (y : Fin n → α) (p : Fin (n + 2)) :
    holzerPackVector k y (holzerPackBase hk p) (holzerPackFirst hk) =
      holzerPackMark y p := by
  have h : HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1))
      (holzerPackBase hk p).val (holzerPackFirst hk).val = p := by
    apply Fin.ext
    change (p.val / (n + 2) ^ 0) % (n + 2) = p.val
    simp [Nat.mod_eq_of_lt p.isLt]
  unfold holzerPackVector
  rw [h]

def holzerPackUnmark {α : Type} (a : α) : HolzerTapeSym α → α
  | .letter b => b
  | .left => a
  | .right => a

/-- The default is irrelevant on well-formed packed inputs. -/
def holzerPackData {α : Type} {n k : ℕ} (a : α) (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k) : Fin n → α :=
  fun i => holzerPackUnmark a
    (x (holzerPackBase hk (holzerPackInterior i)) (holzerPackFirst hk))

theorem holzerPackData_vector {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (y : Fin n → α) :
    holzerPackData a hk (holzerPackVector k y) = y := by
  funext i
  unfold holzerPackData
  rw [holzerPackVector_base, holzerPackMark_interior]
  rfl

/-- Holzer, Lemma 20: the unary marker/data condition on a base cell. -/
def holzerPackBaseOK {α : Type} {n k : ℕ} (hk : 0 < k)
    (p : Fin (n + 2)) (v : HolzerTupleAlphabet α k) : Prop :=
  if p.val = 0 then v (holzerPackFirst hk) = .left
  else if p.val = n + 1 then v (holzerPackFirst hk) = .right
  else ∃ a : α, v (holzerPackFirst hk) = .letter a

/-- Exact format condition. Higher components of base cells
are implied by radix consistency with cell zero. -/
def HolzerPackFormat {α : Type} {n k : ℕ} (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k) : Prop :=
  (∀ p : Fin (n + 2), holzerPackBaseOK hk p (x (holzerPackBase hk p))) ∧
    ∀ (j : Fin ((n + 2) ^ k)) (r : Fin k),
      x j r = x (holzerPackBase hk
        (HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1)) j.val r.val))
          (holzerPackFirst hk)

theorem holzerPackFormat_vector {α : Type} {n k : ℕ}
    (hk : 0 < k) (y : Fin n → α) :
    HolzerPackFormat hk (holzerPackVector k y) := by
  constructor
  · intro p
    unfold holzerPackBaseOK
    rw [holzerPackVector_base]
    by_cases hz : p.val = 0
    · simp [holzerPackMark, hz]
    · by_cases hr : p.val = n + 1
      · simp [holzerPackMark, hr]
      · simp [holzerPackMark, hz, hr]
  · intro j r
    exact (holzerPackVector_base hk y
      (HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1)) j.val r.val)).symm

private theorem holzerPackBase_mark {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (hf : ∀ p : Fin (n + 2), holzerPackBaseOK hk p (x (holzerPackBase hk p)))
    (p : Fin (n + 2)) :
    x (holzerPackBase hk p) (holzerPackFirst hk) =
      holzerPackMark (holzerPackData a hk x) p := by
  have hp := p.isLt
  by_cases hz : p.val = 0
  · have h := hf p
    simpa [holzerPackBaseOK, holzerPackMark, hz] using h
  · by_cases hr : p.val = n + 1
    · have h := hf p
      simpa [holzerPackBaseOK, holzerPackMark, hz, hr] using h
    · obtain ⟨b, hb⟩ : ∃ b : α,
          x (holzerPackBase hk p) (holzerPackFirst hk) = .letter b := by
        simpa [holzerPackBaseOK, hz, hr] using hf p
      have hi : holzerPackInterior (⟨p.val - 1, by omega⟩ : Fin n) = p := by
        apply Fin.ext
        change p.val - 1 + 1 = p.val
        omega
      simp only [holzerPackMark, dif_neg hz, dif_neg hr, holzerPackData]
      rw [hi, hb]
      rfl

/-- Every well-formed assignment is exactly the packing of its
decoded assignment, including the zero-length original input. -/
theorem holzerPackFormat_eq_vector {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (hf : HolzerPackFormat hk x) :
    x = holzerPackVector k (holzerPackData a hk x) := by
  funext j r
  exact (hf.2 j r).trans (holzerPackBase_mark a hk x hf.1
    (HolzerPackingDigit (n + 2) (Nat.succ_pos (n + 1)) j.val r.val))

theorem holzerPack_ofFn_cast {α : Type} (w : List α) {n : ℕ}
    (h : w.length = n) :
    List.ofFn (fun i : Fin n => w.get (Fin.cast h.symm i)) = w := by
  subst n
  exact List.ofFn_get w

/-- Exact image recognition criterion for a known power length.
No promise on the tuple assignment is used. -/
theorem holzerPack_image_iff {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (L : Set (List α))
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k) :
    List.ofFn x ∈ HolzerPackLanguage k L ↔
      HolzerPackFormat hk x ∧ List.ofFn (holzerPackData a hk x) ∈ L := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hlen : (w.length + 2) ^ k = (n + 2) ^ k := by
      simpa [HolzerPackWord] using congrArg List.length he
    have hn := holzerPack_length_injective hk hlen
    let y : Fin n → α := fun i => w.get (Fin.cast hn.symm i)
    have hy : List.ofFn y = w := holzerPack_ofFn_cast w hn
    have hx : holzerPackVector k y = x := by
      apply List.ofFn_injective
      rw [← holzerPackWord_ofFn, hy]
      exact he
    rw [← hx, holzerPackData_vector, hy]
    exact ⟨holzerPackFormat_vector hk y, hw⟩
  · rintro ⟨hf, hy⟩
    refine ⟨List.ofFn (holzerPackData a hk x), hy, ?_⟩
    rw [holzerPackWord_ofFn, ← holzerPackFormat_eq_vector a hk x hf]

#print axioms holzerPack_length_injective
#print axioms holzerPackMark_interior
#print axioms holzerPackMark_ofFn
#print axioms holzerPackWord_ofFn
#print axioms holzerPackVector_base
#print axioms holzerPackData_vector
#print axioms holzerPackFormat_vector
#print axioms holzerPackFormat_eq_vector
#print axioms holzerPack_ofFn_cast
#print axioms holzerPack_image_iff

end Agafonov.Holzer
