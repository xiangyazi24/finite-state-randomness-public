module
public import Agafonov.Holzer.UniformVirtualRound
public import Agafonov.Holzer.UniformIndexEncoding
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

/-!
# Virtual unary tuple input

The virtual input is the unary tuple of the arguments followed by the
candidate field. Its length is the sum of the field values plus the
number of fields (Holzer, Lemma 7).
-/

namespace Agafonov.Holzer

open scoped BigOperators

/-- The virtual word encoding the arguments followed by the candidate
(Holzer, Lemma 7). The actual input word is ignored. -/
def uniformVirtualTupleWord (r : ℕ) : UniformVirtualWord (r+1) where
  bits := fun _ v =>
    holzerIndexQuery (fun i : Fin r => v i.castSucc) (v (Fin.last r))

/-- The sum of the argument fields and the final candidate field. -/
def uniformVirtualTupleArgumentSum {r : ℕ}
    (v : Fin (r+1) → ℕ) : ℕ :=
  (List.ofFn (fun i : Fin r => v i.castSucc)).sum + v (Fin.last r)

/-- The virtual bits are exactly the graph-query tuple code. -/
theorem uniformVirtualTupleWord_bits {r : ℕ}
    (w : List Bool) (v : Fin (r+1) → ℕ) :
    (uniformVirtualTupleWord r).bits w v =
      holzerIndexQuery (fun i : Fin r => v i.castSucc) (v (Fin.last r)) :=
  rfl

/-- The virtual length is the sum of all fields plus their terminators. -/
theorem uniformVirtualTupleWord_length {r : ℕ}
    (w : List Bool) (v : Fin (r+1) → ℕ) :
    (uniformVirtualTupleWord r).length w v =
      uniformVirtualTupleArgumentSum v + (r+1) := by
  change (holzerIndexQuery (fun i : Fin r => v i.castSucc)
    (v (Fin.last r))).length = _
  rw [holzerIndexQuery_length]
  unfold uniformVirtualTupleArgumentSum holzerIndexNorm
  omega

/-- Address zero is the left marker. -/
theorem uniformVirtualTupleWord_symbol_left {r : ℕ}
    (w : List Bool) (v : Fin (r+1) → ℕ) :
    (uniformVirtualTupleWord r).symbol w v 0 = .left :=
  UniformVirtualWord.symbol_left (uniformVirtualTupleWord r) w v

/-- The address immediately after the final terminator is the right marker. -/
theorem uniformVirtualTupleWord_symbol_right {r : ℕ}
    (w : List Bool) (v : Fin (r+1) → ℕ) :
    (uniformVirtualTupleWord r).symbol w v
      ((uniformVirtualTupleWord r).length w v + 1) = .right :=
  UniformVirtualWord.symbol_right (uniformVirtualTupleWord r) w v

/-- Every interior address reads the corresponding tuple-code bit. -/
theorem uniformVirtualTupleWord_symbol_interior {r : ℕ}
    (w : List Bool) (v : Fin (r+1) → ℕ) {i : ℕ}
    (hpos : 0 < i)
    (hlen : i ≤ (uniformVirtualTupleWord r).length w v) :
    (uniformVirtualTupleWord r).symbol w v i =
      .letter (((uniformVirtualTupleWord r).bits w v)[i-1]'(by
        have h := hlen
        simp only [UniformVirtualWord.length] at h
        omega)) :=
  UniformVirtualWord.symbol_interior
    (uniformVirtualTupleWord r) w v hpos hlen

/-- The boundary before field j is the cumulative length of all earlier
unary fields, including each earlier zero terminator. -/
def uniformVirtualTupleBoundary {r : ℕ}
    (v : Fin (r+1) → ℕ) (j : Fin (r+1)) : ℕ :=
  ∑ i : Fin j.val, (v ⟨i.val, by have hj := j.isLt; omega⟩ + 1)


end Agafonov.Holzer

