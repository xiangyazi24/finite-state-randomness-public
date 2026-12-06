module
public import Agafonov.Closing.Holzer2.UnaryNfaInitArithmetic
@[expose] public section

/-!
# Register capacity for unary reachability counting

Monien, *Two-way multihead automata over a one-letter alphabet*,
Lemma 1. At length two to the machine code, the decoded graph
cardinality and the initial values fit the register capacity.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- The decoded machine starts in a state, so its graph is nonempty. -/
theorem unaryNfaVertexCount_pos (k n code : ℕ) :
    0 < unaryNfaVertexCount k ![n, code] := by
  rw [unaryNfaVertexCount_eq, layerGapConfigCount]
  exact Nat.mul_pos (Nat.zero_lt_of_lt (unaryNfaDecode k code).2.start.isLt)
    (Nat.pow_pos (by omega))

/-- The numerical start vertex is strictly below the graph size. -/
theorem unaryNfaStartNumber_lt_count (k n code : ℕ) :
    unaryNfaStartNumber k ![n, code] < unaryNfaVertexCount k ![n, code] := by
  rw [unaryNfaStartNumber_eq, unaryNfaVertexCount_eq]
  exact (unaryNfaStart (unaryNfaDecode k code).2 n).isLt

/-- The state count grows at most linearly with the table code,
which is strictly smaller than its diagonal input length. -/
theorem unaryNfaDecodedStates_le_length {n code : ℕ} (hn : n = 2 ^ code) :
    unaryNfaDecodedStates code ≤ n := by
  have hcode : code < n := by rw [hn]; exact Nat.lt_two_pow_self
  rw [unaryNfaDecodedStates_eq 0]
  exact (unaryNfaDecode_state_bound 0 code).trans (Nat.succ_le_of_lt hcode)

/-- At the supported length the graph fits even in the smaller
capacity with one extra radix digit. -/
theorem unaryNfaVertexCount_lt_capacity {n code : ℕ} (k : ℕ) (hn : n = 2 ^ code) :
    unaryNfaVertexCount k ![n, code] < (n + 2) ^ (k + 1) := by
  change unaryNfaDecodedStates code * (n + 2) ^ k < (n + 2) ^ (k + 1)
  have hq := unaryNfaDecodedStates_le_length hn
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))

/-- The decoded state count, graph size, start vertex, reconstructed
exponent, and table code all fit the counting registers. -/
theorem unaryNfaInitialization_capacity {n code : ℕ} (k : ℕ) (hn : n = 2 ^ code) :
    unaryNfaDecodedStates code < (n + 2) ^ (k + 2) ∧
      unaryNfaVertexCount k ![n, code] < (n + 2) ^ (k + 2) ∧
      unaryNfaStartNumber k ![n, code] < (n + 2) ^ (k + 2) ∧
      Nat.log 2 n < (n + 2) ^ (k + 2) ∧ code < (n + 2) ^ (k + 2) := by
  have hcode : code < n := by rw [hn]; exact Nat.lt_two_pow_self
  have hbase : 1 ≤ n + 2 := by omega
  have hbaseCap : n + 2 ≤ (n + 2) ^ (k + 2) := by
    calc
      n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hbase (by omega)
  have hcount : unaryNfaVertexCount k ![n, code] < (n + 2) ^ (k + 2) :=
    (unaryNfaVertexCount_lt_capacity k hn).trans_le
      (Nat.pow_le_pow_right hbase (Nat.le_succ (k + 1)))
  have hc : code < (n + 2) ^ (k + 2) := (by omega : code < n + 2).trans_le hbaseCap
  have he : Nat.log 2 n = code := by rw [hn, unaryNfaExponent_pow]
  refine ⟨((unaryNfaDecodedStates_le_length hn).trans_lt (by omega : n < n + 2)).trans_le hbaseCap,
    hcount, (unaryNfaStartNumber_lt_count k n code).trans hcount, ?_, hc⟩
  rw [he]
  exact hc


end Agafonov.Closing.Holzer2
