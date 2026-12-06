module
public import Agafonov.Closing.Holzer2.UnaryNfaGraph
public import Agafonov.Closing.Holzer2.UnaryNfaRegisterArithmetic
@[expose] public section

/-!
# Numerical inputs to the unary counting recognizer

Monien, *Two-way multihead automata over a one-letter alphabet*,
Lemma 1. The configuration count and source vertex can be computed
without materializing the decoded transition table.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer
open scoped BigOperators

/-- A zero state field denotes the one-state rejecting table. -/
def unaryNfaDecodedStates (code : ℕ) : ℕ := max 1 (Nat.unpair code).1

/-- The state count agrees with decoding. -/
theorem unaryNfaDecodedStates_eq (k code : ℕ) :
    unaryNfaDecodedStates code = (unaryNfaDecode k code).1 := by
  simp only [unaryNfaDecodedStates, unaryNfaDecode]
  split
  · rename_i hq
    exact max_eq_right (by omega)
  · rename_i hq
    have hz : (Nat.unpair code).1 = 0 := by omega
    simp [hz]

/-- The graph size, given input length and table code. -/
def unaryNfaVertexCount (k : ℕ) (a : Fin 2 → ℕ) : ℕ :=
  unaryNfaDecodedStates (a 1) * (a 0 + 2) ^ k

/-- The initial vertex, given input length and table code. -/
def unaryNfaStartNumber (k : ℕ) (a : Fin 2 → ℕ) : ℕ :=
  (∑ i : Fin k, (a 0 + 2) ^ i.val) +
    (a 0 + 2) ^ k * ((Nat.unpair (Nat.unpair (a 1)).2).1 % unaryNfaDecodedStates (a 1))

private theorem regComp_stateCount : RegComp 2 (fun a => unaryNfaDecodedStates (a 1)) := by
  have h := regComp_unaryNfaUnpairLeft (RegComp.coord 2 1)
  have h1 := RegComp.const 2 1
  refine RegComp.of_eq (fun a => ?_) (RegComp.ite (RegComp.indLt h h1) h1 h)
  unfold unaryNfaDecodedStates
  split_ifs <;> omega

/-- The configuration count is a register computation. -/
theorem regComp_unaryNfaVertexCount (k : ℕ) : RegComp 2 (unaryNfaVertexCount k) :=
  RegComp.mul regComp_stateCount (RegComp.powc (RegComp.add (RegComp.coord 2 0) (RegComp.const 2 2)) k)

/-- The start vertex is a register computation. -/
theorem regComp_unaryNfaStartNumber (k : ℕ) : RegComp 2 (unaryNfaStartNumber k) := by
  have hbase := RegComp.add (RegComp.coord 2 0) (RegComp.const 2 2)
  have hstart := regComp_unaryNfaUnpairLeft (regComp_unaryNfaUnpairRight (RegComp.coord 2 1))
  exact RegComp.add (RegComp.finsum (fun i : Fin k => RegComp.powc hbase i.val))
    (RegComp.mul (RegComp.powc hbase k) (RegComp.mod hstart regComp_stateCount))

/-- The numerical count equals the actual decoded graph cardinality. -/
theorem unaryNfaVertexCount_eq (k n code : ℕ) :
    unaryNfaVertexCount k ![n, code] = layerGapConfigCount k (unaryNfaDecode k code).1 n := by
  change unaryNfaDecodedStates code * (n + 2) ^ k =
    (unaryNfaDecode k code).1 * (n + 2) ^ k
  rw [unaryNfaDecodedStates_eq k code]

/-- The numerical start is the graph vertex for the first-cell
head initialization. -/
theorem unaryNfaStartNumber_eq (k n code : ℕ) :
    unaryNfaStartNumber k ![n, code] = (unaryNfaStart (unaryNfaDecode k code).2 n).val := by
  rw [unaryNfaStart_fields]
  have hs : (Nat.unpair (Nat.unpair code).2).1 % unaryNfaDecodedStates code =
      (unaryNfaDecode k code).2.start.val := by
    let start := (Nat.unpair (Nat.unpair code).2).1
    let q := (Nat.unpair code).1
    let lookup (D : Σ r, HolzerMachine (Fin 1) k r) : Prop := start % max 1 q = D.2.start.val
    change lookup (unaryNfaDecode k code)
    simp only [unaryNfaDecode]
    split
    · rename_i hq
      change start % max 1 q = start % q
      rw [max_eq_right (show 1 ≤ q from hq)]
    · rename_i hq
      change start % max 1 q = 0
      have hz : q = 0 := by
        change ¬0 < q at hq
        omega
      have hmodulus : max 1 q = 1 := max_eq_left (by omega)
      rw [hmodulus, Nat.mod_one]
  exact congrArg (fun s => (∑ i : Fin k, (n + 2) ^ i.val) + (n + 2) ^ k * s) hs


end Agafonov.Closing.Holzer2
