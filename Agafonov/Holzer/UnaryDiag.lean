module
public import Agafonov.Holzer.UnarySimTab
@[expose] public section

/-!
# The diagonal language of Theorem 17 (Monien), statement layer

A table code is an odd number `e`.  Its bit `0` is `1`; bits `1 .. q` are `1` and bit `q + 1`
is `0` (this fixes the number `q` of states); then `q` final bits; then, for each state `s < q`
and each view index `v < 3 ^ k`, a row of width `1 + q + 2 k`: a defined bit, a `q`-bit
destination field (read modulo `q`) and one two-bit move field per head (read modulo `3`).

`Good B w0 N` says that `N = B ^ (e * 2 ^ j)` with `e` odd and `w0 e ≤ e * 2 ^ j`.
`Dk k B w0` consists of the unary words `1 ^ (N - 1)` with `Good B w0 N` such that the table
coded by `e` blocks in a non-final state on `N`.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

/-- Bit `i` of `e`. -/
def bitN (e i : ℕ) : ℕ := e / 2 ^ i % 2

/-- Number of consecutive one bits at the bottom of `x`. -/
def ones (x : ℕ) : ℕ :=
  if h : x % 2 = 1 then ones (x / 2) + 1 else 0
decreasing_by omega

/-- Number of states coded by `e`. -/
def codeQ (e : ℕ) : ℕ := ones (e / 2)

/-- View index of a view vector. -/
def viewIdx {k : ℕ} (v : Fin k → Fin 3) : ℕ := ∑ i : Fin k, (v i).val * 3 ^ i.val

/-- Width of a row of the code. -/
def rowW (k q : ℕ) : ℕ := 1 + q + 2 * k

/-- Position of the row of state `s` and view index `v`. -/
def rowPos (k q s v : ℕ) : ℕ := (q + 2) + q + (s * 3 ^ k + v) * rowW k q

/-- The action table coded by `e`. -/
def codeAct (k e : ℕ) (s : ℕ) (v : Fin k → Fin 3) : Option (ℕ × (Fin k → Fin 3)) :=
  if s < codeQ e ∧ bitN e (rowPos k (codeQ e) s (viewIdx v)) = 1 then
    some (e / 2 ^ (rowPos k (codeQ e) s (viewIdx v) + 1) % 2 ^ (codeQ e) % codeQ e,
      fun i => ⟨e / 2 ^ (rowPos k (codeQ e) s (viewIdx v) + 1 + codeQ e + 2 * i.val) % 4 % 3,
        Nat.mod_lt _ (by omega)⟩)
  else none

/-- The table coded by `e`; the start state is `0`. -/
def codeTab (k e : ℕ) : Tab k where
  q := codeQ e
  act := codeAct k e
  fin := fun s => decide (s < codeQ e) && decide (bitN e (codeQ e + 2 + s) = 1)

/-- A table whose states are below `q`, with start state `0 < q`, closed under transitions. -/
def TabOk {k : ℕ} (t : Tab k) : Prop :=
  0 < t.q ∧ (∀ s v s' m, t.act s v = some (s', m) → s' < t.q) ∧
    ∀ s, t.q ≤ s → ∀ v, t.act s v = none

/-- The table blocks in a final state. -/
def AccTab {k : ℕ} (N : ℕ) (t : Tab k) : Prop :=
  ∃ (n : ℕ) (c : Cfg k), runS N t (0, fun _ => 1) n = some c ∧ stepS N t c = none ∧
    t.fin c.1 = true

/-- The table blocks in a non-final state. -/
def BlocksNon {k : ℕ} (N : ℕ) (t : Tab k) : Prop :=
  ∃ (n : ℕ) (c : Cfg k), runS N t (0, fun _ => 1) n = some c ∧ stepS N t c = none ∧
    t.fin c.1 = false

/-- Admissible lengths. -/
def Good (B : ℕ) (w0 : ℕ → ℕ) (N : ℕ) : Prop :=
  ∃ e j : ℕ, Odd e ∧ N = B ^ (e * 2 ^ j) ∧ w0 e ≤ e * 2 ^ j

/-- The diagonal language. -/
def Dk (k B : ℕ) (w0 : ℕ → ℕ) : Set (List (Fin 1)) :=
  {u | ∃ e j : ℕ, Odd e ∧ u.length + 1 = B ^ (e * 2 ^ j) ∧ w0 e ≤ e * 2 ^ j ∧
    BlocksNon (u.length + 1) (codeTab k e)}

end Agafonov.Holzer.Diag
