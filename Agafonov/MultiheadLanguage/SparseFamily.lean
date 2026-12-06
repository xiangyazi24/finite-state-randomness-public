module
public import Agafonov.MultiheadLanguage.Model
@[expose] public section

/-!
# Sparse families of words with nested matched pairs

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), proof of Theorem 9 (interval splicing, the generalization
of Corollary 11 used here).

A `SparseFamily α r L` packages, for every admissible number `d` of free bits, a tape length,
`2r` nonempty disjoint intervals `X_0 < X_1 < ... < X_(r-1) < Y_(r-1) < ... < Y_0` in this
order, and a family of words `word d zx zy` indexed by two tuples of `r` words of `d` bits:
`zx i` is written, by an injective encoding, in the interval `X_i` and `zy i` in the interval
`Y_i`; every other cell is fixed. The words `word d z z` belong to `L`, and a word with
`zx i ≠ zy i` for exactly one index `i` does not. The statement `sparseLowerBoundStatement`
says that then no one-way nondeterministic machine with fewer than `r` nested head pairs
(`C(h, 2) < r`), even sensing coincidences, recognizes `L`.

Everything is for one-based `d` that are positive multiples of `grain`, and the length is
at most linear in `d`.
-/

namespace Agafonov.MultiheadLanguage

/-- Admissible numbers of free bits. -/
def SparseAdmissible (grain d : ℕ) : Prop := 0 < d ∧ grain ∣ d

/-- A sparse family of words with `r` nested matched pairs; see the module documentation.
The intervals are the half-open intervals `[xl d i, xr d i)` and `[yl d i, yr d i)` of
zero-based positions of the words of length `len d`. -/
structure SparseFamily (α : Type) (r : ℕ) (L : Set (List α)) where
  grain : ℕ
  grain_pos : 0 < grain
  slope : ℕ
  len : ℕ → ℕ
  xl : ℕ → Fin r → ℕ
  xr : ℕ → Fin r → ℕ
  yl : ℕ → Fin r → ℕ
  yr : ℕ → Fin r → ℕ
  word : (d : ℕ) → (Fin r → Fin d → Bool) → (Fin r → Fin d → Bool) → List α
  len_le : ∀ d, SparseAdmissible grain d → len d ≤ slope * d
  length_eq : ∀ d, SparseAdmissible grain d → ∀ zx zy, (word d zx zy).length = len d
  x_nonempty : ∀ d, SparseAdmissible grain d → ∀ i, xl d i < xr d i
  y_nonempty : ∀ d, SparseAdmissible grain d → ∀ i, yl d i < yr d i
  x_le_y : ∀ d, SparseAdmissible grain d → ∀ i, xr d i ≤ yl d i
  y_le_len : ∀ d, SparseAdmissible grain d → ∀ i, yr d i ≤ len d
  x_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → xr d i ≤ xl d j
  y_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → yr d j ≤ yl d i
  xy_order : ∀ d, SparseAdmissible grain d → ∀ i j, i < j → xr d j ≤ yl d j
  outside_agree : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (p : ℕ),
    (∀ i, ¬ (xl d i ≤ p ∧ p < xr d i) ∧ ¬ (yl d i ≤ p ∧ p < yr d i)) →
      (word d zx zy)[p]? = (word d zx' zy')[p]?
  x_local : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (i : Fin r) (p : ℕ),
    xl d i ≤ p → p < xr d i → zx i = zx' i → (word d zx zy)[p]? = (word d zx' zy')[p]?
  y_local : ∀ d, SparseAdmissible grain d → ∀ zx zy zx' zy' (i : Fin r) (p : ℕ),
    yl d i ≤ p → p < yr d i → zy i = zy' i → (word d zx zy)[p]? = (word d zx' zy')[p]?
  x_injective : ∀ d, SparseAdmissible grain d → ∀ zx zx' zy (i : Fin r), zx i ≠ zx' i →
    ∃ p, xl d i ≤ p ∧ p < xr d i ∧ (word d zx zy)[p]? ≠ (word d zx' zy)[p]?
  y_injective : ∀ d, SparseAdmissible grain d → ∀ zx zy zy' (i : Fin r), zy i ≠ zy' i →
    ∃ p, yl d i ≤ p ∧ p < yr d i ∧ (word d zx zy)[p]? ≠ (word d zx zy')[p]?
  yes_mem : ∀ d, SparseAdmissible grain d → ∀ z, word d z z ∈ L
  hybrid_not_mem : ∀ d, SparseAdmissible grain d → ∀ zx zy (i : Fin r),
    (∀ j, j ≠ i → zx j = zy j) → zx i ≠ zy i → word d zx zy ∉ L

/-- The lower bound for sparse families: if `C(h, 2) < r`, no nondeterministic `h`-head
machine, even with coincidence sensing, recognizes `L`. -/
def sparseLowerBoundStatement : Prop :=
  ∀ (α : Type) (r : ℕ) (L : Set (List α)) (_F : SparseFamily α r L) (h : ℕ),
    1 ≤ h → h.choose 2 < r → L ∉ R α h true

end Agafonov.MultiheadLanguage
