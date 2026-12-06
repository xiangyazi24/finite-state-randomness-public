module
public import Agafonov.MultiheadLanguage.DataIndependent
@[expose] public section

/-!
# The witness languages of the data-independent head hierarchy

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020): Definitions 3, 4 and 5 (tracks, scaled words, the language
`L_K`), the statements of Theorems 7, 8 and 9, and the witness of Theorem 17.

This is a contract module: definitions and the exact statements as `Prop`-valued definitions.

* `scaleWord u M` is the word `u` scaled to length `M` (Definition 4): the letter number `j`
  (zero-based) is repeated `⌊(j+1)M/n⌋ - ⌊jM/n⌋` times, where `n = |u|`.
* `SigmaK K` is the alphabet `{a, b, □}^(r+1)` of Definition 3 with `a = 0`, `b = 1`, `□ = 2`;
  `track c i` is the `i`-th coordinate, zero-based, and `□` outside the alphabet's width.
* `langK K` is the language `L_K` of Definition 5 for `K ≥ 3`, with all positions zero-based
  and half-open intervals. Cells that no equation constrains are unconstrained.
* `theorem8Statement`, `theorem9Statement`, `theorem7Statement`: `L_K` is recognized by a
  deterministic data-independent `K`-head machine without sensing, and by no
  nondeterministic `(K - 1)`-head machine even with sensing; the separation for every
  `h ≥ 1`, with `a^n b^n` as the case `h = 1`.
* `langSep` and `theorem17Statement`: two equal nonempty binary words, separated by a nonempty
  block of blanks and padded by blanks, are recognized by a deterministic two-head machine
  but by no data-independent machine, whatever the number of heads.
-/

namespace Agafonov.MultiheadLanguage

/-- Definition 4: the word `u` scaled to length `M`; the letter number `j` is repeated
`⌊(j+1)M/n⌋ - ⌊jM/n⌋` times, `n = |u|`. -/
def scaleWord {α : Type} (u : List α) (M : ℕ) : List α :=
  u.zipIdx.flatMap fun p =>
    List.replicate ((p.2 + 1) * M / u.length - p.2 * M / u.length) p.1

/-- The number `r = 1 + C(K-1, 2)` of matched pairs in `L_K`. -/
def pairCount (K : ℕ) : ℕ := 1 + (K - 1).choose 2

/-- The number `m = 1 + C(K-2, 2)` of unscaled pairs among the pairs `1, ..., r - 1`. -/
def midCount (K : ℕ) : ℕ := 1 + (K - 2).choose 2

/-- The alphabet `{a, b, □}^(r+1)` of Definition 5; the letters are `0 = a`, `1 = b`,
`2 = □`. -/
abbrev SigmaK (K : ℕ) : Type := Fin (pairCount K + 1) → Fin 3

/-- The `i`-th track (zero-based) of a letter, `□` beyond the width of the alphabet. -/
def track {K : ℕ} (c : SigmaK K) (i : ℕ) : Fin 3 :=
  if h : i < pairCount K + 1 then c ⟨i, h⟩ else 2

/-- Definition 5: `L_K`, for `K ≥ 3`, with `m = midCount K`, `B = 2n`, `N = 4n(m+1)`,
`Y = B(2m+1)` and `S_i = B(1 + i(i-1)/2)`. Track `0` carries `y_0`, track `1` carries `x_0`,
and track `i + 1` carries the pair `x_i, y_i`. -/
def langK (K : ℕ) : Set (List (SigmaK K)) :=
  {w | ∃ n : ℕ, 1 ≤ n ∧ w.length = 4 * n * (midCount K + 1) ∧
    ∃ x y : ℕ → List (Fin 3),
      (∀ i, i ≤ midCount K → (x i).length = 2 * n) ∧
      (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → (y i).length = 2 * n) ∧
      (y 0).length = 4 * n * (midCount K + 1) ∧
      y 0 = scaleWord (x 0) (4 * n * (midCount K + 1)) ∧
      (∀ i, 1 ≤ i → i ≤ midCount K → x i = y i) ∧
      (∀ i, 1 ≤ i → i + 3 ≤ K →
        x (midCount K + i) =
          scaleWord (y (midCount K + i)) (4 * n * midCount K - n * (i * (i - 1)))) ∧
      (∀ (p : ℕ) (hp : p < w.length), track w[p] 0 = (y 0).getD p 2) ∧
      (∀ (p : ℕ) (hp : p < w.length), p < 2 * n → track w[p] 1 = (x 0).getD p 2) ∧
      (∀ i, 1 ≤ i → i ≤ midCount K → ∀ (p : ℕ) (hp : p < w.length),
        2 * n * i ≤ p → p < 2 * n * (i + 1) →
          track w[p] (i + 1) = (x i).getD (p - 2 * n * i) 2) ∧
      (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → ∀ (p : ℕ) (hp : p < w.length),
        2 * n * (2 * midCount K + 1) ≤ p →
          track w[p] (i + 1) = (y i).getD (p - 2 * n * (2 * midCount K + 1)) 2) ∧
      (∀ i, 1 ≤ i → i + 3 ≤ K → ∀ (p : ℕ) (hp : p < w.length),
        2 * n * (1 + i * (i - 1) / 2) ≤ p → p < 2 * n * (2 * midCount K + 1) →
          track w[p] (midCount K + i + 1) =
            (x (midCount K + i)).getD (p - 2 * n * (1 + i * (i - 1) / 2)) 2)}

/-- Theorem 8: `L_K ∈ 1DiDFA(K)`, for every `K ≥ 3`, with no coincidence sensing. -/
def theorem8Statement : Prop :=
  ∀ K : ℕ, 3 ≤ K → langK K ∈ RDi (SigmaK K) K false

/-- Theorem 9: `L_K ∉ 1NFA(K - 1)` for every `K ≥ 3`, even with coincidence sensing. -/
def theorem9Statement : Prop :=
  ∀ K : ℕ, 3 ≤ K → langK K ∉ R (SigmaK K) (K - 1) true

/-- The language `{a^n b^n : n ≥ 1}`, the case `h = 1` of Theorem 7. -/
def langAnBn : Set (List (Fin 2)) :=
  {w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n 0 ++ List.replicate n 1}

/-- The case `h = 1` of Theorem 7, upper bound: `a^n b^n` is recognized by a deterministic
data-independent two-head machine without sensing. -/
def anbnUpperStatement : Prop :=
  langAnBn ∈ RDi (Fin 2) 2 false

/-- The case `h = 1` of Theorem 7, lower bound: no one-head machine recognizes `a^n b^n`. -/
def anbnLowerStatement : Prop :=
  langAnBn ∉ R (Fin 2) 1 true

/-- Theorem 7: for every `h ≥ 1` there are a finite alphabet and a language recognized by a
deterministic data-independent `(h+1)`-head machine without sensing and by no
nondeterministic `h`-head machine, even with sensing. -/
def theorem7Statement : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ (Sig : Type) (_ : Fintype Sig) (L : Set (List Sig)),
    L ∈ RDi Sig (h + 1) false ∧ L ∉ R Sig h true

/-- The witness of Theorem 17 over `{a, b, □} = Fin 3`: `□^i u □^j u □^l` with `u` a nonempty
word without blanks and `j ≥ 1`. -/
def langSep : Set (List (Fin 3)) :=
  {w | ∃ i j l : ℕ, ∃ u : List (Fin 3), u ≠ [] ∧ (∀ a ∈ u, a ≠ 2) ∧ 1 ≤ j ∧
    w = List.replicate i 2 ++ u ++ List.replicate j 2 ++ u ++ List.replicate l 2}

/-- Theorem 17: `langSep` is recognized by a deterministic two-head machine without sensing
but by no deterministic data-independent machine, with any number of heads and even with
sensing. -/
def theorem17Statement : Prop :=
  langSep ∈ RD (Fin 3) 2 false ∧ ∀ h : ℕ, 1 ≤ h → langSep ∉ RDi (Fin 3) h true

end Agafonov.MultiheadLanguage
