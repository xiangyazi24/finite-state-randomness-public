module
public import Agafonov.MultiheadLanguage.Oblivious
public import Agafonov.MultiheadLanguage.DefinitionFive
@[expose] public section

/-!
# The equational form of the language `L_K`

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
J. Comput. System Sci. 114 (2020), Definition 5 and the proof of Theorem 8.

`ChecksK K w` states that `w` has length `4 n (m+1)` for some `n ≥ 1` and that the cell
equations of Definition 5 hold, written directly between the tracks of the cells of `w`
(with `m = midCount K`, `B = 2n`, `Y = B (2m+1)`, `c_i = 2m - i(i-1)/2` and
`S_i = B (1 + i(i-1)/2)`):

* `y_0 = scale(x_0, N)`: the track `0` of the cell `p` equals the track `1` of the cell
  `p / (2 (m+1))`, for every `p < N`;
* `x_j = y_j` for `1 ≤ j ≤ m`: the track `j+1` of the cell `B j + q` equals the track `j+1`
  of the cell `Y + q`, for `q < B`;
* `x_(m+i) = scale(y_(m+i), B c_i)` for `1 ≤ i ≤ K-3`: the track `m+i+1` of the cell
  `S_i + q` equals the track `m+i+1` of the cell `Y + q / c_i`, for `q < B c_i`.

`langKChecksStatement` says that this is the language `langK K`.
-/

namespace Agafonov.MultiheadLanguage

/-- The track `i` of the cell `p` of a word, `□` beyond the end of the word. -/
def trackAt {K : ℕ} (w : List (SigmaK K)) (p i : ℕ) : Fin 3 :=
  match w[p]? with
  | some c => track c i
  | none => 2

/-- The cell equations of Definition 5, between the tracks of the cells of a word. -/
def ChecksK (K : ℕ) (w : List (SigmaK K)) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ w.length = 4 * n * (midCount K + 1) ∧
    (∀ p, p < w.length → trackAt w p 0 = trackAt w (p / (2 * (midCount K + 1))) 1) ∧
    (∀ j, 1 ≤ j → j ≤ midCount K → ∀ q, q < 2 * n →
      trackAt w (2 * n * j + q) (j + 1) =
        trackAt w (2 * n * (2 * midCount K + 1) + q) (j + 1)) ∧
    (∀ i, 1 ≤ i → i + 3 ≤ K → ∀ q, q < 2 * n * (2 * midCount K - i * (i - 1) / 2) →
      trackAt w (2 * n * (1 + i * (i - 1) / 2) + q) (midCount K + i + 1) =
        trackAt w (2 * n * (2 * midCount K + 1) + q / (2 * midCount K - i * (i - 1) / 2))
          (midCount K + i + 1))

/-- The language `L_K` is the language of the cell equations. -/
def langKChecksStatement : Prop :=
  ∀ K : ℕ, 3 ≤ K → ∀ w : List (SigmaK K), w ∈ langK K ↔ ChecksK K w

end Agafonov.MultiheadLanguage
