module
public import Agafonov.MultiheadLanguage.Model
@[expose] public section

/-!
# Corollary 11 of Duris, Kralovic and Pardubska (statement contract)

Duris, Kralovic, Pardubska, "Data-independent versus data-dependent multihead
automata", Corollary 11 (JCSS 114, 2020, p. 131).  Fix `m ≥ 1`, `h ≥ 1` and
polynomially bounded padding lengths `d_1(n), ..., d_{2m+1}(n)`.  The promise
`P` consists of the words
`□^{d_1(n)} w_1 □^{d_2(n)} w_2 ... w_{2m} □^{d_{2m+1}(n)}` with `n ≥ 1` and every
`w_i` a binary word of length `n`; the yes part `Y` requires `w_i = w_{2m+1-i}`
for every `i`.  If a one-way nondeterministic `h`-head automaton accepts `Y` and
rejects `P \ Y`, then `m ≤ C(h, 2)`.

The letters are `Sigma3`: `0` and `1` are the two binary letters and `2` is the
padding letter.  Blocks are indexed from zero; the padding in front of block `i`
has length `d n i` and the final padding has length `d n (2 m)`.  The automaton
senses coincidences, which only strengthens the conclusion.
-/

namespace Agafonov.MultiheadLanguage

/-- The binary letter of a Boolean. -/
def bitLetter (b : Bool) : Sigma3 := if b then 1 else 0

/-- The padded word of the promise: block `i` of `n` bits is preceded by `d n i`
padding letters, and `d n (2 m)` padding letters follow the last block. -/
def paddedWord (m : ℕ) (d : ℕ → ℕ → ℕ) (n : ℕ) (ws : Fin (2 * m) → Fin n → Bool) :
    List Sigma3 :=
  (List.finRange (2 * m)).flatMap (fun i : Fin (2 * m) =>
    List.replicate (d n i.val) sep ++ List.ofFn (fun p => bitLetter (ws i p))) ++
    List.replicate (d n (2 * m)) sep

/-- The yes condition: block `i` equals block `2m + 1 - i`. -/
def PaddedMatched (m : ℕ) {n : ℕ} (ws : Fin (2 * m) → Fin n → Bool) : Prop :=
  ∀ i : Fin (2 * m), ws i = ws (Fin.rev i)

/-- Corollary 11: an automaton that accepts every matched padded word and rejects
every unmatched padded word of the promise needs `m ≤ C(h, 2)`. -/
def corollaryElevenStatement : Prop :=
  ∀ (m h : ℕ) (d : ℕ → ℕ → ℕ), 1 ≤ m → 1 ≤ h →
    (∃ c e : ℕ, ∀ n j, d n j ≤ c * (n + 1) ^ e) →
    ∀ L ∈ R Sigma3 h true,
      (∀ n, 1 ≤ n → ∀ ws : Fin (2 * m) → Fin n → Bool,
        PaddedMatched m ws → paddedWord m d n ws ∈ L) →
      (∀ n, 1 ≤ n → ∀ ws : Fin (2 * m) → Fin n → Bool,
        ¬ PaddedMatched m ws → paddedWord m d n ws ∉ L) →
      m ≤ h.choose 2

end Agafonov.MultiheadLanguage
