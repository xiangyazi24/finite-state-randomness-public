module
public import Agafonov.Holzer.BranchingProgram
public import Agafonov.Holzer.Trajectory
public import Mathlib.Data.List.OfFn
@[expose] public section

/-!
# Tuple packing and nonuniform head hierarchies

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, Theoret. Comput. Sci. 286 (2002),
97–116, §5.2, pp. 110–111, Lemmas 20–21, Theorem 22 and
Corollary 23.

The contracts follow the tuple-word repair in B4-paper-phase §3.9
and B4-cold-audit §2.6 (E12, E13, M7). The ambient input alphabet
changes under packing. Inner markers are tuple components, not
the external markers of the packed tape. No binary encoding is
implicit in a packed word.

All classes below are the existing ordinary two-way nonuniform
classes, with their exact program-exhaustion acceptance semantics.
The statements do not concern data-independent machines.
-/

namespace Agafonov.Holzer

/-- Holzer, §5.2, p. 110: the tuple alphabet consists of k-tuples
of symbols of the original marked tape. Reuse the existing
marked-symbol view type; Left and Right are distinct from each
ordinary symbol and from the external markers of a tuple tape. -/
abbrev HolzerTupleAlphabet (α : Type) (k : ℕ) :=
  HolzerView α k

/-- Holzer, §5.2, p. 110: the zero-based r-th radix digit of j,
in base m. Component zero is the least significant digit.
For packing, m is the original word length plus two. -/
def HolzerPackingDigit (m : ℕ) (hm : 0 < m) (j r : ℕ) : Fin m :=
  ⟨(j / m ^ r) % m, Nat.mod_lt _ hm⟩

/-- Holzer, §5.2, p. 110: tuple cell j of a word of length n.
Its component r reads the original marked tape at the r-th
radix digit of j, in base n+2. The original Left is cell zero
and the original Right is cell n+1, as in HolzerRead. -/
def HolzerPackedCell {α : Type} (k : ℕ) (w : List α)
    (j : Fin ((w.length + 2) ^ k)) : HolzerTupleAlphabet α k :=
  fun r => HolzerRead w
    (HolzerPackingDigit (w.length + 2)
      (Nat.succ_pos (w.length + 1)) j.val r.val)

/-- Holzer, §5.2, p. 110: the repaired tuple-word map T_k.
For positive k and m=n+2, this enumerates exactly m^k tuple cells
in increasing radix address order. Cell zero is the all-Left
tuple, and cell m^k-1 is the all-Right tuple. At the base cells
j<m only component zero can differ from Left; their first
components recover the marked original tape. The empty input
has 2^k tuple cells. No factor k or binary-code length multiplies
the tuple-word length. -/
def HolzerPackWord {α : Type} (k : ℕ) (w : List α) :
    List (HolzerTupleAlphabet α k) :=
  List.ofFn (HolzerPackedCell k w)

/-- Holzer, §5.2, p. 110: T_k(L) is the exact image language
in the entire ambient tuple-word space. Incorrect power lengths
and malformed tuple contents are outside the image; no promise
of a well-formed input is made. -/
def HolzerPackLanguage {α : Type} (k : ℕ) (L : Set (List α)) :
    Set (List (HolzerTupleAlphabet α k)) :=
  HolzerPackWord k '' L

/-- Holzer, Lemma 20, pp. 110–111, repaired tuple-word version.
For every positive k and l, packing trades a factor k in the
head count for the tuple alphabet. The Boolean determinism
parameter selects the deterministic and nondeterministic
claims independently; the movement flag is always false.
Membership on the packed side is over the full ambient alphabet,
not recognition under a valid-format promise. -/
def HolzerLemmaTwentyStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α)
    (k l : ℕ), 0 < k → 0 < l →
    ∀ (det : Bool) (L : Set (List α)),
      L ∈ HolzerNuClass α (k * l) det false ↔
      HolzerPackLanguage k L ∈
        HolzerNuClass (HolzerTupleAlphabet α k) l det false

/-- Holzer, Lemma 21, p. 111: the forward packing bound with
one additional head, for either determinism flag independently.
The width inequality uses k*l+1 ≤ k*(l+1) for positive k.
No reverse implication is asserted. -/
def HolzerLemmaTwentyOneStatement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α)
    (k l : ℕ), 0 < k → 0 < l →
    ∀ (det : Bool) (L : Set (List α)),
      L ∈ HolzerNuClass α (k * l + 1) det false →
      HolzerPackLanguage k L ∈
        HolzerNuClass (HolzerTupleAlphabet α k) (l + 1) det false

/-- Holzer, Theorem 22 and Corollary 23, p. 111:
equality at two head levels over every finite nonempty alphabet.
This is the all-alphabet proviso of B4-paper-phase §3.9, avoiding
any implicit transfer of an equality known only on binary words.
Both classes in each equality use the same alphabet and flag. -/
def HolzerNuAlphabetEquality (l r : ℕ) (det : Bool) : Prop :=
  ∀ (α : Type) (_ : Fintype α) (_ : Nonempty α),
    HolzerNuClass α l det false = HolzerNuClass α r det false

/-- Holzer, Theorem 22, p. 111: equality of positive nonuniform
head levels scales by any positive factor. The premise and
conclusion use all finite nonempty alphabets, so the premise
applies also to the tuple alphabet in Lemma 20. The quantifier
over det is outside the implication: neither deterministic
equality nor nondeterministic equality is a premise of the
other case. -/
def HolzerTheoremTwentyTwoStatement : Prop :=
  ∀ k l r : ℕ, 0 < k → 0 < l → 0 < r →
    ∀ det : Bool,
      HolzerNuAlphabetEquality l r det →
      HolzerNuAlphabetEquality (k * l) (k * r) det

/-- Holzer, Corollary 23, p. 111: if a positive head level
coincides with its doubled level, all greater levels coincide
with it. The all-alphabet premise matches Theorem 22 and can
be propagated at each dyadic multiple; head padding gives the
intermediate levels. Deterministic and nondeterministic claims
are independent implications. This does not assert that any
such equality actually occurs. -/
def HolzerCorollaryTwentyThreeStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ det : Bool,
    HolzerNuAlphabetEquality k (2 * k) det →
    ∀ j : ℕ, k ≤ j → HolzerNuAlphabetEquality j k det

end Agafonov.Holzer
