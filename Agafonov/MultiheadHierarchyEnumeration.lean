module
public import Agafonov.MultiheadGambler
public import Agafonov.MultiheadFiniteWord
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Tactic.DeriveEncodable
public import Mathlib.Tactic.NormNum
@[expose] public section

/-!
# Enumeration of rational multi-head gamblers

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
Theorem 5.1, enumeration step 4.1.

A code consists of finite position and betting-state transition tables,
a rational betting table, initial states, and a positive rational
exponent. The betting table is required to be nonnegative and normalized
at every betting state.

The enumeration uses encodable finite tables and a total decoder.
Invalid decoded data is replaced by the one-state uniform gambler.
Every valid rational gambler with positive rational exponent is
represented. The stored initial capital of the decoded gambler is one;
finite-word capital is evaluated with an explicitly supplied initial
capital.
-/

namespace Agafonov

open scoped BigOperators

/-- The finite tables underlying a rational multi-head gambler.
The parameters specify the number of trailing heads and the two
finite state-space cardinalities. -/
structure RawTables (k t q : ℕ) where
  nextPosition : Fin t → Fin t
  nextBet : Fin q → (Fin k → Fin 2) → Fin 2 → Fin q
  move : Fin t → Fin k → Bool
  bet : Fin q → Fin 2 → ℚ
  startPosition : Fin t
  startBet : Fin q
  eta : ℚ

namespace MatrixNormality.ClassifierMachine.RawTablesCodec

/-- A natural leaf and a cons with a natural leaf as its left child,
in the s-expression encoding of the finite record. -/
def wireLeaf (n : ℕ) : ℕ := Nat.pair 0 n

def wireCell (a tail : ℕ) : ℕ := Nat.pair (wireLeaf a + 1) tail

/-- Natural leaves terminated by the zero leaf. -/
def wirePack : List ℕ → ℕ
  | [] => wireLeaf 0
  | a :: tail => wireCell a (wirePack tail)

/-- Decode only cons nodes whose left child is a natural leaf. -/
def wireUncell (n : ℕ) : Option (ℕ × ℕ) :=
  match Nat.unpair n with
  | (0, _) => none
  | (p + 1, tail) =>
    match Nat.unpair p with
    | (0, a) => some (a, tail)
    | _ => none

@[simp] theorem wireUncell_cell (a tail : ℕ) :
    wireUncell (wireCell a tail) = some (a, tail) := by
  simp [wireUncell, wireCell, wireLeaf]

/-- A successful cell decoding has the exact specified wire shape. -/
theorem wireUncell_sound {n a tail : ℕ}
    (h : wireUncell n = some (a, tail)) : wireCell a tail = n := by
  cases hp : Nat.unpair n with
  | mk p r =>
    cases p with
    | zero => simp [wireUncell, hp] at h
    | succ p =>
      cases hq : Nat.unpair p with
      | mk s v =>
        cases s with
        | zero =>
          have he : (v, r) = (a, tail) := Option.some.inj (by
            simpa only [wireUncell, hp, hq] using h)
          obtain ⟨ha, hb⟩ := Prod.mk.inj he
          subst a
          subst tail
          unfold wireCell wireLeaf
          rw [Nat.pair_eq_of_unpair_eq hq]
          exact Nat.pair_eq_of_unpair_eq hp
        | succ s => simp [wireUncell, hp, hq] at h

/-- Parse exactly the designated number of leaves and reject extra data,
early termination, or non-leaf branches. -/
def wireUnpack : ℕ → ℕ → Option (List ℕ)
  | 0, n => if n = wireLeaf 0 then some [] else none
  | len + 1, n => do
    let (a, tail) ← wireUncell n
    let xs ← wireUnpack len tail
    return a :: xs

@[simp] theorem wireUnpack_pack (xs : List ℕ) :
    wireUnpack xs.length (wirePack xs) = some xs := by
  induction xs with
  | nil => simp [wireUnpack, wirePack]
  | cons a xs ih => simp [wireUnpack, wirePack, ih]

/-- The parser accepts exactly the encoding of the specified number
of leaves. This excludes malformed s-expression packets. -/
theorem wireUnpack_sound {len n : ℕ} {xs : List ℕ}
    (h : wireUnpack len n = some xs) :
    xs.length = len ∧ wirePack xs = n := by
  induction len generalizing n xs with
  | zero =>
    by_cases hn : n = wireLeaf 0
    · simp [wireUnpack, hn] at h
      subst xs
      exact ⟨rfl, hn.symm⟩
    · simp [wireUnpack, hn] at h
  | succ len ih =>
    cases hc : wireUncell n with
    | none => simp [wireUnpack, hc] at h
    | some cell =>
      obtain ⟨a, tail⟩ := cell
      cases ht : wireUnpack len tail with
      | none => simp [wireUnpack, hc, ht] at h
      | some rest =>
        simp [wireUnpack, hc, ht] at h
        subst xs
        obtain ⟨hl, hw⟩ := ih ht
        exact ⟨by simp [hl], by rw [wirePack, hw]; exact wireUncell_sound hc⟩

/-- Field order, constructor tag and terminator match the derived
record encoding. -/
def wireEncode {k t q : ℕ} (r : RawTables k t q) : ℕ :=
  wirePack [0, Encodable.encode r.nextPosition, Encodable.encode r.nextBet,
    Encodable.encode r.move, Encodable.encode r.bet,
    Encodable.encode r.startPosition, Encodable.encode r.startBet, Encodable.encode r.eta]

/-- Decode the exact constructor and individual fields. -/
def wireDecodeFields {k t q : ℕ} : List ℕ → Option (RawTables k t q)
  | [0, a, b, c, d, e, f, g] => do
    let a' ← Encodable.decode (α := Fin t → Fin t) a
    let b' ← Encodable.decode (α := Fin q → (Fin k → Fin 2) → Fin 2 → Fin q) b
    let c' ← Encodable.decode (α := Fin t → Fin k → Bool) c
    let d' ← Encodable.decode (α := Fin q → Fin 2 → ℚ) d
    let e' ← Encodable.decode (α := Fin t) e
    let f' ← Encodable.decode (α := Fin q) f
    let g' ← Encodable.decode (α := ℚ) g
    return ⟨a', b', c', d', e', f', g'⟩
  | _ => none

/-- Reject a nonzero constructor tag, a malformed tree, or a field whose
own Encodable decoder fails. -/
def wireDecode {k t q : ℕ} (n : ℕ) : Option (RawTables k t q) :=
  (wireUnpack 8 n).bind wireDecodeFields

theorem wireDecode_encode {k t q : ℕ} (r : RawTables k t q) :
    wireDecode (wireEncode r) = some r := by
  cases r with
  | mk a b c d e f g =>
    let xs := [0, Encodable.encode a, Encodable.encode b, Encodable.encode c,
      Encodable.encode d, Encodable.encode e, Encodable.encode f, Encodable.encode g]
    have h : wireUnpack 8 (wirePack xs) = some xs := wireUnpack_pack xs
    change (wireUnpack 8 (wirePack xs)).bind wireDecodeFields = some ⟨a, b, c, d, e, f, g⟩
    rw [h]
    simp only [Option.bind_some, xs, wireDecodeFields, Encodable.encodek]
    rfl

end MatrixNormality.ClassifierMachine.RawTablesCodec

instance instEncodableRawTables {k t q : ℕ} : Encodable (RawTables k t q) where
  encode := MatrixNormality.ClassifierMachine.RawTablesCodec.wireEncode
  decode := MatrixNormality.ClassifierMachine.RawTablesCodec.wireDecode
  encodek := MatrixNormality.ClassifierMachine.RawTablesCodec.wireDecode_encode


/-- Raw rational data, with the state-space sizes included in the code. -/
abbrev RawCode (k : ℕ) :=
  Σ t : ℕ, Σ q : ℕ, RawTables k t q

namespace RawCode

def t {k : ℕ} (r : RawCode k) : ℕ :=
  r.1

def q {k : ℕ} (r : RawCode k) : ℕ :=
  r.2.1

def tables {k : ℕ} (r : RawCode k) : RawTables k r.t r.q :=
  r.2.2

end RawCode

/-- The validity conditions on rational tables: every wager is
nonnegative, every row is a probability distribution, and the
exponent parameter is strictly positive. -/
def RawCode.Valid {k : ℕ} (r : RawCode k) : Prop :=
  (∀ z : Fin r.q, ∀ a : Fin 2, 0 ≤ r.tables.bet z a) ∧
  (∀ z : Fin r.q, ∑ a : Fin 2, r.tables.bet z a = 1) ∧
  0 < r.tables.eta

/-- A validated rational code. The start states in the raw tables
ensure that both finite state spaces are inhabited. -/
abbrev Code (k : ℕ) :=
  {r : RawCode k // r.Valid}

namespace Code

/-- Number of positional states. -/
def t {k : ℕ} (c : Code k) : ℕ :=
  c.val.t

/-- Number of betting states. -/
def q {k : ℕ} (c : Code k) : ℕ :=
  c.val.q

/-- Positive rational exponent attached to the code. -/
def eta {k : ℕ} (c : Code k) : ℚ :=
  c.val.tables.eta

/-- The multi-head gambler decoded from a valid rational code.
Its stored initial capital is fixed to one. -/
def G {k : ℕ} (c : Code k) :
    MultiheadGambler (Fin 2) (Fin c.t) (Fin c.q) k where
  alphabet_card := by decide
  nextPosition := c.val.tables.nextPosition
  nextBet := c.val.tables.nextBet
  move := c.val.tables.move
  bet := c.val.tables.bet
  bet_nonneg := c.property.1
  bet_sum := c.property.2.1
  startPosition := c.val.tables.startPosition
  startBet := c.val.tables.startBet
  initialCapital := 1
  initialCapital_nonneg := by norm_num

end Code

/-- The total fallback code: one positional state, one betting state,
a stationary uniform wager, and exponent one. -/
def defaultCode (k : ℕ) : Code k :=
  ⟨⟨1, ⟨1, {
    nextPosition := fun _ => 0
    nextBet := fun _ _ _ => 0
    move := fun _ _ => false
    bet := fun _ _ => (1 / 2 : ℚ)
    startPosition := 0
    startBet := 0
    eta := 1
  }⟩⟩, ⟨fun _ _ => by show (0 : ℚ) ≤ 1 / 2; norm_num,
    fun _ => by show ∑ _a : Fin 2, (1 / 2 : ℚ) = 1; norm_num [Fin.sum_univ_succ],
    by show (0 : ℚ) < 1; norm_num⟩⟩

/-- Encode a gambler and a positive rational exponent as a validated
rational code. All transition and betting tables are copied literally. -/
def fromG {k t q : ℕ}
    (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) k)
    (eta : ℚ) (hη : 0 < eta) : Code k :=
  ⟨⟨t, ⟨q, {
    nextPosition := G.nextPosition
    nextBet := G.nextBet
    move := G.move
    bet := G.bet
    startPosition := G.startPosition
    startBet := G.startBet
    eta := eta
  }⟩⟩, ⟨G.bet_nonneg, G.bet_sum, hη⟩⟩

open Classical in
/-- Decode a natural number as a rational gambler code.
Invalid data and failed decoding both return the uniform fallback. -/
noncomputable def enumerate (k : ℕ) (n : ℕ) : Code k :=
  match Encodable.decode (α := RawCode k) n with
  | none => defaultCode k
  | some r =>
      if hr : r.Valid then
        ⟨r, hr⟩
      else
        defaultCode k

/-- Every validated rational code occurs in the enumeration. -/
theorem enumerate_surjective (k : ℕ) :
    Function.Surjective (enumerate k : ℕ → Code k) := by
  intro c
  refine ⟨Encodable.encode c.val, ?_⟩
  apply Subtype.ext
  simp [enumerate, Encodable.encodek, c.property]

namespace MultiheadGambler

variable {α : Type*} {T : Type*} {Q : Type*} {k : ℕ} [Fintype α] [Fintype T] [Fintype Q]

/-- The positional state depends only on the start state and the transition table. -/
theorem positionState_congr (G G' : MultiheadGambler α T Q k)
    (hs : G'.startPosition = G.startPosition) (hn : G'.nextPosition = G.nextPosition)
    (n : ℕ) : G'.positionState n = G.positionState n := by
  induction n with
  | zero => exact hs
  | succ n ih => simp only [positionState, ih, hn]

/-- Head positions depend only on the positional data of a gambler. -/
theorem position_congr (G G' : MultiheadGambler α T Q k)
    (hs : G'.startPosition = G.startPosition) (hn : G'.nextPosition = G.nextPosition)
    (hm : G'.move = G.move) (n : ℕ) (i : Fin k) :
    G'.position n i = G.position n i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [position, ih, positionState_congr G G' hs hn, hm]

/-- The finite-word capital with an explicit initial capital depends only on the positional and betting tables, not on the stored initial capital. -/
theorem finiteCapital_congr (G G' : MultiheadGambler α T Q k)
    (hs : G'.startPosition = G.startPosition) (hn : G'.nextPosition = G.nextPosition)
    (hm : G'.move = G.move) (hb : G'.bet = G.bet) (hnb : G'.nextBet = G.nextBet)
    (hsb : G'.startBet = G.startBet) (c : ℝ) (w : List α) :
    G'.finiteCapital c w = G.finiteCapital c w := by
  have hobs : G'.wordObservation = G.wordObservation := by
    funext w a i
    simp only [wordObservation, position_congr G G' hs hn hm]
  have hstep : G'.wordStep = G.wordStep := by
    funext st a
    simp only [wordStep, hobs, hnb, factor, hb]
  simp only [finiteCapital, finiteNormalizedCapital, finiteFactors, wordTrace, hstep, hsb]

end MultiheadGambler

/-- Encoding a gambler preserves all finite-word capitals when the
same explicit initial capital is supplied. This does not depend on
the gambler's stored initial-capital field. -/
theorem fromG_finiteCapital {k t q : ℕ}
    (G : MultiheadGambler (Fin 2) (Fin t) (Fin q) k)
    (eta : ℚ) (hη : 0 < eta) (w : List (Fin 2)) :
    (fromG G eta hη).G.finiteCapital 1 w =
      G.finiteCapital 1 w := by
  exact MultiheadGambler.finiteCapital_congr G (fromG G eta hη).G rfl rfl rfl rfl rfl rfl 1 w
