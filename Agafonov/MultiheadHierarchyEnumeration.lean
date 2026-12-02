import Agafonov.MultiheadGambler
import Agafonov.MultiheadFiniteWord
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.NormNum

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
  deriving Encodable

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

#print axioms Agafonov.Code.G
#print axioms Agafonov.fromG
#print axioms Agafonov.enumerate
#print axioms Agafonov.enumerate_surjective
#print axioms Agafonov.fromG_finiteCapital
