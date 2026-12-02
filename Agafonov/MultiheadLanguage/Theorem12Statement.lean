import Agafonov.MultiheadLanguage.TwoWay
import Mathlib.Data.Int.Basic

/-!
# The three-head simulation contract

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, JCSS 114 (2020), Theorem 12 and Claims 13–14,
repaired Lemmas 15–16.

The contract uses the existing full padded trajectory predicate.
The cold audit's correction is "HOLDS under F (and U);
REPAIR/HOLD for unrestricted P." The literal common-prefix
convention does not license the canonical unary continuation:
a head may halt on a but continue on b, agreeing while both
runs exist and disagreeing after padding. This is a counterexample
to that inference, not to the unrestricted language-class claim.

All alphabets are finite, including the empty alphabet, and the
source head count is positive. Sensing is disabled in both classes.
The source starts at its first data cell (right marker on empty
input); adding one to positions uses the two-marker coordinates.
The common extra initial advance of the embedding is not a
simulated transition. No right-marker drain of the source machine
is assumed. The output can satisfy uniform duration (U), but the
headline only requires full positional independence (F).
-/

namespace Agafonov.MultiheadLanguage

/-- Theorem 12, with the full-trajectory convention of the cold audit. -/
def theorem12Statement : Prop :=
  ∀ (α : Type) (_ : Fintype α) (h : ℕ), 1 ≤ h →
    ∀ L : Set (List α), L ∈ RDi α h false → L ∈ RDiTwoWay α 3 false

/-- Conservative horizon, including endpoint configurations, stationary
steps and the marker coordinate (E9). Only finite maximal computations
are bounded; infinite computations remain nonaccepting. -/
def TwelveHorizon (q h n : ℕ) : ℕ :=
  q * (h * (n + 1) + 1) + 1

theorem twelveHorizon_pos (q h n : ℕ) : 0 < TwelveHorizon q h n :=
  Nat.succ_pos _

/-- A fixed rational affine expression, with positive denominator. -/
structure TwelveAffine where
  slope : ℤ
  intercept : ℤ
  denominator : ℕ
  denominator_pos : 0 < denominator

/-- Evaluation may be used only with its exact integrality and
nonnegativity certificate, rather than silently rounding. -/
def TwelveAffine.value (e : TwelveAffine) (n : ℕ) : ℕ :=
  ((e.slope * (n : ℤ) + e.intercept) / (e.denominator : ℤ)).toNat

def TwelveAffine.exactAt (e : TwelveAffine) (n m : ℕ) : Prop :=
  (e.denominator : ℤ) * (m : ℤ) = e.slope * (n : ℤ) + e.intercept

/-- Finite syntax for unary guards after clearing fixed positive
denominators. Congruence has a positive fixed modulus; no arbitrary
length predicate is hidden in a descriptor. -/
inductive TwelveGuard
  | nonneg (a b : ℤ)
  | congruence (a b : ℤ) (d : ℕ) (hd : 0 < d)
  | both (g h : TwelveGuard)
  | either (g h : TwelveGuard)
  | neg (g : TwelveGuard)

def TwelveGuard.holds : TwelveGuard → ℕ → Prop
  | .nonneg a b, n => 0 ≤ a * (n : ℤ) + b
  | .congruence a b d _, n => (a * (n : ℤ) + b) % (d : ℤ) = 0
  | .both g h, n => g.holds n ∧ h.holds n
  | .either g h, n => g.holds n ∨ h.holds n
  | .neg g, n => ¬ g.holds n

/-- A finite unary guard evaluator. Its update runs once per ordinary
cell during a marker-controlled scan, independent of the data. -/
structure TwelveUnaryControl where
  size : ℕ
  start : Fin size
  tick : Fin size → Fin size
  test : Fin size → Bool

def TwelveUnaryControl.state (U : TwelveUnaryControl) : ℕ → Fin U.size
  | 0 => U.start
  | n + 1 => U.tick (U.state n)

/-- Source marker status is a right-marker bit. The initial left-marker
phase of the embedding is a separate common advance. On the canonical
unary source word, these bits determine the whole nonsensing view. -/
def TwelveFrozenView {α : Type} {h : ℕ} (a : α) (right : Fin h → Bool) : View α h :=
  ⟨fun i => if right i then none else some a, fun _ _ => false⟩

/-- A frozen source action must respect the right marker and the
explicit halt table; an undefined or illegal action is not a step. -/
def TwelveFrozenEnabled {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (right : Fin h → Bool) (s : Fin q) (z : Action q h) : Prop :=
  A.halt s = none ∧ z ∈ A.delta s (TwelveFrozenView a right) ∧
    ∀ i, right i = true → z.2 i = false

/-- Autonomous padded transition for one fixed unary marker vector.
No length is an argument of this finite table. -/
def TwelveFrozenTable {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (right : Fin h → Bool) (F : Fin q → Action q h) : Prop :=
  ∀ s, TwelveFrozenEnabled A a right s (F s) ∨
    ((∀ z, ¬ TwelveFrozenEnabled A a right s z) ∧ F s = (s, fun _ => false))

def twelveOrbitState {h q : ℕ} (F : Fin q → Action q h) (s : Fin q) : ℕ → Fin q
  | 0 => s
  | t + 1 => (F (twelveOrbitState F s t)).1

def twelveOrbitDisplacement {h q : ℕ} (F : Fin q → Action q h)
    (s : Fin q) : ℕ → Fin h → ℕ
  | 0 => fun _ => 0
  | t + 1 => fun i => twelveOrbitDisplacement F s t i +
      ((F (twelveOrbitState F s t)).2 i).toNat

/-- Eventual orbit periodicity with the exact prefix displacement
identity, including zero velocity and an empty transient. -/
def TwelveOrbitPeriodic {h q : ℕ} (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) : Prop :=
  0 < p ∧ u + p ≤ q ∧
    ∀ z r, r < p →
      twelveOrbitState F s (u + p * z + r) = twelveOrbitState F s (u + r) ∧
      ∀ i, twelveOrbitDisplacement F s (u + p * z + r) i =
        twelveOrbitDisplacement F s (u + r) i +
          z * (twelveOrbitDisplacement F s (u + p) i -
            twelveOrbitDisplacement F s u i)

/-- One concrete interval in the partition of source transition times. -/
structure TwelveInterval (h : ℕ) where
  start : ℕ
  duration : ℕ
  right : Fin h → Bool

/-- Consecutive positive-duration phases cover precisely [S,H). -/
def TwelvePartition {h : ℕ} (H : ℕ) : ℕ → List (TwelveInterval h) → Prop
  | S, [] => S = H
  | S, p :: ps =>
      p.start = S ∧ 0 < p.duration ∧ S + p.duration ≤ H ∧
        TwelvePartition H (S + p.duration) ps

/-- Source statuses agree throughout a phase, and a nonfinal endpoint
has an actual changed status. This includes the last source guard
of E8, not just a check that an extrapolated coordinate is in bounds. -/
def TwelveIntervalRealizes {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (n : ℕ) (p : TwelveInterval h) : Prop :=
  (∀ t < p.duration, ∃ c,
    PaddedReach false A (List.replicate n a) (p.start + t) c ∧
      ∀ i, c.pos i = n ↔ p.right i = true) ∧
  (p.start + p.duration < TwelveHorizon q h n → ∃ c,
    PaddedReach false A (List.replicate n a) (p.start + p.duration) c ∧
      ∃ i, ¬ (c.pos i = n ↔ p.right i = true))

/-- A symbolic phase, including both boundary vectors. All labels and
coefficients are independent of n. The periodic quotient is relevant
only when the duration exceeds the transient. In particular, slopes
and period velocities need not be positive (repaired Lemma 15). -/
structure TwelvePhaseCode (h q : ℕ) where
  start : TwelveAffine
  duration : TwelveAffine
  origin : Fin h → TwelveAffine
  ending : Fin h → TwelveAffine
  right : Fin h → Bool
  state : Fin q
  table : Fin q → Action q h
  transient : ℕ
  period : ℕ
  residue : ℕ
  quotient : TwelveAffine

def TwelvePhaseCode.interval {h q : ℕ} (p : TwelvePhaseCode h q)
    (n : ℕ) : TwelveInterval h :=
  ⟨p.start.value n, p.duration.value n, p.right⟩

/-- A symbolic phase describes the actual canonical states and
positions at every local time, including the endpoint. Physical
positions are one more than the source's zero-based data addresses. -/
def TwelvePhaseRealizes {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (n : ℕ) (p : TwelvePhaseCode h q) : Prop :=
  let S := p.start.value n
  let L := p.duration.value n
  p.start.exactAt n S ∧ p.duration.exactAt n L ∧
  TwelveFrozenTable A a p.right p.table ∧
  TwelveOrbitPeriodic p.table p.state p.transient p.period ∧
  (p.transient < L →
    p.quotient.exactAt n (p.quotient.value n) ∧ p.residue < p.period ∧
      L = p.transient + p.period * p.quotient.value n + p.residue) ∧
  (∀ i, (p.origin i).exactAt n ((p.origin i).value n)) ∧
  (∀ i, (p.ending i).exactAt n ((p.ending i).value n) ∧
    (p.ending i).value n = (p.origin i).value n +
      twelveOrbitDisplacement p.table p.state L i) ∧
  TwelveIntervalRealizes A a n (p.interval n) ∧
  ∀ t ≤ L, ∃ c,
    PaddedReach false A (List.replicate n a) (S + t) c ∧
      c.state = twelveOrbitState p.table p.state t ∧
      ∀ i, c.pos i + 1 = (p.origin i).value n +
        twelveOrbitDisplacement p.table p.state t i

/-- Each finite descriptor consists of a syntactic guard and a list of
symbolic phases. Validity is not the guard itself; it must be proved. -/
structure TwelveDescriptor (h q : ℕ) where
  guard : TwelveGuard
  phases : List (TwelvePhaseCode h q)

def TwelveDescriptor.valid {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (n : ℕ) (d : TwelveDescriptor h q) : Prop :=
  d.phases.length ≤ 2 * h + 1 ∧
    TwelvePartition (TwelveHorizon q h n) 0 (d.phases.map (fun p => p.interval n)) ∧
    ∀ p ∈ d.phases, TwelvePhaseRealizes A a n p

/-- Soundness for every admitted length and completeness of the
finite family for all positive lengths. Nonunique valid labels
are allowed; every one describes the genuine canonical run. -/
def TwelveCertificateFamily {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (D : List (TwelveDescriptor h q)) : Prop :=
  (∀ n, 1 ≤ n → ∃ d ∈ D, d.guard.holds n) ∧
    ∀ d ∈ D, ∀ n, 1 ≤ n → d.guard.holds n → d.valid A a n

/-- A marker-only subroutine, with an arbitrary supplied entry
configuration rather than an additional input-length argument in
its finite transition table. Unit letters erase all ordinary data. -/
def TwelveRoutineHalts {k q : ℕ} (A : TwoWayMachine Unit k q)
    (n : ℕ) (c d : Config k q) : Prop :=
  Relation.ReflTransGen (TwoWayStep false A (List.replicate n ())) c d ∧
    TwoWayTerminal false A (List.replicate n ()) d ∧ A.final d.state = true

/-- The signed counter represented by a bounded high digit and a
physical low digit in radix n+2. The sign is stored in finite control. -/
def twelveCounterValue (n high pos : ℕ) (neg : Bool) : ℤ :=
  let z : ℤ := (high * (n + 2) + pos : ℕ)
  if neg then -z else z

/-- A counter program has one counter head and r additional heads.
Its finite entry/exit interface stores a bounded high digit, sign,
operation direction and a zero-test bit, not the full counter value. -/
structure TwelveCounterProgram (B r : ℕ) where
  size : ℕ
  machine : TwoWayMachine Unit (r + 1) size
  entry : Bool → Fin (B + 1) → Bool → Fin size
  high : Fin size → Fin (B + 1)
  negative : Fin size → Bool
  zeroTest : Fin size → Bool

/-- Apply an affine number of signed unit commands. All additional
heads start and finish at the left marker. The bound is the exact
largest representable magnitude; zero is tested on the result.
The single-head unit-command case is Claim 13. With one scratch
head it includes the signed affine emitter and comparison of E11. -/
def TwelveCounterCorrect {B r : ℕ} (P : TwelveCounterProgram B r)
    (E : TwelveAffine) : Prop :=
  TwoWayDeterministic P.machine ∧
  ∀ n amount, E.exactAt n amount → ∀ (high : Fin (B + 1)) (neg plus : Bool) p,
    p ≤ n + 1 →
    let z := twelveCounterValue n high.val p neg
    let target := if plus then z + (amount : ℤ) else z - (amount : ℤ)
    target.natAbs ≤ B * (n + 2) + n + 1 →
    ∃ d, TwelveRoutineHalts P.machine n
      ⟨P.entry plus high neg, fun i => if i = 0 then p else 0⟩ d ∧
      twelveCounterValue n (P.high d.state).val (d.pos 0) (P.negative d.state) = target ∧
      (P.zeroTest d.state = true ↔ target = 0) ∧
      ∀ i, i ≠ 0 → d.pos i = 0

/-- Claim 14, with relabeled heads: preserve time, copy its physical
coordinate to countdown, reset probe. High digits are copied in control. -/
def TwelveCopyCorrect {q : ℕ} (A : TwoWayMachine Unit 3 q) : Prop :=
  TwoWayDeterministic A ∧
    ∀ n (p : Fin 3 → ℕ), (∀ i, p i ≤ n + 1) →
      ∃ d, TwelveRoutineHalts A n ⟨A.start, p⟩ d ∧
        d.pos 0 = p 0 ∧ d.pos 1 = p 0 ∧ d.pos 2 = 0

/-- Lemma 16, exact nonnegative affine advance with room on the tape.
Scratch (head zero) returns left; the probe (head one) advances by
the prescribed integer, not by an ambiguous absolute coordinate. -/
def TwelveProbeCorrect {q : ℕ} (A : TwoWayMachine Unit 2 q)
    (E : TwelveAffine) : Prop :=
  TwoWayDeterministic A ∧
    ∀ n amount p, E.exactAt n amount → p + amount ≤ n + 1 →
      ∃ d, TwelveRoutineHalts A n
        ⟨A.start, fun i => if i = 0 then 0 else p⟩ d ∧
        d.pos 0 = 0 ∧ d.pos 1 = p + amount

def twelveUnitCommand : TwelveAffine := ⟨0, 1, 1, Nat.one_pos⟩

/-- The certificate-family contract consumes an actual deterministic
source table and the finite descriptors. The final compiler must
realize a physical three-head machine (not just a schedule), and
its full padded trajectory also synchronizes the terminal time. -/
def TwelveSimulationGoal {α : Type} {h q : ℕ} (A : Machine α h q)
    (a : α) (D : List (TwelveDescriptor h q)) : Prop :=
  Deterministic A → DataIndependent false A → TwelveCertificateFamily A a D →
    ∃ (s : ℕ) (B : TwoWayMachine α 3 s),
      TwoWayDeterministic B ∧ TwoWayUniformDuration false B ∧
        twoWayLanguage false B = language false A

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.twelveHorizon_pos
