module
public import Agafonov.Becher.A3TheoremTwoHolds
public import Agafonov.Holzer.LogSpaceDefinitions
@[expose] public section

/-!
# Shuffler domains and the analytic greedy construction

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, Propositions 17–19 and 23 and Algorithm 5.22.
-/

namespace Agafonov.Becher.A3

/-- Definition 15's good event with the accepted partial-function
interpretation of Definition 12 and Section 2.2. -/
def acceptedShufflerGoodEvent {a q : ℕ} (S : SerialTransducer a a a (Fin q))
    (ε : ℝ) (u : List (Fin a)) (n : ℕ) : Set (StreamPair a) :=
  {p | ∃ z, S.Computes p.1 p.2 z ∧
    |(containedCount u (prefixList z n) : ℝ) - (n : ℝ) / (a : ℝ)^u.length| < ε * n}

/-- Proposition 17 under the accepted-domain interpretation of shufflers.
An incomplete shuffler or a shuffler starving one input can have empty domain. -/
def acceptedShufflerGoodMassStatement : Prop :=
  ∀ a n q : ℕ, ∀ ha : 0 < a, ∀ S : SerialTransducer a a a (Fin q),
    S.IsShuffler → ∀ u : List (Fin a), ∀ ε : ℝ, ConcentrationRange a u.length n ε →
      1 - 2 * (u.length : ℝ) * (a : ℝ)^(2*u.length - 2) *
        patternTailFactor a u.length n ε <
          (pairMeasure a ha (acceptedShufflerGoodEvent S ε u n)).toReal

/-- Proposition 18 for a finite collection of accepted-domain shufflers,
each checked on every positive-length pattern up to the cutoff. -/
def acceptedShufflerFiniteGoodMassStatement : Prop :=
  ∀ a t l n : ℕ, ∀ ha : 0 < a, ∀ ε : ℝ,
    0 < t → ConcentrationRange a l n ε →
      ∀ S : Fin t → (Σ q : ℕ, SerialTransducer a a a (Fin q)),
      (∀ i, (S i).2.IsShuffler) →
      1 - 2 * (t : ℝ) * (a : ℝ)^(3*l - 1) *
        Real.exp (-(ε^2 * (n : ℝ) / (3 * (l : ℝ)))) <
          (pairMeasure a ha {p | ∀ i u, 0 < u.length → u.length ≤ l →
            p ∈ acceptedShufflerGoodEvent (S i).2 ε u n}).toReal

/-- The lower inequality used to choose the first analytic horizon.
Only positive cutoffs with a nonzero floor denominator are admissible. -/
def analyticStartCondition (a n l : ℕ) : Prop :=
  0 < n ∧ 0 < l ∧ 0 < n / l ∧
    (6 : ℝ) / ((n / l : ℕ) : ℝ) ≤ analyticEpsilon a n

/-- Proposition 19 starting at the first satisfaction of the lower inequality alone.
The enumeration uses total copying emissions so that the good sets are defined everywhere. -/
def leastAnalyticThresholdStatement : Prop :=
  ∀ a : ℕ, ∀ ha : 0 < a, 2 ≤ a →
    ∀ start : ℕ, IsLeast {n | analyticStartCondition a n (analyticLength a n)} start →
    ∀ n, start ≤ n → 0 < analyticLength a n → 0 < n →
      1 - ((n : ℝ)^2)⁻¹ ≤ (pairMeasure a ha (analyticGood a n)).toReal

/-- Algorithm 5.22 uses the natural logarithm in the pattern-length cutoff. -/
noncomputable def binaryAnalyticLength (n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / 3)

/-- The binary analytic good set of Algorithm 5.22, including the empty pattern. -/
def binaryAnalyticGood (n : ℕ) : Set (StreamPair 2) :=
  {p | ∀ i, i < n → ∀ u : List (Fin 2), u.length ≤ binaryAnalyticLength n →
    p ∈ goodEvent (enumerateDriver 2 i).2 (analyticEpsilon 2 n) u n}

/-- The pair of cylinders determined by two finite prefixes. -/
def prefixPairCylinder {a : ℕ} (p : PrefixPair a) : Set (StreamPair a) :=
  {z | prefixList z.1 p.1.length = p.1 ∧ prefixList z.2 p.2.length = p.2}

/-- The good-set recursion of Algorithm 5.22. A real logarithmic starting
exponent gives the integer horizon `start * 2^(j+1)` at stage `j+1`. -/
def binaryAnalyticIntersection (start : ℕ) : ℕ → Set (StreamPair 2)
  | 0 => Set.univ
  | j + 1 => binaryAnalyticIntersection start j ∩ binaryAnalyticGood (start * 2^(j+1))

/-- The threshold-branch recursion of Algorithm 5.22. Its measure
comparison is interpreted over the reals. -/
noncomputable def binaryAnalyticPrefixes (start : ℕ) : ℕ → PrefixPair 2
  | 0 => ([], [])
  | j + 1 => by
    classical
    let p := binaryAnalyticPrefixes start j
    let c := child j p 0
    exact if 2 / (2 : ℝ)^(2*j) <
        (pairMeasure 2 (by decide) (prefixPairCylinder c ∩
          binaryAnalyticIntersection start (j+1))).toReal
      then c else child j p 1

/-- Algorithm 5.22 with its printed binary threshold and its asserted output. -/
def analyticGreedyConstructionStatement : Prop :=
  ∃ start : ℕ, IsLeast {n | analyticStartCondition 2 n (binaryAnalyticLength n)} start ∧
    Computable (fun j => let p := binaryAnalyticPrefixes start j
      (p.1.map Fin.val, p.2.map Fin.val)) ∧
    ∃ z : StreamPair 2,
      (∀ v, (∀ j, v ∈ prefixPairCylinder (binaryAnalyticPrefixes start j)) ↔ v = z) ∧
      IsNormal z.1 ∧ IsNormal z.2 ∧ FSIndependent z.1 z.2

/-- Proposition 23 in a tape-step cost model for the binary analytic
prefixes. The output consists of the interleaved digits in the first
`n` work cells on termination. Marked configurations record the actual
words visited by the exhaustive scan at the last horizon. -/
def analyticGreedyCostStatement : Prop :=
  ∃ start : ℕ, IsLeast {n | analyticStartCondition 2 n (binaryAnalyticLength n)} start ∧
    ∃ (M : Holzer.Logspace.Machine) (digit : M.Γ → Bool) (inspect : M.Q → Bool)
      (C : ℕ), M.Deterministic ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      let horizon := start * 2^n
      let input := List.replicate n true
      ∃ t c, M.Run input t c ∧ M.Terminal input c ∧
        2^horizon ≤ t ∧ t ≤ 2^(2^(C*(n+1))) ∧
        (∀ w : Fin horizon → Bool, ∃ j d, j < t ∧ M.Run input j d ∧
          inspect d.state = true ∧ ∀ i : Fin horizon, digit (d.tape i.val) = w i) ∧
        ∀ i, i < n →
          let p := binaryAnalyticPrefixes start n
          let letter := if i % 2 = 0 then p.1[i/2]? else p.2[i/2]?
          letter = some (if digit (c.tape i) then 1 else 0)

end Agafonov.Becher.A3
