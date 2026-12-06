module
public import Agafonov.FSD.StatementsDLLM
public import Agafonov.BlockEntropy
public import Mathlib.Data.Nat.Digits.Defs
@[expose] public section

/-!
# Log loss, compression and block-entropy rates

Definitions and statements of Bourke, Hitchcock and Vinodchandran (2005),
including the ordinary and strong finite-state dimensions of sets and their
aligned block-entropy characterizations.
-/

namespace Agafonov.FSD.BHV

open Filter Topology
open scoped BigOperators Classical ENNReal

noncomputable section

/-- A finite-state machine that returns the label of its final state
(Bourke, Hitchcock and Vinodchandran, 2005, §§2 and 4). -/
structure Readout (α β : Type) where
  states : ℕ
  start : Fin states
  step : Fin states → α → Fin states
  label : Fin states → β

/-- The machine's label after reading the entire word. -/
def Readout.eval {α β : Type} (M : Readout α β) (w : List α) : β :=
  M.label (w.foldl M.step M.start)

/-- A predictor specifies the conditional probability of `true`
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
structure Predictor where
  probTrue : Word → ℝ
  nonneg : ∀ w, 0 ≤ probTrue w
  leOne : ∀ w, probTrue w ≤ 1

/-- The conditional probability assigned to the indicated bit. -/
def Predictor.prob (P : Predictor) (w : Word) (b : Bool) : ℝ :=
  if b then P.probTrue w else 1 - P.probTrue w

/-- A finite-state predictor has rational wagers
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
structure FinitePredictor where
  machine : Readout Bool ℚ
  nonneg : ∀ q, 0 ≤ (machine.label q : ℝ)
  leOne : ∀ q, (machine.label q : ℝ) ≤ 1

/-- The predictor induced by the rational betting table. -/
def FinitePredictor.predictor (G : FinitePredictor) : Predictor where
  probTrue w := G.machine.eval w
  nonneg w := G.nonneg (w.foldl G.machine.step G.machine.start)
  leOne w := G.leOne (w.foldl G.machine.step G.machine.start)

/-- Cumulative binary log loss, with infinite loss on a zero wager
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
def Predictor.logLoss (P : Predictor) (w : Word) : ℝ≥0∞ :=
  ∑ i : Fin w.length,
    let p := P.prob (w.take i.val) (w.get i)
    if p = 0 then ∞ else ENNReal.ofReal (-Real.logb 2 p)

/-- The liminf of the cumulative log loss per input symbol. -/
def Predictor.lowerLoss (P : Predictor) (S : Sequence) : ℝ≥0∞ :=
  liminf (fun n : ℕ => P.logLoss (pref S (n + 1)) / (n + 1 : ℝ≥0∞)) atTop

/-- The limsup of the cumulative log loss per input symbol. -/
def Predictor.upperLoss (P : Predictor) (S : Sequence) : ℝ≥0∞ :=
  limsup (fun n : ℕ => P.logLoss (pref S (n + 1)) / (n + 1 : ℝ≥0∞)) atTop

/-- Worst-case ordinary log-loss rate on a set of sequences. -/
def Predictor.lowerLossOn (P : Predictor) (X : Set Sequence) : ℝ≥0∞ :=
  ⨆ S : X, P.lowerLoss S.1

/-- Worst-case strong log-loss rate on a set of sequences. -/
def Predictor.upperLossOn (P : Predictor) (X : Set Sequence) : ℝ≥0∞ :=
  ⨆ S : X, P.upperLoss S.1

/-- The unrestricted ordinary predictor dimension
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
def hausdorffLogLossDim (X : Set Sequence) : ℝ :=
  (⨅ P : Predictor, P.lowerLossOn X : ℝ≥0∞).toReal

/-- The unrestricted strong predictor dimension
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
def packingLogLossDim (X : Set Sequence) : ℝ :=
  (⨅ P : Predictor, P.upperLossOn X : ℝ≥0∞).toReal

/-- Finite-state dimension via rational finite-state predictors
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
def dimension (X : Set Sequence) : ℝ :=
  (⨅ G : FinitePredictor, G.predictor.lowerLossOn X : ℝ≥0∞).toReal

/-- Finite-state strong dimension via rational finite-state predictors
(Bourke, Hitchcock and Vinodchandran, 2005, §2.1). -/
def strongDimension (X : Set Sequence) : ℝ :=
  (⨅ G : FinitePredictor, G.predictor.upperLossOn X : ℝ≥0∞).toReal

/-- The finite-state gale dimension of Dai, Lathrop, Lutz and Mayordomo
(2004) equals the finite-state log-loss dimension of Bourke, Hitchcock
and Vinodchandran (2005, §2.1). -/
def logLossDimensionStatement : Prop :=
  ∀ X : Set Sequence, dimension X = paperDim X

/-- For the uniform binary law, the strong log-loss dimension of a singleton
equals the rational-wager strong gale dimension (Bourke, Hitchcock and
Vinodchandran, 2005, §2.1). -/
def uniformStrongDimensionStatement : Prop :=
  ∀ S : Sequence, strongDimension {S} =
    finiteStateStrongDimension (LetterDistribution.uniform 2 (by decide)) (encodeBit ∘ S)

/-- Adjoin a finite word to the front of a sequence. -/
def prepend (w : Word) (S : Sequence) : Sequence :=
  fun n => if n < w.length then (w[n]?).getD false else S (n - w.length)

/-- Both dimensions are unchanged by changing a finite prefix
(Bourke, Hitchcock and Vinodchandran, 2005, Proposition 2.1). -/
def prefixInvarianceStatement : Prop :=
  ∀ (S : Sequence) (u v : Word),
    dimension {prepend u S} = dimension {prepend v S} ∧
    strongDimension {prepend u S} = strongDimension {prepend v S}

/-- Output length per input bit after a positive number of bits
(Bourke, Hitchcock and Vinodchandran, 2005, §5.1). -/
def prefixRatio (C : Compressor) (S : Sequence) (n : ℕ) : ℝ :=
  C.prefixRatio S (n + 1)

/-- The upper rate of a fixed compressor
(Bourke, Hitchcock and Vinodchandran, 2005, §5.3). -/
def upperRatio (C : Compressor) (S : Sequence) : ℝ :=
  limsup (prefixRatio C S) atTop

/-- The Ziv–Lempel ratio takes the minimum with an exact state count
at each prefix, then limsup, then infimum over positive state counts
(Bourke, Hitchcock and Vinodchandran, 2005, §5.1). -/
def zivLempelRatio (S : Sequence) : ℝ :=
  ⨅ k : ℕ, limsup (fun n : ℕ =>
    ⨅ C : {C : Compressor // C.IL ∧ C.states = k + 1}, prefixRatio C.1 S n) atTop

/-- Normalized empirical entropy after `n + 1` complete blocks of length
`l` (Bourke, Hitchcock and Vinodchandran, 2005, §5.2). -/
def blockEntropy (S : Sequence) (l n : ℕ) : ℝ :=
  (empiricalBlockLaw (fun i => encodeBit (S i)) l n).entropyBits / l

/-- The lower rate at one block length
(Bourke, Hitchcock and Vinodchandran, 2005, §5.2). -/
def lowerBlockRate (S : Sequence) (l : ℕ) : ℝ :=
  lowerBlockEntropy (fun i => encodeBit (S i)) l

/-- The upper rate at one block length
(Bourke, Hitchcock and Vinodchandran, 2005, §5.2). -/
def upperBlockRate (S : Sequence) (l : ℕ) : ℝ :=
  upperBlockEntropy (fun i => encodeBit (S i)) l

/-- The lower block-entropy rate of a sequence
(Bourke, Hitchcock and Vinodchandran, 2005, §5.2). -/
def lowerBlockEntropyRate (S : Sequence) : ℝ :=
  lowerEntropy (fun i => encodeBit (S i))

/-- The upper block-entropy rate of a sequence
(Bourke, Hitchcock and Vinodchandran, 2005, §5.2). -/
def upperBlockEntropyRate (S : Sequence) : ℝ :=
  upperEntropy (fun i => encodeBit (S i))

/-- Ordinary singleton dimension equals lower compression rate
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.1). -/
def dimensionCompressionStatement : Prop :=
  ∀ S : Sequence, dimension {S} = fsCompressionRatio S

/-- Strong singleton dimension equals the Ziv–Lempel compression ratio
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.2). -/
def strongDimensionZivLempelStatement : Prop :=
  ∀ S : Sequence, strongDimension {S} = zivLempelRatio S

/-- The Ziv–Lempel ratio equals upper block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.3). -/
def zivLempelBlockEntropyStatement : Prop :=
  ∀ S : Sequence, zivLempelRatio S = upperBlockEntropyRate S

/-- Strong singleton dimension equals upper block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.4). -/
def strongDimensionBlockEntropyStatement : Prop :=
  ∀ S : Sequence, strongDimension {S} = upperBlockEntropyRate S

/-- Each variational characterization uses one information-lossless
compressor for the whole set (Bourke, Hitchcock and Vinodchandran, 2005,
Theorem 5.5). -/
def classDimensionCompressionStatement : Prop :=
  ∀ X : Set Sequence,
    dimension X = (⨅ C : {C : Compressor // C.IL}, ⨆ S : X, C.1.ratio S.1) ∧
    strongDimension X = (⨅ C : {C : Compressor // C.IL}, ⨆ S : X, upperRatio C.1 S.1)

/-- At each positive block length one information-lossless compressor
approximates both entropy rates of every sequence within the specified
bound (Bourke, Hitchcock and Vinodchandran, 2005, Lemma 5.6). -/
def uniformBlockCompressorStatement : Prop :=
  ∀ l : ℕ, 0 < l → ∃ C : Compressor, C.IL ∧
    ∀ S : Sequence, C.ratio S ≤ lowerBlockRate S l + 2 / (l : ℝ) ∧
      upperRatio C S ≤ upperBlockRate S l + 2 / (l : ℝ)

/-- An information-lossless compressor bounds block entropy with an
additive correction vanishing as block length grows (Bourke, Hitchcock
and Vinodchandran, 2005, Lemma 5.7). -/
def compressorBlockEntropyBoundStatement : Prop :=
  ∀ C : Compressor, C.IL → ∃ c : ℝ, 0 ≤ c ∧
    ∀ (l : ℕ) (S : Sequence), 0 < l →
      lowerBlockRate S l ≤ C.ratio S + (c + Real.logb 2 l) / l ∧
      upperBlockRate S l ≤ upperRatio C S + (c + Real.logb 2 l) / l

/-- Grouping complete aligned blocks on a prefix into equal-size tuples
does not increase normalized empirical entropy (Bourke, Hitchcock and
Vinodchandran, 2005, Lemma 5.8). -/
def blockEntropyGroupingStatement : Prop :=
  ∀ (S : Sequence) (k l n : ℕ), 0 < k → 0 < l →
    blockEntropy S (k * l) n ≤ blockEntropy S l (k * (n + 1) - 1)

/-- Both empirical entropy rates decrease when the block length is replaced
by a positive multiple (Bourke, Hitchcock and Vinodchandran, 2005, Lemma 5.8). -/
def blockEntropyMultiplesStatement : Prop :=
  ∀ (S : Sequence) (k l : ℕ), 0 < k → 0 < l →
    lowerBlockRate S (k * l) ≤ lowerBlockRate S l ∧
    upperBlockRate S (k * l) ≤ upperBlockRate S l

/-- The ordinary and strong dimensions of an arbitrary class equal the
infima over block lengths of the worst corresponding entropy rates
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.9). -/
def classDimensionBlockEntropyStatement : Prop :=
  ∀ X : Set Sequence,
    dimension X = (⨅ l : ℕ, ⨆ S : X, lowerBlockRate S.1 (l + 1)) ∧
    strongDimension X = (⨅ l : ℕ, ⨆ S : X, upperBlockRate S.1 (l + 1))

/-- Ordinary singleton dimension equals lower block entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 5.10). -/
def dimensionBlockEntropyStatement : Prop :=
  ∀ S : Sequence, dimension {S} = lowerBlockEntropyRate S

/-- Binary sliding-window normality (Bourke, Hitchcock and Vinodchandran,
2005, §6.1, equation (6.1)). -/
def IsNormal (S : Sequence) : Prop :=
  Agafonov.IsNormal (fun n => encodeBit (S n))

/-- Ordinary finite-state dimension one characterizes normality
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.1). -/
def normalDimensionStatement : Prop :=
  ∀ S : Sequence, dimension {S} = 1 ↔ IsNormal S

/-- The number of words of length `n` in a binary language. -/
def languageCount (A : Set Word) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Bool => List.ofFn w ∈ A)).card

/-- The entropy rate of a language, clipped at zero for empty length layers
(Bourke, Hitchcock and Vinodchandran, 2005, §2.2). -/
def languageEntropy (A : Set Word) : ℝ :=
  limsup (fun n : ℕ => Real.logb 2 (languageCount A (n + 1) : ℝ) / (n + 1)) atTop

/-- Language entropy is the nonnegative convergence threshold of a
length-weighted sum (Bourke, Hitchcock and Vinodchandran, 2005, Lemma 2.2). -/
def entropyAbscissaStatement : Prop :=
  ∀ A : Set Word, languageEntropy A =
    sInf {s : ℝ | 0 ≤ s ∧ Summable (fun w : A => Real.rpow 2 (-s * (w.1.length : ℝ)))}

/-- Sequences with infinitely many prefixes in a language
(Bourke, Hitchcock and Vinodchandran, 2005, §2.2). -/
def infinitelyOftenClass (A : Set Word) : Set Sequence :=
  {S | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ pref S n ∈ A}

/-- Sequences with all sufficiently long prefixes in a language
(Bourke, Hitchcock and Vinodchandran, 2005, §2.2). -/
def eventuallyClass (A : Set Word) : Set Sequence :=
  {S | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → pref S n ∈ A}

/-- Sequences with every prefix in a language
(Bourke, Hitchcock and Vinodchandran, 2005, §3.1). -/
def everywhereClass (A : Set Word) : Set Sequence :=
  {S | ∀ n : ℕ, pref S n ∈ A}

/-- The infimum of the entropy rates of the covering languages
(Bourke, Hitchcock and Vinodchandran, 2005, §§2.2 and 3.1). -/
def coverEntropy (L : Set (Set Word)) (cover : Set Word → Set Sequence)
    (X : Set Sequence) : ℝ≥0∞ :=
  sInf {h | ∃ A ∈ L, X ⊆ cover A ∧ h = ENNReal.ofReal (languageEntropy A)}

/-- Upper box dimension via distinct occupied prefix cylinders
(Bourke, Hitchcock and Vinodchandran, 2005, §3.1). -/
def boxDimension (X : Set Sequence) : ℝ :=
  languageEntropy {w | ∃ S ∈ X, pref S w.length = w}

/-- Recognition by a finite binary automaton. -/
def IsRegular (A : Set Word) : Prop :=
  ∃ M : Readout Bool Bool, ∀ w : Word, w ∈ A ↔ M.eval w = true

/-- The regular-language entropy using infinitely many prefixes. -/
def regularEntropy (X : Set Sequence) : ℝ :=
  (coverEntropy {A | IsRegular A} infinitelyOftenClass X).toReal

/-- The regular-language entropy using eventual coverage of prefixes. -/
def regularStrongEntropy (X : Set Sequence) : ℝ :=
  (coverEntropy {A | IsRegular A} eventuallyClass X).toReal

/-- The regular-language entropy using coverage of every prefix. -/
def regularEverywhereEntropy (X : Set Sequence) : ℝ :=
  (coverEntropy {A | IsRegular A} everywhereClass X).toReal

/-- The language of prefixes of words in a given language. -/
def prefixClosure (A : Set Word) : Set Word :=
  {w | ∃ u : Word, w ++ u ∈ A}

/-- All-prefix covers recover upper box dimension
(Bourke, Hitchcock and Vinodchandran, 2005, Proposition 3.1). -/
def boxDimensionCoverStatement : Prop :=
  ∀ X : Set Sequence,
    boxDimension X = (coverEntropy Set.univ everywhereClass X).toReal

/-- Prefix closure leaves regular-language entropy unchanged
(Bourke, Hitchcock and Vinodchandran, 2005, Lemma 3.2). -/
def regularPrefixEntropyStatement : Prop :=
  ∀ A : Set Word, IsRegular A → languageEntropy A = languageEntropy (prefixClosure A)

/-- Three regular-language prefix coverage conventions have the same entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 3.3). -/
def regularCoverageEquivalenceStatement : Prop :=
  ∀ X : Set Sequence, regularEntropy X = regularStrongEntropy X ∧
    regularEntropy X = regularEverywhereEntropy X

/-- Upper box dimension is at most regular entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Corollary 3.4). -/
def boxLeRegularEntropyStatement : Prop :=
  ∀ X : Set Sequence, boxDimension X ≤ regularEntropy X

/-- Regular entropy bounds finite-state strong dimension
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 3.5). -/
def strongDimensionLeRegularEntropyStatement : Prop :=
  ∀ X : Set Sequence, strongDimension X ≤ regularEntropy X

/-- A sequence meets an extension function when the prescribed extension
at some prefix is again a prefix (Bourke, Hitchcock and Vinodchandran, 2005, §4). -/
def Meets (S : Sequence) (f : Word → Word) : Prop :=
  ∃ n : ℕ, pref S (n + (f (pref S n)).length) = pref S n ++ f (pref S n)

/-- A finite-state generic sequence meets all finite-state extension
functions (Bourke, Hitchcock and Vinodchandran, 2005, §4). -/
def IsGeneric (S : Sequence) : Prop :=
  ∀ M : Readout Bool Word, Meets S M.eval

/-- A finite-state function chooses a missing cylinder above every prefix
(Bourke, Hitchcock and Vinodchandran, 2005, §4). -/
def IsNowhereDense (X : Set Sequence) : Prop :=
  ∃ M : Readout Bool Word, ∀ (w : Word) (S : Sequence), S ∈ X →
    pref S (w ++ M.eval w).length ≠ w ++ M.eval w

/-- Generic sequences avoid every finite-state nowhere dense set
(Bourke, Hitchcock and Vinodchandran, 2005, Proposition 4.1). -/
def genericAvoidsNowhereDenseStatement : Prop :=
  ∀ S : Sequence, IsGeneric S ↔ ∀ X : Set Sequence, IsNowhereDense X → S ∉ X

/-- An exponential lower bound at infinitely many lengths bounds regular
entropy from below (Bourke, Hitchcock and Vinodchandran, 2005, Lemma 4.2). -/
def prefixCountEntropyStatement : Prop :=
  ∀ (A : Set Word) (s : ℝ), IsRegular A →
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      Real.rpow 2 (s * (n : ℝ)) ≤ (languageCount (prefixClosure A) n : ℝ)) →
    s ≤ languageEntropy A

/-- Finite-state nowhere density characterizes regular entropy below one
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 4.3). -/
def regularEntropyNowhereDenseStatement : Prop :=
  ∀ X : Set Sequence, regularEntropy X < 1 ↔ IsNowhereDense X

/-- Generic sequences are precisely the sequences of regular entropy one
(Bourke, Hitchcock and Vinodchandran, 2005, Corollary 4.4). -/
def genericRegularEntropyStatement : Prop :=
  ∀ S : Sequence, IsGeneric S ↔ regularEntropy {S} = 1

/-- A class containing a generic sequence has regular entropy one
(Bourke, Hitchcock and Vinodchandran, 2005, Corollary 4.5). -/
def classGenericRegularEntropyStatement : Prop :=
  ∀ X : Set Sequence, (∃ S ∈ X, IsGeneric S) → regularEntropy X = 1

/-- The length-`l` word starting at position `i`. -/
def window (S : Sequence) (i l : ℕ) : Word :=
  List.ofFn (fun j : Fin l => S (i + j.val))

/-- Every finite word occurs as a factor of a saturated sequence. -/
def IsSaturated (S : Sequence) : Prop :=
  ∀ w : Word, ∃ i : ℕ, window S i w.length = w

/-- Regular entropy one is equivalent to saturation
(Bourke, Hitchcock and Vinodchandran, 2005, Corollary 4.6). -/
def saturatedRegularEntropyStatement : Prop :=
  ∀ S : Sequence, regularEntropy {S} = 1 ↔ IsSaturated S

/-- The class of all ultimately periodic sequences has dimension one
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.2). -/
def periodicClassDimensionStatement : Prop :=
  dimension RationalSequences = 1

/-- The sequence is the characteristic sequence of a regular language in
length-lexicographic order (Bourke, Hitchcock and Vinodchandran, 2005, §6.2). -/
def IsRegularCharacteristic (S : Sequence) : Prop :=
  IsRegular (sequenceLanguage S)

/-- The class of characteristic sequences of all regular languages has
dimension one (Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.3). -/
def regularClassDimensionStatement : Prop :=
  dimension {S | IsRegularCharacteristic S} = 1

/-- The number of distinct factors at a given length
(Bourke, Hitchcock and Vinodchandran, 2005, §6.2). -/
def factorCount (S : Sequence) (l : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin l → Bool => ∃ i : ℕ, window S i l = List.ofFn w)).card

/-- The per-letter factor complexity exponent
(Bourke, Hitchcock and Vinodchandran, 2005, §6.2). -/
def factorExponent (S : Sequence) (l : ℕ) : ℝ :=
  Real.logb 2 (factorCount S l : ℝ) / l

/-- The factor entropy, whose defining limsup is a limit by submultiplicativity. -/
def factorEntropy (S : Sequence) : ℝ :=
  limsup (factorExponent S) atTop

/-- Regular entropy is bounded by factor entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Lemma 6.4). -/
def regularEntropyFactorBoundStatement : Prop :=
  ∀ S : Sequence, regularEntropy {S} ≤ factorEntropy S

/-- Subexponential factor complexity forces zero dimension and regular
entropy (Bourke, Hitchcock and Vinodchandran, 2005, Corollary 6.5). -/
def subexponentialFactorsDimensionStatement : Prop :=
  ∀ S : Sequence, Tendsto (factorExponent S) atTop (𝓝 0) →
    dimension {S} = 0 ∧ regularEntropy {S} = 0

/-- A finite automaton reads canonical base representations most significant
digit first. The representation of zero is a single zero
(Bourke, Hitchcock and Vinodchandran, 2005, §6.2). -/
def IsAutomatic (S : Sequence) : Prop :=
  ∃ (base : ℕ) (M : Readout ℕ Bool), 2 ≤ base ∧
    ∀ n : ℕ, S n = M.eval (if n = 0 then [0] else (Nat.digits base n).reverse)

/-- A polynomial upper bound for factor counts at positive lengths. -/
def FactorPolynomialBound (S : Sequence) (degree : ℕ) : Prop :=
  ∃ c : ℕ, ∀ l : ℕ, 0 < l → factorCount S l ≤ c * l ^ degree

/-- Automatic sequences have linear factor complexity
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.6). -/
def automaticFactorBoundStatement : Prop :=
  ∀ S : Sequence, IsAutomatic S → FactorPolynomialBound S 1 ∧ factorEntropy S = 0

/-- An individual regular language has zero dimension and regular entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Theorem 6.7). -/
def regularSequenceDimensionStatement : Prop :=
  ∀ S : Sequence, IsRegularCharacteristic S → dimension {S} = 0 ∧ regularEntropy {S} = 0

/-- Iterated application of a morphism specified by its action on the two bits. -/
def morphicPrefix (phi : Bool → Word) (a : Bool) : ℕ → Word
  | 0 => [a]
  | n + 1 => (morphicPrefix phi a n).flatMap phi

/-- A pure morphic sequence is the limit of the iterates from a letter on
which the expanding morphism is prolongable (Bourke, Hitchcock and
Vinodchandran, 2005, §6.3). -/
def IsPureMorphic (S : Sequence) : Prop :=
  ∃ (phi : Bool → Word) (a : Bool) (w : Word),
    (∀ b : Bool, 2 ≤ (phi b).length) ∧ w ≠ [] ∧ phi a = a :: w ∧
      ∀ n : ℕ, pref S (morphicPrefix phi a n).length = morphicPrefix phi a n

/-- A morphic sequence is a letterwise coding of a pure morphic sequence
(Bourke, Hitchcock and Vinodchandran, 2005, §6.3). -/
def IsMorphic (S : Sequence) : Prop :=
  ∃ (T : Sequence) (code : Bool → Bool), IsPureMorphic T ∧ ∀ n : ℕ, S n = code (T n)

/-- The sequence generated by an expanding prolongable morphism has at
most quadratic factor complexity (Bourke, Hitchcock and Vinodchandran,
2005, Theorem 6.8 with the generation condition). -/
def pureMorphicFactorBoundStatement : Prop :=
  ∀ S : Sequence, IsPureMorphic S → FactorPolynomialBound S 2

/-- Morphic sequences have zero dimension and regular entropy
(Bourke, Hitchcock and Vinodchandran, 2005, Corollary 6.9). -/
def morphicDimensionStatement : Prop :=
  ∀ S : Sequence, IsMorphic S → dimension {S} = 0 ∧ regularEntropy {S} = 0

end
end Agafonov.FSD.BHV
