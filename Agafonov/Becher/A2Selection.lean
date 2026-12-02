import Agafonov.Becher.A2Statements
import Agafonov.PositiveDensity
import Agafonov.OutputTimes

/-!
# Selection and two-output compression

Becher and Heiber, *Normal numbers and finite automata*,
Theoret. Comput. Sci. 477 (2013), 109–116, Section 4:
D6–D7, Lemmas 2–3, U5, and the compression derivation of
Agafonov's theorem. Use the existing pre-read selectors and
the original infinite-output preservation proposition.
-/

namespace Agafonov.Becher.A2

open Filter
open scoped ENNReal

noncomputable section

/-- D6, audit E8/E19: the restricted selector class has no nonempty
directed cycle all of whose pre-read states skip. This is a GLOBAL
condition, not one on reachable states only. Adding an unreachable
skipping self-loop to select-all leaves its behavior unchanged but
violates this condition. Ordinary Agafonov selectors need not satisfy it. -/
def NoNonselectingCycle {α : Type*} {Q : Type*} (S : Selector α Q) : Prop :=
  ¬ ∃ (p : Q) (u : List α), u ≠ [] ∧ S.run p u = p ∧
    ∀ j : ℕ, j < u.length → S.keep (S.run p (u.take j)) = false

/-- D6: the skipped subsequence uses the same state transitions and
opposite PRE-read keep bit. It need not be a restricted selector. -/
def complement {α : Type*} {Q : Type*} (S : Selector α Q) : Selector α Q where
  start := S.start
  step := S.step
  keep := fun p => Bool.not (S.keep p)

theorem all_noNonselectingCycle (α : Type*) :
    NoNonselectingCycle (Selector.all α) := by
  rintro ⟨p, u, hne, _, hskip⟩
  have hpos : 0 < u.length := List.length_pos_iff.mpr hne
  have h := hskip 0 hpos
  change true = false at h
  cases h

theorem none_hasNonselectingCycle {α : Type*} (a : α) :
    ¬ NoNonselectingCycle (Selector.none α) := by
  intro h
  apply h
  refine ⟨(), [a], by simp, rfl, ?_⟩
  intro _ _
  rfl

theorem complement_keep {α : Type*} {Q : Type*} (S : Selector α Q) (p : Q) :
    (complement S).keep p = Bool.not (S.keep p) := rfl

/-- The selector's own same-alphabet ratio (not an IL infimum).
At zero the prefix quotient has the same harmless convention as D4. -/
def selectorPrefixRate {a q : ℕ} (S : Selector (Fin a) (Fin q))
    (x : ℕ → Fin a) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else
    ((S.select S.start (prefixList x n)).length : ℝ≥0∞) / (n : ℝ≥0∞)

def selectorRate {a q : ℕ} (S : Selector (Fin a) (Fin q))
    (x : ℕ → Fin a) : ℝ≥0∞ :=
  liminf (selectorPrefixRate S x) atTop

@[simp] theorem selectorPrefixRate_zero {a q : ℕ}
    (S : Selector (Fin a) (Fin q)) (x : ℕ → Fin a) :
    selectorPrefixRate S x 0 = 0 := rfl

/-- Lemma 2: the precise floor bound for the restricted selector class.
Infinite output alone does not imply this bound: a selector keeping
after a 1 can have zero lower density on a stream with isolated 1s.
Even on normal input, three states remembering the capped trailing
run of ones (keep only at cap two) give density 1/4 < 1/3.
Use the existing normal_infinite_proper for the unrestricted case. -/
def restrictedSelectorDensityStatement : Prop :=
  ∀ (a q : ℕ), 2 ≤ a → 0 < q → ∀ S : Selector (Fin a) (Fin q),
    NoNonselectingCycle S → ∀ x : ℕ → Fin a,
      (∀ N : ℕ, N/q ≤ (S.select S.start (prefixList x N)).length) ∧
      S.InfiniteOutput x ∧ (1 : ℝ≥0∞)/(q : ℝ≥0∞) ≤ selectorRate S x

/-- Lemma 3: equal infima for one or two outputs, with the SAME alphabet
normalization on both sides. A permanently empty second tape is legal. -/
def twoOutputRatioStatement : Prop :=
  ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (x : ℕ → Fin a),
    ilRatio b 2 ha hb Nat.two_pos x = ilRatio b 1 ha hb Nat.one_pos x

/-- Lemma 3, audit E9/E10: corrected tagged frame compiler. The tag
identifies the tape, followed by exactly m payload symbols, with
m≥1. The two residual buffers remain in the final state. In the
paper's general a,b setting the denominator is n log_b a, not n.
For a=4,b=2 a fixed two-bit representation has raw rate 2 but
normalized rate 1. Individual rates have the stated overhead;
only the infima agree exactly without an overhead. -/
def twoOutputCompilerStatement : Prop :=
  ∀ (a b q m : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b), 0 < m →
    ∀ C : SequentialTable a b 2 q, C.FiniteLossless →
      ∃ (q' : ℕ) (D : SequentialTable a b 1 q'),
        D.FiniteLossless ∧
        (∀ u : List (Fin a), D.totalLength u =
          (m+1) * ((C.output u 0).length/m + (C.output u 1).length/m)) ∧
        (∀ x : ℕ → Fin a, D.streamRate ha hb x =
          (1 + (1 : ℝ≥0∞)/(m : ℝ≥0∞)) * C.streamRate ha hb x)

/-- The other direction of Lemma 3: the actual empty-second-output
embedding preserves the finite IL predicate and rate. -/
def twoOutputEmbeddingStatement : Prop :=
  ∀ (a b q : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (C : SequentialTable a b 1 q), C.FiniteLossless →
      C.withEmptySecond.FiniteLossless ∧
      (∀ x : ℕ → Fin a, C.withEmptySecond.streamRate ha hb x = C.streamRate ha hb x)

/-- U5, audit E11/E12: the causal selector/compressor product.
The final state stores both finite control states. The two histories
are the compressed selected word and the skipped word, not an
arbitrary partition (01 and 10 could otherwise give the same pieces).

Gain is evaluated at favorable COMPRESSOR cutoffs lifted by
InfiniteOutput.exists_exact_length, using eventual lower density.
A subsequence attaining the selector liminf need not attain the
compressor liminf: the audit gives alternating dominating 0- and
1-runs with selector density 1 versus 1/2 and code rates 1/2 versus
3/2. No synchronization of those unrelated subsequences is assumed.
The selected output must be infinite; the skipped one need not be. -/
def selectionCompressionStatement : Prop :=
  ∀ (a q s : ℕ) (ha : 2 ≤ a)
    (C : SequentialTable a a 1 q) (S : Selector (Fin a) (Fin s)),
    C.FiniteLossless →
      ∃ (r : ℕ) (D : SequentialTable a a 2 r) (e : Fin r ≃ Fin q × Fin s),
        D.FiniteLossless ∧
        (∀ u : List (Fin a),
          e (D.endState u) =
            (C.endState (S.select S.start u), S.run S.start u) ∧
          D.output u 0 = C.output (S.select S.start u) 0 ∧
          D.output u 1 = (complement S).select S.start u ∧
          D.totalLength u = (C.output (S.select S.start u) 0).length +
            (u.length - (S.select S.start u).length)) ∧
        (∀ x y : ℕ → Fin a, S.InfiniteOutput x → S.Produces x y →
          C.streamRate ha ha y < 1 →
          (∀ δ : ℝ≥0∞, 0 < δ → δ ≤ 1 →
            (∀ᶠ n : ℕ in atTop, δ ≤ selectorPrefixRate S x n) →
            D.streamRate ha ha x ≤ 1 - δ * (1 - C.streamRate ha ha y) ∧
              D.streamRate ha ha x < 1) ∧
          (0 < selectorRate S x →
            D.streamRate ha ha x ≤ 1 - selectorRate S x * (1 - C.streamRate ha ha y) ∧
              D.streamRate ha ha x < 1))

/-- The compression consequence on general finite selectors with
proper output. ProperOutput is the existing integer eventual density
condition; it is not a density-limit hypothesis. -/
def selectedCompressibilityStatement : Prop :=
  ∀ (a q : ℕ) (ha : 2 ≤ a) (S : Selector (Fin a) (Fin q))
    (x y : ℕ → Fin a),
    S.InfiniteOutput x → S.Produces x y → ProperOutput S x →
      Compressible a ha ha y → Compressible a ha ha x

/-- The compression derivation of the EXISTING AgafonovTheorem.
The antecedents are the new finite-record contracts, not the desired
preservation theorem. PositiveDensity provides the independent
normal_infinite_proper theorem. No new headline predicate is introduced. -/
def agafonovViaCompressionStatement : Prop :=
  normalIncompressibleStatement →
  nonnormalCompressibleStatement →
  selectedCompressibilityStatement →
  AgafonovTheorem

/-- Assembly of the U5 and Lemma 3 proof of selected compressibility.
The auxiliary rate characterization is used only at strict gain. -/
def selectedCompressibilityFromCompilersStatement : Prop :=
  selectionCompressionStatement → twoOutputRatioStatement →
    compressibilityInfimumStatement → selectedCompressibilityStatement

/-- The reverse direction of the selection characterization follows
by select-all. Both the general and the printed restricted classes
characterize normality, with infinite output required. -/
def selectorNormalCharacterizationStatement : Prop :=
  ∀ (a : ℕ), 2 ≤ a → ∀ x : ℕ → Fin a,
    (IsNormal x ↔ ∀ (q : ℕ) (S : Selector (Fin a) (Fin q)) (y : ℕ → Fin a),
      S.InfiniteOutput x → S.Produces x y → IsNormal y) ∧
    (IsNormal x ↔ ∀ (q : ℕ) (S : Selector (Fin a) (Fin q)) (y : ℕ → Fin a),
      NoNonselectingCycle S → S.InfiniteOutput x → S.Produces x y → IsNormal y)

end
end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.all_noNonselectingCycle
#print axioms Agafonov.Becher.A2.none_hasNonselectingCycle
#print axioms Agafonov.Becher.A2.complement_keep
#print axioms Agafonov.Becher.A2.selectorPrefixRate_zero
