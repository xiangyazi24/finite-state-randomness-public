# Doob non-anticipating selection: source and formal target

## Source checked directly

HLMS, “SSD draft: Selection and Agafonov’s theorem”, January 24, 2019,
§2.1, printed p.3, Theorem 2.1, supplied PDF
`huang-hlms-2019-afgonov.pdf`.

An arbitrary probability distribution on a finite alphabet is used. A strategy
is a predicate on finite input histories. Selection of position n is decided
from the prefix of length n, strictly before reading position n. Its output is
a partial infinite-stream map, defined exactly when infinitely many letters
are retained. The theorem states measure preservation if the partial map is
defined almost everywhere. The draft leaves its proof as a TODO and attributes
it to Doob.

A separate source audit verified that Agafonov's English original pp.324–325
uses binary 0<p<1 and states the finite-word prefix-selection weight bound.
Schnorr–Stimm's German p.357 invokes Doob for measure control. Their originals
are not edited here. Doob's original 1936 article has not yet been inspected
in full in this task; the bibliographic attribution is not a claim that its
precise original theorem has already been audited.

## Exact mathematical targets

Let μ be the iid product measure of a probability distribution p on a finite
alphabet A. The alphabet weights are permitted to be zero. Let D be the set
of inputs on which the non-anticipating selector produces infinitely many
letters, and let T:D→A^N be its unique infinite output.

1. D is measurable and T is measurable on D.
2. For every finite word v and every finite input horizon n, the probability
   that the output produced by horizon n begins with v is at most product p(v).
3. The partial pushforward ν(M)=μ({x∈D : T(x)∈M}) is a well-defined measure and
   satisfies ν≤μ. A genuine extension from cylinders to all measurable sets
   is required; bounds on individual cylinders alone are not that proof.
4. If μ(D)=1, then ν=μ. Any measurable totalization agreeing on D has the same
   pushforward, because it differs only on a null set.

This is a measure-level theorem. It does not say an arbitrary admissible
strategy preserves normality of every individual normal input.

## Checked results

All four mathematical targets above are proved. The checked chain includes:

- `Finite.lean`: recursive finite expectation, product-sum equality, exact
  history adapter, and `selectedPrefixMass_le`
- `Measure.lean`: actual infinitePi cylinder law, measurable history tests and
  infinite-output domain, finite-event interpretation, increasing-horizon bound
- `Partial.lean`: measurable total representative, genuine partial pushforward,
  default independence, correct total mass, and cylinder domination
- `Domination.lean`: finite-prefix algebra, generation of the product
  sigma-algebra, and a full all-measurable domination extension
- `Theorem.lean`: exact partial-map measurability and domination, equality under
  a.e. infinite output, arbitrary history predicates, and explicit completion
  to null-measurable sets

The isolated chain is checked with Lean 4.31.0-rc2 and Mathlib
96fd0fff3b8837985ae21dd02e712cb5df72ec05, one CPU, 3 GiB, and 60 seconds per
compiler invocation. The optional mixed production adapter theorem is checked
at the separately authorized 4 GiB ceiling. All audited final endpoints have
only propext, Classical.choice, and Quot.sound as axioms. No division by a
letter or word mass occurs.

## Packaging boundary

The final files are in the isolated `DoobSelection` library. Its three core
semantics replicas have only namespace/import renaming and module/public
wrappers; reversing those changes recovers the original source bodies exactly.
The production Agafonov sources are unchanged. A separate compatibility module
proves the run/select/Produces/InfiniteOutput bridge, and an optional combined
module instantiates the final measure theorem for production selectors.
