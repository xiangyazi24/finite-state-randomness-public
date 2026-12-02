# Non-anticipating selection and Doob's measure theorem

A checked reconstruction of the measure-theoretic dependency stated as Theorem
2.1 in the supplied HLMS exposition (2019, §2.1). This stage proves the actual
partial-map theorem, not merely a finite-word surrogate.

## Result

For any finite discrete alphabet, any probability measure μ on that alphabet,
and any selector that decides whether to retain a letter before reading it:

- The infinite-output domain D is measurable
- The unique infinite selected output T:D→A^N is measurable
- For every measurable output set B, including completed-measurable sets,
  μ^N({x∈D : T(x)∈B}) ≤ μ^N(B)
- If D has full μ^N measure, the inequality is an equality

No full-support assumption is imposed: letters of probability zero are allowed.
No finiteness or countability assumption is imposed on the selector state type.
The literal strategy τ:List A→Bool is realized using the entire input history
as its state. There is no positive-density assumption.

This is a statement about measures. It does **not** assert that every normal
individual input is preserved by every history-dependent strategy.

## Main entry points

Import `DoobSelection.Theorem`.

- `DoobSelection.partialOutput`: map with exact infinite-output subtype domain
- `DoobSelection.selectedPreimage`: inverse image of that partial map
- `DoobSelection.measurable_partialOutput`
- `DoobSelection.measurableSet_infiniteOutput`
- `DoobSelection.measure_selectedPreimage_le`
- `DoobSelection.measure_selectedPreimage_eq_of_ae_infinite`
- `DoobSelection.measure_selectedPreimage_le_null`
- `DoobSelection.measure_selectedPreimage_eq_of_ae_infinite_null`
- `DoobSelection.historyStrategy_measure_preserving`

The `*_null` versions cover the completion of the product sigma-algebra.
`partialLaw_none` records that the selector which never retains a letter has
zero partial output measure, illustrating the need for the a.e.-infinite
condition in the equality theorem.

## Proof route

1. `Finite.lean` proves the weighted finite-horizon selected-prefix bound
   by recursion on the input word length, then identifies that recursion with
   the finite product sum over all input words
2. `Measure.lean` constructs the Bernoulli measure using
   `Measure.infinitePi`, computes its exact cylinder masses, proves finite
   history tests and D measurable, and passes the horizon bound to the
   increasing union over all input horizons
3. `Partial.lean` proves a total representative measurable by countable
   finite-history witnesses, restricts the input measure to D before mapping,
   and proves this partial pushforward independent of the default letter
4. `Domination.lean` constructs the finite-prefix set algebra, proves it
   generates the product sigma-algebra, and upgrades its atom bounds to full
   domination by approximation in the combined measure μ+ν
5. `Theorem.lean` combines these results and upgrades domination to equality
   exactly when the domain has full measure

No division by symbol probabilities or word probabilities is used. Zero-mass
cylinders therefore cause no exceptional branch or hidden support restriction.

## Checked environment and integration

- Lean: `leanprover/lean4:v4.31.0-rc2`
- Mathlib: `96fd0fff3b8837985ae21dd02e712cb5df72ec05`
- All isolated-library and lightweight adapter checks use the shared serialized
  gate, one CPU, 3072 MiB, and a 60-second active timeout
- The optional mixed production/measure integration check uses the separately
  authorized 4096 MiB ceiling with the same CPU, timeout, and gate
- All final theorem axiom audits report only `propext`, `Classical.choice`,
  and `Quot.sound`
- No `sorry`, custom axioms, `unsafe`, admitted theorem, or preservation
  hypothesis is introduced
- The main repository and original PDF/translation files were not modified
- The verification pass did not modify the production core or umbrella

The proof is an isolated `DoobSelection` library. Its three small semantics
modules are namespaced replicas of the accepted Selector, Stream, and
StreamExistence; after removing the module/public wrappers and reversing the
namespace rename, their source bodies are byte-identical. They do not replace
or modify the production modules.

`DoobSelection.CoreCompatibility` imports the unchanged production semantics
and proves exact run/select/Produces/InfiniteOutput equivalences.
`DoobSelection.AgafonovTheorem` instantiates the complete measure theorem for
the production selector through that checked adapter. These two files are
optional integration modules; the standalone root `DoobSelection.lean`
imports neither and has no dependency on the Agafonov project.

The ordinary non-module to module staging attempt was superseded. Its scratch
files are not part of the deliverable. No production umbrella conversion is
required by the isolated library. Changing a production root import or Lake
configuration is an integration action, not something performed by this stage.

Run `./verify.sh` to check the isolated dependency chain and the two production
integration modules against the established fixed-pin local workspaces.
Every source check is bounded and serialized; this is not a large Lake build.
The configured standalone project can be fetched and built normally elsewhere,
but an independently fetched cold build was not performed here.

See `docs/source-target.md`, `docs/proof-reconstruction.md`, and
`verification/receipt.md` for the source qualification, proof detail, and
verification record.
