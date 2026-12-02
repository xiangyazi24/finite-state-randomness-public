# Papers and numbered results

This catalogue covers 18 publications and manuscripts, together with the algorithmic thermodynamics framework and supporting references. Each row identifies the Lean declaration and the module containing it. Scope qualifications give the version that can be cited, including any proved extension of an earlier declaration. Open variants are named where the library states them. Counts refer to the result rows described in each section and include proved versions with the scope shown. See [errata](ERRATA.md) for source defects and [proof deviations](DEVIATIONS.md) for alternate arguments.

## Normal numbers, selection and finite automata

### Agafonov (1968)

V. N. Agafonov, *Normal Sequences and Finite Automata*, Soviet Mathematics Doklady 9(2), 324–325 (1968). Translated from Doklady Akademii Nauk SSSR 179(2), 255–256. [English translation](https://xianghuang.org/mypages/notes/files/agafonov.pdf).

| Result | Lean declaration and module |
|---|---|
| Finite-state selection preserves normality when the output is infinite | `agafonov` and `existsUnique_normal_output` in [AgafonovTheorem](../Agafonov/AgafonovTheorem.lean) |
| Full-support Bernoulli extension | `weighted_agafonov` and `existsUnique_weightedNormal_output` in [WeightedAgafonov](../Agafonov/WeightedAgafonov.lean) |

Both catalogue rows have proofs. The weighted theorem concerns a single letter law and assumes full support. Coverage is the selection result and its extensions. See [proof deviations](DEVIATIONS.md#normality-and-selection).

### Schnorr and Stimm (1972)

Claus-Peter Schnorr and H. Stimm, *Endliche Automaten und Zufallsfolgen*, Acta Informatica 1, 345–359 (1972). [DOI](https://doi.org/10.1007/BF00289514).

| Result | Lean declaration and module |
|---|---|
| Fair finite-state betting on normal input gives eventual constant capital or exponential loss | `schnorr_stimm_dichotomy` in [SchnorrStimm](../Agafonov/SchnorrStimm.lean), `uniform_schnorr_stimm_dichotomy` in [PresentationSchnorrStimm](../Agafonov/PresentationSchnorrStimm.lean) |
| Weighted characterization and a fixed rational positive-wager winner on nonnormal input | `weighted_schnorr_stimm_iff` and `exists_rational_weighted_exponential_gain` in [WeightedSchnorrStimm](../Agafonov/WeightedSchnorrStimm.lean) |
| Lemma 4.5, equation (4.7), normality through window and suffix frequencies | `weighted_niven_suffix_equivalence` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean) |
| Limiting state and letter occupation frequencies | `exists_normal_stateLetter_frequencies_inclusive` in [WeightedStateFrequencies](../Agafonov/WeightedStateFrequencies.lean) |

All four catalogue rows have proofs. The fair betting definition permits zero wagers. The source presentation is covered through an adapter. A complete comparison with the historical translation remains outside the formalization. See the [ratio-step correction](ERRATA.md) and [proof deviations](DEVIATIONS.md#normality-and-selection).

### Kamae and Weiss (1975)

Teturo Kamae and Benjamin Weiss, *Normal Numbers and Selection Rules*, Israel Journal of Mathematics 21(2–3), 101–110 (1975). [DOI](https://doi.org/10.1007/BF02760789).

| Result | Lean declaration and module |
|---|---|
| Main theorem, pp. 101–102, proper selection by a rule with finitely many accepting residual classes | `kamae_weiss`, `kamae_weiss_source`, `kamae_weiss_uniform` in [KamaeWeissTheorem](../Agafonov/KamaeWeissTheorem.lean) |

The main theorem has a Lean proof. The properness bound allows unbounded gaps. This snapshot contains the alternative proof of the main theorem. The source-route proofs of Lemmas 1–2 and the three examples are outside this snapshot. See the [tutorial](tutorial-en/kamae-weiss-tutorial-en.md), [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#normality-and-selection).

### Kamae (1973)

Teturo Kamae, *Subsequences of Normal Sequences*, Israel Journal of Mathematics 16(2), 121–149 (1973). [DOI](https://doi.org/10.1007/BF02757864).

| Result | Lean declaration and module |
|---|---|
| Lemma 2.1, splicing with a zero-density boundary | `splice_preserves_stochastic` in [SpliceLemma](../Agafonov/Kamae1973/SpliceLemma.lean) |
| Theorem 1, realization of an ergodic limit law | `ergodic_limit_realized_near` in [ErgodicRealization](../Agafonov/Kamae1973/ErgodicRealization.lean) |
| Theorem 2 and its stochastic realization consequence | `joining_lift_along` in [JoiningRealization](../Agafonov/Kamae1973/JoiningRealization.lean), `joining_lift_along_stochastic` in [JoiningStochasticLift](../Agafonov/Kamae1973/JoiningStochasticLift.lean), `exists_stochastic_realization` in [StochasticRealization](../Agafonov/Kamae1973/StochasticRealization.lean) |
| Lemma 3.1, a correlated joining at positive entropy | `correlatedJoining` in [CorrelatedJoining](../Agafonov/Kamae1973/CorrelatedJoining.lean) |
| Lemma 3.2, disjointness from a Bernoulli law at entropy zero | `zeroEntropy_disjoint` in [ZeroEntropyDisjoint](../Agafonov/Kamae1973/ZeroEntropyDisjoint.lean) |
| Theorem 3, the collective condition implies complete determinism | `collectiveImpliesCD` in [CollectiveImpliesCD](../Agafonov/Kamae1973/CollectiveImpliesCD.lean) |
| Lemma 4.1, preservation of normality | `preservation` in [Preservation](../Agafonov/Kamae1973/Preservation.lean) |
| Lemma 4.2 and (4.24), return-gap profiles and Abramov's formula | `cappedGap_induced_profile_of_growth` in [InducedProfileGrowth](../Agafonov/Kamae1973/InducedProfileGrowth.lean), `abramov_entropyRate_sSup` in [AbramovFinitePartition](../Agafonov/Kamae1973/AbramovFinitePartition.lean). The entropy-zero clause `cappedGap_limit_entropy_zero` in [CappedGapZeroEntropy](../Agafonov/Kamae1973/CappedGapZeroEntropy.lean) is formalized for capped gaps. |
| Lemma 4.3 and (4.9), normal preimages under selection | `surjectivity` in [Surjectivity](../Agafonov/Kamae1973/Surjectivity.lean) |
| (4.1), implication chain | `conditionTwo_of_conditionThree` and `conditionOne_of_conditionTwo` in [ConditionChain](../Agafonov/Kamae1973/ConditionChain.lean) |
| Theorem 4, the four-condition characterization | `theorem4` in [Theorem4](../Agafonov/Kamae1973/Theorem4.lean), `theorem4Compact` in [CompactTheoremFour](../Agafonov/Kamae1973/CompactTheoremFour.lean) |
| Lemmas 5.1–5.2, conjunction and insertion/restriction | `completelyDeterministic_pointwiseAnd` in [SectionFiveAndClosure](../Agafonov/Kamae1973/SectionFiveAndClosure.lean), `writeAlong_restrictAlong` in [SectionFiveIndicatorAlgebra](../Agafonov/Kamae1973/SectionFiveIndicatorAlgebra.lean) |
| Theorems 5–6, composition and selection | `conditionFour_comp_iff` in [SectionFiveComposition](../Agafonov/Kamae1973/SectionFiveComposition.lean), `completelyDeterministic_selection` in [SectionFiveSelection](../Agafonov/Kamae1973/SectionFiveSelection.lean) |
| Corollaries 5–6 and Example 2 | `completelyDeterministic_writeAlong_iff` in [SectionFiveWriteAlongCorollary](../Agafonov/Kamae1973/SectionFiveWriteAlongCorollary.lean), `completelyDeterministic_restrictAlong` in [SectionFiveRestrictionCorollary](../Agafonov/Kamae1973/SectionFiveRestrictionCorollary.lean), `affineFloor_conditionFour` and `nestedAffineFloor_conditionFour` in [SectionFiveAffineComplexity](../Agafonov/Kamae1973/SectionFiveAffineComplexity.lean) and [SectionFiveNestedFloors](../Agafonov/Kamae1973/SectionFiveNestedFloors.lean) |

All 14 catalogue rows have proofs for the stated scope. The compact metric theorem uses continuous finite-window tests for a non-point-mass Borel letter law and strictly increasing selections with linear growth. The induced-process entropy formalization uses finite partitions and their supremum. See [proof deviations](DEVIATIONS.md#normality-and-selection).

### Huang, Lutz, Mayordomo and Stull (2019 manuscript)

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Selection and Agafonov's Theorem*, explanatory manuscript (2019). [Author manuscript](https://xianghuang.org/mypages/notes/files/afgonov.pdf).

The three results and groups of results below have proofs for the stated scope.

- §2.1, Theorem 2.1 (Doob selection). `partialLaw_eq_of_ae_infinite` and `measurePreserving_totalOutput` in [DoobSelection.Theorem](../doob-selection/DoobSelection/Theorem.lean) give equality of the selected Bernoulli law under almost-everywhere infinitude.
- §2.2, Theorem 2.3 (Postnikova's criterion). `postnikova_iff` and `postnikova_suffix_iff` in [PostnikovaCriterion](../Agafonov/PostnikovaCriterion.lean) and [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean).
- §7, normality conventions and almost-sure normality. `weighted_niven_suffix_equivalence` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean) and `ae_normality_all_conventions` in [WeightedNormalAlmostSure](../Agafonov/WeightedNormalAlmostSure.lean). §6 and a full account of the literal quantitative estimates in §7 are outside the formalization. See [proof deviations](DEVIATIONS.md#normality-and-selection).

Supporting sources include Joseph L. Doob, *Note on Probability*, Annals of Mathematics 37(2), 363–367 (1936), for selection. [DOI](https://doi.org/10.2307/1968449). Kai Lai Chung, *Markov Chains with Stationary Transition Probabilities*, 2nd ed., Springer (1967), supplies the finite Markov-chain context for `exists_stationary_cesaro` in [WeightedStationary](../Agafonov/WeightedStationary.lean). Ivan Niven, *Irrational Numbers*, Mathematical Association of America (1956), Theorem 8.13, and Ivan Niven and H. S. Zuckerman, *On the Definition of Normal Numbers*, Pacific Journal of Mathematics 1(1), 103–109 (1951), supply the normality-convention comparison. L. P. Postnikova, *On the Connection between the Concepts of Collectives of Mises–Church and Normal Bernoulli Sequences of Symbols*, Theory of Probability and Its Applications 6(2), 211–213 (1961), supplies the context criterion as reconstructed from the 2019 manuscript. [Niven–Zuckerman](https://msp.org/pjm/1951/1-1/pjm-v1-n1-p10-p.pdf) · [Postnikova](https://doi.org/10.1137/1106028).

## Finite-state dimension, divergence and strong dichotomy

### Dai, Lathrop, Lutz and Mayordomo, *Finite-state dimension*

Jack J. Dai, James I. Lathrop, Jack H. Lutz, and Elvira Mayordomo. “Finite-state dimension.” *Theoretical Computer Science* 310(1–3), 1–33 (2004). [Journal article](https://doi.org/10.1016/S0304-3975(03)00244-5)

There are proofs for 39 of the 40 indexed results, with corrections where indicated. The remaining row is the refuted claim in 6.6. The declarations are in `Agafonov.FSD`.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 3.1 | `prefixKraft_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Discounted capital on finite prefix-free families is bounded by capital at the root. The journal also permits infinite families, whose inequality follows by taking the supremum of finite subsums. |
| 3.2 | `expensiveExtensions_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Count the extensions whose capital exceeds a specified multiple of the mean. |
| 3.3 | `extensionBound_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Bound the maximum capital growth on an extension. |
| 3.4 | `rescaleGale_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | Rescale an s-gale and preserve success when the exponent increases. |
| 3.5 | `lastBitExample_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Compute capital along the input 110 for the last-bit gambler. |
| 3.6 | `oppositeBetsExample_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Compute the one- and two-bit capital values of the opposite-bet accounts. |
| 3.7 | `addAccounts_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Add the capitals of two gamblers using product states and disjoint accounts. |
| 3.8 | `exponentOrder_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Order the successful exponents. Exclusion of exponent zero requires a nonempty class. |
| 3.9 | `dimensionOrder_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Compare gale Hausdorff dimension and finite-state dimension and establish monotonicity. |
| 3.10 | `unionDimension_holds` | [SetDimension](../Agafonov/FSD/SetDimension.lean) | Take the maximum of the dimensions on a binary union. |
| 3.11 | `positiveApproximation_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Approximate one account by strictly positive rational wagers with arbitrary exponential slack. |
| 4.1 | `linearCombination_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | Close finite-state gales under finite nonnegative rational combinations. |
| 4.2 | `finiteRatios_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | A one-account martingale has only finitely many right-child-to-parent ratios at positive parents. |
| 4.3 | `oppositeBetsSeparation_holds` | [AccountSeparation](../Agafonov/FSD/AccountSeparation.lean) | The capital function of Example 3.6 requires more than one account. |
| 4.4 | `sumSeparation_holds` | [AccountSeparation](../Agafonov/FSD/AccountSeparation.lean) | At every nonnegative exponent, two one-account gales can have a sum that requires more than one account. |
| 4.5 | `accountSimulation_holds` | [AccountSimulation](../Agafonov/FSD/AccountSimulation.lean) | One account simulates success at every exponent in the unit interval with positive slack. The block length is clamped to at least one. |
| 4.6 | `oneAccountDimension_holds` | [AccountSimulation](../Agafonov/FSD/AccountSimulation.lean) | Restricting to one account preserves every class dimension. |
| 5.1 | `rationalDimensionLaws_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | Bound relative dimension, order it by inclusion of the rational parts, and compute it on a binary union. |
| 5.2 | `fixedPeriodDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A class with a specified positive eventual period has ordinary and relative dimension zero. |
| 5.3 | `boundedPeriodDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A class with bounded positive eventual periods has ordinary and relative dimension zero. |
| 5.4 | `finiteRationalPartDimension_holds` | [PeriodDimension](../Agafonov/FSD/PeriodDimension.lean) | A finite intersection with the ultimately periodic sequences gives relative dimension zero. |
| 5.5 | `rationalFrequencyDimension_holds` | [FrequencyTheorems](../Agafonov/FSD/FrequencyTheorems.lean) | A class of streams with a prescribed rational limiting one-frequency has ordinary and relative dimension equal to binary entropy. |
| 5.6 | `upperFrequencyDimension_holds` | [FrequencyTheorems](../Agafonov/FSD/FrequencyTheorems.lean) | A class with limsup one-frequency bounded by a real number in [0, 1/2] has both dimensions equal to the binary entropy of that bound. |
| 5.7 | `rationalSequencesDimension_holds` | [FrequencyDimension](../Agafonov/FSD/FrequencyDimension.lean) | The class of all ultimately periodic binary sequences has ordinary and relative dimension one. |
| 6.1 | `normalCapitalDichotomy_holds` | [NormalCapital](../Agafonov/FSD/NormalCapital.lean) | On a normal binary stream, one-account capital is eventually constant or decays exponentially. |
| 6.2 | `rationalDimensionACZero_holds` | [SpectrumTheorems](../Agafonov/FSD/SpectrumTheorems.lean) | Every rational in [0, 1] is realized as the dimension of a logspace-uniform AC⁰ sequence. The proof constructs the sequence and its circuits directly. |
| 6.3 | `normalACZero_holds` | [SpectrumTheorems](../Agafonov/FSD/SpectrumTheorems.lean) | A normal binary sequence exists in logspace-uniform AC⁰. |
| 6.4 | `dilutionSlots_holds` | [DilutionSlots](../Agafonov/FSD/DilutionSlots.lean) | In each block, rational dilution copies the input bits into the specified positions and fills the rest with zeros. |
| 6.5 | `dilutionDimension_holds` | [Dilution](../Agafonov/FSD/Dilution.lean) | Rational dilution multiplies singleton dimension by the dilution rate. |
| 6.6 | `dilutionACZeroStatement` | [StatementsDLLM](../Agafonov/FSD/StatementsDLLM.lean) | Closure of AC⁰ under rational dilution is false. Lean records the printed assertion and a counterexample proposition. The mathematical counterexample uses the MOD3 lower bound. |
| 7.1 | `zeroRunExample_holds` | [CompressionRecords](../Agafonov/FSD/CompressionRecords.lean) | Verify the four-state zero-run compressor and its sample output record. |
| 7.2 | `compressionCharacterization_holds` | [CompressionCharacterization](../Agafonov/FSD/CompressionCharacterization.lean) | Singleton finite-state dimension equals the finite-state compression ratio. |
| 7.3 | `compressorGamblerConstruction_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Construct the single-account block gambler from a compressor. |
| 7.4 | `compressorGamblerPartialBlock_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital after a partial block. |
| 7.5 | `compressorGamblerBlocks_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital at complete block boundaries. |
| 7.6 | `compressorGamblerAligned_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Prove the aligned capital lower bound with the journal penalty, using a count of output records. |
| 7.7 | `compressorGamblerBound_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Extend the capital lower bound to all input words. The displayed journal inequality points in the wrong direction. |
| 7.8 | `gamblerCompressorConstruction_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Construct an information-lossless block compressor from a nonvanishing, unit-capital one-account gambler. |
| 7.9 | `gamblerCompressorAligned_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Bound its output length on complete blocks. |
| 7.10 | `gamblerCompressorBound_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Extend the output-length bound to every input word. |

For 6.2–6.3, logspace uniformity is expressed by a direct-connection language decidable in deterministic logspace. For 6.6, the counterexample, MOD3 lower bound, and dyadic-rate restriction are recorded as `dilutionACZeroCounterexampleStatement`, `modThreeLowerBoundStatement`, and `dyadicDilutionACZeroStatement` in [StatementsDLLM](../Agafonov/FSD/StatementsDLLM.lean). Lean proves 7.6–7.7 using the journal's logarithmic penalty. The state-count-only preprint estimates remain unproved.

Questions 4.7 and 7.11 ask for state complexity bounds beyond the constructions. The introductory Lempel–Ziv parsing results cited from earlier work are outside this coverage. See [Errata](ERRATA.md) and [Proof deviations](DEVIATIONS.md).

### Bourke, Hitchcock and Vinodchandran, *Entropy rates and finite-state dimension*

Chris Bourke, John M. Hitchcock, and N. V. Vinodchandran. “Entropy rates and finite-state dimension.” *Theoretical Computer Science* 349(3), 392–406 (2005). [Journal article](https://doi.org/10.1016/j.tcs.2005.09.040)

There are proofs for 15 of the 32 indexed results. The other 17 appear as open propositions in `Agafonov.FSD.BHV`.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 2.1 | `prefixInvariance_holds` | [BHVPrefixInvariance](../Agafonov/FSD/BHVPrefixInvariance.lean) | Ordinary and strong singleton dimensions are invariant under adding or removing finite prefixes. |
| 2.2 | `entropyAbscissaStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Language entropy is the convergence threshold of a weighted sum. The statement uses the nonnegative threshold convention. |
| 3.1 | `boxDimensionCover_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Upper box dimension equals the entropy obtained from all-prefix covers by arbitrary languages. |
| 3.2 | `regularPrefixEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Taking the prefix closure of a regular language preserves its entropy. |
| 3.3 | `regularCoverageEquivalenceStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Infinitely-often, eventual and all-prefix regular coverage yield the same entropy. |
| 3.4 | `boxLeRegularEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Upper box dimension is bounded by regular entropy. |
| 3.5 | `strongDimensionLeRegularEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Strong finite-state dimension is bounded by regular entropy. |
| 4.1 | `genericAvoidsNowhereDense_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Finite-state genericity is equivalent to avoiding every finite-state nowhere-dense set. |
| 4.2 | `prefixCountEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** An exponential lower bound on extendible prefixes gives a lower bound on the entropy of a regular language. |
| 4.3 | `regularEntropyNowhereDenseStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Regular entropy below one is equivalent to finite-state nowhere density. |
| 4.4 | `genericRegularEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** A singleton has regular entropy one exactly when it is finite-state generic. |
| 4.5 | `classGenericRegularEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** A class containing a finite-state generic sequence has regular entropy one. |
| 4.6 | `saturatedRegularEntropyStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** A singleton has regular entropy one exactly when every finite word occurs in the sequence. |
| 5.1 | `dimensionCompression_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the infimum of lower compression ratios. |
| 5.2 | `strongDimensionZivLempel_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the Ziv–Lempel ratio with pointwise compressor optimization at each prefix. |
| 5.3 | `zivLempelBlockEntropy_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | The Ziv–Lempel ratio equals the aligned upper block-entropy rate. |
| 5.4 | `strongDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the aligned upper block-entropy rate. |
| 5.5 | `classDimensionCompression_holds` | [BHVClassCompression](../Agafonov/FSD/BHVClassCompression.lean) | Ordinary and strong class dimensions equal the infima of worst-case lower and upper compression ratios, respectively. Each compressor serves the whole class. |
| 5.6 | `uniformBlockCompressor_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | For each positive block length, one lossless compressor attains both entropy-rate bounds on every sequence, with overhead at most two divided by the block length. |
| 5.7 | `compressorBlockEntropyBound_holds` | [BHVCompressorEntropy](../Agafonov/FSD/BHVCompressorEntropy.lean) | Lower and upper compression ratios bound the corresponding aligned block-entropy rates up to a vanishing term for each fixed compressor. |
| 5.8 | `blockEntropyMultiples_holds` | [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean) | Lower and upper block-entropy rates decrease along positive integer multiples of the block length. The finite proof groups aligned blocks on the same prefix. |
| 5.9 | `classDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary and strong class dimensions equal the infima over block lengths of the corresponding worst-case aligned block-entropy rates. |
| 5.10 | `dimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the aligned lower block-entropy rate. |
| 6.1 | `normalDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | A binary sequence is normal exactly when its ordinary finite-state dimension is one. |
| 6.2 | `periodicClassDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | The class of all ultimately periodic binary sequences has ordinary finite-state dimension one. |
| 6.3 | `regularClassDimensionStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** The class of characteristic sequences of regular languages has ordinary finite-state dimension one. |
| 6.4 | `regularEntropyFactorBoundStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** The entropy of factors bounds the singleton regular entropy. |
| 6.5 | `subexponentialFactorsDimensionStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Subexponential factor complexity forces ordinary dimension and regular entropy zero. |
| 6.6 | `automaticFactorBoundStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Automatic sequences have at most linear factor complexity and hence zero factor entropy. |
| 6.7 | `regularSequenceDimensionStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Each regular characteristic sequence has ordinary dimension and regular entropy zero. |
| 6.8 | `pureMorphicFactorBoundStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** The corrected statement gives quadratic factor complexity for the sequence generated by an expanding prolongable binary morphism. |
| 6.9 | `morphicDimensionStatement` | [StatementsBHV](../Agafonov/FSD/StatementsBHV.lean) | **Open.** Ordinary dimension and regular entropy vanish for the morphic sequences defined using the generated fixed point and a binary letterwise coding. |

The log-loss comparison `logLossDimension_holds` identifies ordinary dimension with Dai, Lathrop, Lutz and Mayordomo's gale dimension for arbitrary binary sequence classes. For singleton sequences, `uniformStrongDimension_holds` identifies strong log-loss dimension with rational-wager strong gale dimension under the uniform binary law. Both are in [BHVLogLossTransport](../Agafonov/FSD/BHVLogLossTransport.lean). The finite aligned grouping lemma behind 5.8 is `blockEntropyGrouping_holds` in [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean).

The open items include the nonnegative entropy threshold (2.2), the regular-language cover and genericity results (3.2–3.5 and 4.2–4.6), and the applications to regular, automatic and morphic sequences (6.3–6.9). The cover results need the regular prefix-closure and entropy comparisons. The factor-complexity applications still need proofs of the automatic and generated-morphic factor bounds and their transfer to regular entropy. See [Errata](ERRATA.md) and [Proof deviations](DEVIATIONS.md).

### Huang, Lutz, Mayordomo and Stull (2021)

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Asymptotic Divergences and Strong Dichotomy*, IEEE Transactions on Information Theory 67(10), 6296–6305 (2021). [DOI](https://doi.org/10.1109/TIT.2021.3085425).

| Result | Lean declaration and module |
|---|---|
| II.1(1)–(2) and II.2(1)–(2), zero upper divergence and normality on supported inputs | `ADSD_normalAt_iff_upperBlockDivergence_eq_zero_of_supported` in [ADSDDivergenceAtLength](../Agafonov/ADSDDivergenceAtLength.lean), `ADSD_isWeightedNormal_iff_upperDivergence_eq_zero_of_supported` in [ADSDSupportedDivergenceZero](../Agafonov/ADSDSupportedDivergenceZero.lean) |
| II.1(3)–(4) and II.2(3)–(4), comparison with other normal streams | `ADSD_relativeComparator_iff_normalAt` and `ADSD_relativeComparator_iff_weightedNormal` in [ADSDRelativeComparatorIff](../Agafonov/ADSDRelativeComparatorIff.lean), `ADSD_relative_universal_zero_iff_supported_normal_at` and `ADSD_relative_universal_zero_iff_supported_normal` in [ADSDSupportedComparator](../Agafonov/ADSDSupportedComparator.lean) |
| III.1(1), exponential wins from upper divergence | `ADSDSourceGamma_upperWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| III.1(2), corrected risk dichotomies | `corrected_positive_risk_dichotomy` in [PositiveRiskDichotomy](../Agafonov/PositiveRiskDichotomy.lean), `reset_risk_dichotomy` in [ResetRiskDichotomy](../Agafonov/ResetRiskDichotomy.lean) |
| IV.1, dimension baseline with support and alternative infimum conventions | `ADSD_finiteState_dimension_chain_supported` in [ADSDSupportedDimensionBaseline](../Agafonov/ADSDSupportedDimensionBaseline.lean), `finiteStateCappedDimension_chain` in [ADSDCappedDimension](../Agafonov/ADSDCappedDimension.lean), `extendedFiniteStateDimension_chain` in [ADSDExtendedDimensionChain](../Agafonov/ADSDExtendedDimensionChain.lean) |
| Lemma V.1, lower divergence and infinitely-often exponential gain | `ADSDSourceGamma_lowerWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| V.2, dimension bound for a positive denominator | `ADSD_entropyDimension_of_positive_denominator` in [ADSDPositiveGammaDimension](../Agafonov/ADSDPositiveGammaDimension.lean) |
| Equations (19), (25), (32), (34), (35) | `blockLawGambler_capital_lower_bound` in [BlockLawGamblerPrefactor](../Agafonov/BlockLawGamblerPrefactor.lean), `ADSD_lowerDivergence_selection_eventually` in [ADSDLowerDivergenceSelection](../Agafonov/ADSDLowerDivergenceSelection.lean), `ADSD_sameIndex_blockLaw_gale_exponential` in [ADSDSameIndexGaleCriterion](../Agafonov/ADSDSameIndexGaleCriterion.lean), `ADSD_eqThirtyFive_fraction_le` in [ADSDEq35Fraction](../Agafonov/ADSDEq35Fraction.lean) |

All eight catalogue rows have proofs for the corrected scope shown. The literal unrestricted loss and entropy bounds are false, and the baseline at zero letter weights needs a convention. See [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#finite-state-dimension).

## Normal numbers in the sense of Wall

### Wall (1949)

Donald Dines Wall, *Normal Numbers*, Ph.D. thesis, University of California, Berkeley (1949). [Berkeley thesis catalogue](https://math.berkeley.edu/publications?order=field_openberkeley_pubs_type&page=17&pubtype=All).

| Result | Lean declaration and module |
|---|---|
| §1, uniform distribution and canonical radix digits | `wallUD_iff_intervalUD`, `wallDigit_eq_floor_difference`, and `wallWord_iff_cylinder` in [WallRealBridges](../Agafonov/Wall1949/WallRealBridges.lean) |
| Theorem 1, Class II and digit normality | `wallClassII_iff_isNormal` in [WallClassTwo](../Agafonov/Wall1949/WallClassTwo.lean) |
| Theorem 2, shifted simple normality and Class III | `wallClassIII_iff_shifted_classI` in [WallClassThree](../Agafonov/Wall1949/WallClassThree.lean) |
| Theorem 3, full measure for Class V over a countable base family | `wallClassV_ae` in [WallClassFiveMetric](../Agafonov/Wall1949/WallClassFiveMetric.lean) |
| Theorem 4 and two corollaries, interval and residue prescription and emptiness of Class VI | `wall_positive_prescribed_intervals_infinite` and `wall_classVI_empty` in [WallPrescribedIntervals](../Agafonov/Wall1949/WallPrescribedIntervals.lean), `wall_floor_residue_prescription_infinite` in [WallFloorResidues](../Agafonov/Wall1949/WallFloorResidues.lean) |
| Theorem 5 and its corollary, division in Class II | `wallClassII_div` and `wallClassII_div_two_pow` in [WallClassTwoDivision](../Agafonov/Wall1949/WallClassTwoDivision.lean) |
| Theorem 6, division in Class III | `wallClassIII_div` in [WallClassThreeDivision](../Agafonov/Wall1949/WallClassThreeDivision.lean) |
| Corollaries 2–3, floor-residue tests and Class IV closure | `wallClassIII_iff_floorResidueFrequency`, `wallClassIV_iff_floorResidueFrequency`, and `wallClassIV_rat_affine` in [WallFloorResidueCriterion](../Agafonov/Wall1949/WallFloorResidueCriterion.lean) |
| Theorem 7, extracting digits at regularly spaced positions | `wallTheoremSeven` in [WallTheoremSeven](../Agafonov/Wall1949/WallTheoremSeven.lean) |
| Theorem 8, density along powers | `wallDensePowers` in [WallDensePowers](../Agafonov/Wall1949/WallDensePowers.lean) |
| Theorem 9 and §5, greedy residue permutation and concatenation | `wallGreedy_theoremNine` in [WallGreedyCycle](../Agafonov/Wall1949/WallGreedyCycle.lean), `wallConcatStream_classII` in [WallDeBruijnGrowth](../Agafonov/Wall1949/WallDeBruijnGrowth.lean) |
| Class V integer translation | `wall_classV_add_integer_of_asymptotically_integral` in [WallTranslationMetric](../Agafonov/Wall1949/WallTranslationMetric.lean), `classV_integer_translation_counterexample` in [WallOVAddCounterexample](../Agafonov/Wall1949/WallOVAddCounterexample.lean) |
| Theorem 9 corollary and §5 lexicographic extremality | `wallGreedy_last` in [WallGreedyCycle](../Agafonov/Wall1949/WallGreedyCycle.lean), `wallGreedy_lexGreatest` and `wallGreedy_complement_lexLeast` in [WallGreedyLexGreatest](../Agafonov/Wall1949/WallGreedyLexGreatest.lean) |
| Weyl criterion and van der Corput bound | `wallUD_iff_weyl` in [WallFourierConverse](../Agafonov/Wall1949/WallFourierConverse.lean), `wall_vanDerCorput_limit` in [WallVanDerCorput](../Agafonov/Wall1949/WallVanDerCorput.lean) |

All 14 catalogue rows have proofs for the scope shown, including Theorems 1–9. The historical reciprocal question and the suggested use of even-index bias to separate Classes II and III remain outside this formalization. See [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#wall).

## Normality by automata and random matrix products

### Bienvenu, Cifuentes and Gimbert (2026)

Laurent Bienvenu, Santiago Cifuentes, and Hugo Gimbert, *Characterizing Normality via Automata and Random Matrix Products*, arXiv:2604.12457v1 (2026). [Preprint](https://arxiv.org/abs/2604.12457v1).

The catalogue gives 39 result rows with proofs and five rows for definitions. Theorem 7 gives exponential convergence of the mass of superfair matrix products along normal inputs. Theorem 8 transfers this to expected capital for probabilistic betting automata. Corollary 9 characterizes normality by the absence of unbounded expected capital. Theorem 36 has an exact decision procedure under the stated algebraic input and strong-connectivity hypotheses. The EXPSPACE bound, the cited computability and almost-sure success results in Theorems 2–4, and the first illustrative example are outside the formalization. Theorem 5 is the early statement of Corollary 9. See [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#random-matrix-products).

| Result | Lean declaration and module |
|---|---|
| Claim 1 | `caseOne_claimOne_finiteWord_of_universalRisk` in [CaseOneClaimOne](../Agafonov/MatrixNormality/CaseOneClaimOne.lean) |
| Claim 2 | `caseOne_claimTwo_concentration` in [CaseOneClaimTwo](../Agafonov/MatrixNormality/CaseOneClaimTwo.lean) |
| Claim 3 | `caseOne_claimThree` in [CaseOneConclusion](../Agafonov/MatrixNormality/CaseOneConclusion.lean) |
| Claim 4 | `caseOne_all_rows_of_basis` in [CaseOneEndpoint](../Agafonov/MatrixNormality/CaseOneEndpoint.lean) |
| Claim 5 | `caseTwo_claimFive_rate` in [CaseTwoClaimFiveRate](../Agafonov/MatrixNormality/CaseTwoClaimFiveRate.lean) |
| Claim 6 | `caseTwo_claimSix_eventual` in [CaseTwoConclusion](../Agafonov/MatrixNormality/CaseTwoConclusion.lean) |
| Claim 7 | `caseTwo_claimNine_probability_of_basis` in [CaseTwoClaimFive](../Agafonov/MatrixNormality/CaseTwoClaimFive.lean) |
| Claim 8 | `caseTwo_claimEight_basisToAll` in [CaseTwoPackedWindows](../Agafonov/MatrixNormality/CaseTwoPackedWindows.lean) |
| Claim 9 | `caseTwo_claimNine_of_basis` in [CaseTwoPackedWindows](../Agafonov/MatrixNormality/CaseTwoPackedWindows.lean) |
| Claim 10 | `claimTen_liveContraction` in [ComponentLiveInduction](../Agafonov/MatrixNormality/ComponentLiveInduction.lean) |
| Theorem 5 and Corollary 9 | `probabilisticBettingAutomata_iff_normal_univ` in [PBATransport](../Agafonov/MatrixNormality/PBATransport.lean) |
| Definition 6 | `FairRows` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `SuperfairRows` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean) |
| Definition 10 | `HilbertDist` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Definition 18 | `wordRisk` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Definition 19 | `riskCompensator` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Definition 31 | `rowLive` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean) |
| Equation (12) | `wordSupermartingale_maximal` in [UniformWordConcentration](../Agafonov/MatrixNormality/UniformWordConcentration.lean) |
| Lemma 11 | `hilbert_lone_le` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Lemma 12 | `hilbert_vecMul_nonexpansive` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Lemma 17 | `logCapital_supermartingale` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Lemma 20 | `compensatedCapital_supermartingale` in [WordRiskCompensation](../Agafonov/MatrixNormality/WordRiskCompensation.lean) |
| Lemma 21 | `finiteMarkov_occupation_ae` in [FiniteMarkovOccupation](../Agafonov/FiniteMarkovOccupation.lean) |
| Lemma 23 | `Selector.exists_closed_word_of_finite` in [SupportAutomaton](../Agafonov/MatrixNormality/SupportAutomaton.lean) |
| Lemma 24 | `riskCont_risk_continuity` in [RiskContinuity](../Agafonov/MatrixNormality/RiskContinuity.lean) |
| Lemma 25 | `lemma25_bottom_component_witness` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean) |
| Lemma 35 | `positiveEigenrowPolynomialFormula_exists_unique` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean), `positiveEigenrowSystem_spectral_bound` in [T36PolynomialConditions](../Agafonov/MatrixNormality/T36PolynomialConditions.lean) |
| Proposition 16 | `propositionSixteen_absorbing` in [ExtendedWordConcentration](../Agafonov/MatrixNormality/ExtendedWordConcentration.lean) |
| Proposition 22 | `futureBlock_occupation_ae` in [FutureBlockOccupation](../Agafonov/MatrixNormality/FutureBlockOccupation.lean) |
| Proposition 26 | `pseudoMixes_contraction` in [ProjectiveMixing](../Agafonov/MatrixNormality/ProjectiveMixing.lean) |
| Proposition 27 | `pseudoMixes_geometric_convergence` in [ProjectiveConvergence](../Agafonov/MatrixNormality/ProjectiveConvergence.lean) |
| Proposition 28 | `caseZero_eventually_zero` in [SupportAutomaton](../Agafonov/MatrixNormality/SupportAutomaton.lean) |
| Proposition 29 | `caseOne_conclusion` in [CaseOneConclusion](../Agafonov/MatrixNormality/CaseOneConclusion.lean) |
| Proposition 30 | `caseTwo_claimNine_conclusion` in [CaseTwoConclusion](../Agafonov/MatrixNormality/CaseTwoConclusion.lean), `caseTwo_positive_limit_of_nonextinct` in [CaseTwoPositiveLimit](../Agafonov/MatrixNormality/CaseTwoPositiveLimit.lean) |
| Proposition 32 | `rowLive_homogeneous` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `rowLive_subadditive` in [StableCapitalGeometry](../Agafonov/MatrixNormality/StableCapitalGeometry.lean), `rowLive_letter_increment` in [StableCapitalGrowth](../Agafonov/MatrixNormality/StableCapitalGrowth.lean) |
| Proposition 33 | `stronglyConnected_liveContraction` in [StronglyConnectedCapital](../Agafonov/MatrixNormality/StronglyConnectedCapital.lean) |
| Proposition 34 | `fairRows_of_star_stableRow` in [StarNonfairExclusion](../Agafonov/MatrixNormality/StarNonfairExclusion.lean) |
| Theorem 1 | `finiteStateMartingale_normality_iff` in [FiniteStateMartingaleNormality](../Agafonov/MatrixNormality/FiniteStateMartingaleNormality.lean) |
| Theorem 7 | `normalMatrix_mass_exponential_convergence` in [NormalMatrixConvergence](../Agafonov/MatrixNormality/NormalMatrixConvergence.lean) |
| Theorem 8 | `pba_expectedCapital_exponential_convergence` in [ProbabilisticCapitalConvergence](../Agafonov/MatrixNormality/ProbabilisticCapitalConvergence.lean) |
| Theorem 13 | `positive_rectangular_contraction` in [HilbertProjectiveMetric](../Agafonov/MatrixNormality/HilbertProjectiveMetric.lean) |
| Theorem 14 | `wordSupermartingale_maximal_allHorizons` in [WordSupermartingaleMaximal](../Agafonov/MatrixNormality/WordSupermartingaleMaximal.lean) |
| Theorem 15 | `wordSupermartingale_azuma` in [UniformWordConcentration](../Agafonov/MatrixNormality/UniformWordConcentration.lean) |
| Theorem 36 | `t36ExactFlags_correct` in [T36StationaryExact](../Agafonov/MatrixNormality/T36StationaryExact.lean) |
| Figure 2 examples | `t36CaseZeroExample_caseZero` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean), `t36Example_simultaneousCases` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean) |

## Multi-head finite-state dimension and algorithmic thermodynamics

### Huang, Li, Lutz and Lutz (2026)

Xiang Huang, Xiaoyuan Li, Jack H. Lutz, and Neil Lutz, *Multi-Head Finite-State Dimension*, arXiv:2509.22912v2 (2026). [Preprint](https://arxiv.org/abs/2509.22912v2).

| Result | Lean declaration and module |
|---|---|
| Definition 3.1 and Observation 3.2, machine and rational speeds | `MultiheadGambler` in [MultiheadGambler](../Agafonov/MultiheadGambler.lean), `trailingHeadSpeed` in [MultiheadPositionalSpeed](../Agafonov/MultiheadPositionalSpeed.lean) |
| Definitions 4.1–4.7, capital, gales, success and dimensions | [MultiheadGales](../Agafonov/MultiheadGales.lean), [MultiheadPredimension](../Agafonov/MultiheadPredimension.lean), including `dimH_one_eq_finiteStateDimension` and `DimH_one_eq_finiteStateStrongDimension` |
| Definitions 5.2–5.3, prime schedule and transform | `Schedule` in [MultiheadRepairedMachine](../Agafonov/MultiheadRepairedMachine.lean), `transformSubset` and `transformSubset_zero` in [MultiheadSequenceMap](../Agafonov/MultiheadSequenceMap.lean) |
| Lemma 5.4, repaired phase/parity witness and quantitative upper bounds | `repairedStream_upper` and `hierarchyStream_upper` in [MultiheadHierarchyUpper](../Agafonov/MultiheadHierarchyUpper.lean) |
| Lemmas 5.5 and 5.8, finite geometry and block bounds used in the replacement proof | `boundedMissingDirection` in [MultiheadHierarchyDirectionAssembly](../Agafonov/MultiheadHierarchyDirectionAssembly.lean), `backwardPartitionBound` in [MultiheadHierarchyChaining](../Agafonov/MultiheadHierarchyChaining.lean) |
| Theorem 5.1, simultaneous strict hierarchy for both dimensions | `multihead_hierarchy_theorem` in [MultiheadHierarchyTheorem](../Agafonov/MultiheadHierarchyTheorem.lean) |
| Theorem 6.1, quantitative finite-union instability | `multihead_instability_theorem` and `multihead_union_instability` in [MultiheadInstability](../Agafonov/MultiheadInstability.lean). For each $h\ge2$, two binary streams built from one source each have ordinary and strong $h$-head dimension at most $1-1/p_{h+1}$, where $p_{h+1}$ is the $(h+1)$st prime. Their two-element union has both dimensions equal to one. |
| Theorem 7.1, one combined machine with a shifted success exponent | `union_success_shift` in [MultiheadUnionSuccess](../Agafonov/MultiheadUnionSuccess.lean) |
| Corollary 7.2, both dimensions are stable under finite unions after taking the infimum over head counts | `dimMH_union` and `DimMH_union` in [MultiheadUnionPredimension](../Agafonov/MultiheadUnionPredimension.lean) |

The six result rows below the definitions have proofs for the scope shown. Theorems 5.1 and 6.1 give existential witnesses. The statements for every Martin-Löf random source and the prefix-complexity arguments of Lemmas 5.6–5.7 and Appendix B are outside the formalization. See [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#multi-head-dimension).

### Algorithmic thermodynamics framework

The framework covers a collection of manuscript and research-note results. The numbers below identify topics within the framework. The table distinguishes a proof of the whole proposition from a statement that may have partial supporting results. See [errata](ERRATA.md) and [proof deviations](DEVIATIONS.md#algorithmic-thermodynamics).

#### 1. Storage and the half-barrier

| Proposition and module | Proof in this snapshot |
|---|---|
| `laplaceSuperblockStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | `laplaceSuperblock` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) |
| `alignedEntropyDimensionStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | `alignedEntropyDimension` in [AlignedEntropyDimension](../Agafonov/Algthermo/AlignedEntropyDimension.lean) |
| `finiteWordEntropyStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `halfBarrierStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `wordwiseComparisonStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `boundedInclusionStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `rationalOptimalityStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `compressorEntropyStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `normalMirrorStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `strongNormalMirrorStatement` in [PushdownEntropy](../Agafonov/Algthermo/PushdownEntropy.lean) | Statement only |
| `pushdownSelectionStatement` in [PushdownSelection](../Agafonov/Algthermo/PushdownSelection.lean) | Statement only |
| `counterSelectionStatement` in [PushdownSelection](../Agafonov/Algthermo/PushdownSelection.lean) | `counterSelection` in [CounterSelection](../Agafonov/Algthermo/CounterSelection.lean) |
| `contextFreeSelectionStatement` in [PushdownSelection](../Agafonov/Algthermo/PushdownSelection.lean) | Statement only |
| `linearTimeStatement` in [PushdownSlices](../Agafonov/Algthermo/PushdownSlices.lean) | Statement only |
| `sliceCountStatement` in [PushdownSlices](../Agafonov/Algthermo/PushdownSlices.lean) | `sliceCount` in [PushdownSlices](../Agafonov/Algthermo/PushdownSlices.lean) |
| `equalityCostStatement` in [PushdownSlices](../Agafonov/Algthermo/PushdownSlices.lean) | Statement only |
| `counterDimensionStatement` in [StorageAlternatives](../Agafonov/Algthermo/StorageAlternatives.lean) | `counterDimension` in [CounterDimension](../Agafonov/Algthermo/CounterDimension.lean) |
| `twoCounterPredictionStatement` in [StorageAlternatives](../Agafonov/Algthermo/StorageAlternatives.lean) | Statement only |
| `queueTwoStackStatement` in [StorageAlternatives](../Agafonov/Algthermo/StorageAlternatives.lean) | Statement only |
| `finiteTurnStatement` in [StorageAlternatives](../Agafonov/Algthermo/StorageAlternatives.lean) | `finiteTurn` in [FiniteTurnPreservation](../Agafonov/Algthermo/FiniteTurnPreservation.lean) |
| `visibleOptimalityStatement` in [StorageAlternatives](../Agafonov/Algthermo/StorageAlternatives.lean) | Statement only |

#### 2. Pressure, equilibrium and dimension

| Proposition and module | Proof in this snapshot |
|---|---|
| `MatrixPressureTransitionsStatement` in [AutomatonEnergy](../Agafonov/Algthermo/AutomatonEnergy.lean) | Statement only |
| `TropicalPressureTransitionsStatement` in [AutomatonEnergy](../Agafonov/Algthermo/AutomatonEnergy.lean) | Statement only |
| `PinningPressureStatement` in [CounterPinning](../Agafonov/Algthermo/CounterPinning.lean) | `pinningPressure` in [CounterPinningPressure](../Agafonov/Algthermo/CounterPinningPressure.lean) |
| `PinningEquilibriumStatement` in [CounterPinning](../Agafonov/Algthermo/CounterPinning.lean) | Statement only |
| `EnergyPressureStatement` in [EnergyPressure](../Agafonov/Algthermo/EnergyPressure.lean) | `energyPressure` in [PressureLimits](../Agafonov/Algthermo/PressureLimits.lean) |
| `EmpiricalDimensionStatement` in [EnergyPressure](../Agafonov/Algthermo/EnergyPressure.lean) | `empiricalDimension` in [EnergyPressure](../Agafonov/Algthermo/EnergyPressure.lean) |
| `EquilibriumDimensionStatement` in [EnergyPressure](../Agafonov/Algthermo/EnergyPressure.lean) | `equilibriumDimension` in [EquilibriumDimension](../Agafonov/Algthermo/EquilibriumDimension.lean) |
| `FiniteStateDimensionJumpStatement` in [EquilibriumSpectrum](../Agafonov/Algthermo/EquilibriumSpectrum.lean) | `finiteStateDimensionJump` in [AutomatonDimensionJump](../Agafonov/Algthermo/AutomatonDimensionJump.lean) |
| `WallMicrocanonicalStatement` in [HardWallDimension](../Agafonov/Algthermo/HardWallDimension.lean) | `wallMicrocanonical` in [WallMicrocanonical](../Agafonov/Algthermo/WallMicrocanonical.lean) |
| `PartitionProductStatement` in [PartitionConcatenation](../Agafonov/Algthermo/PartitionConcatenation.lean) | `partitionProduct` in [PartitionConcatenation](../Agafonov/Algthermo/PartitionConcatenation.lean) |
| `ChannelVarianceCriterionStatement` in [ReturnChannels](../Agafonov/Algthermo/ReturnChannels.lean) | Statement only |

#### 3. Affine tests and oblivious gambling

| Proposition and module | Proof in this snapshot |
|---|---|
| `AffineOrderStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `affineOrder` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) |
| `OneSlopeStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `oneSlope` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) |
| `ConditionalPredictionStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `conditionalPrediction` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) |
| `AffineGamblingStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `affineGambling` in [AffineTestGambling](../Agafonov/Algthermo/AffineTestGambling.lean) |
| `AllHeadGamblingStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `allHeadGambling` in [AllHeadGambling](../Agafonov/Algthermo/AllHeadGambling.lean) |
| `AffineHierarchyStatement` in [AffineNormality](../Agafonov/Algthermo/AffineNormality.lean) | `affineHierarchy` in [AffineHierarchy](../Agafonov/Algthermo/AffineHierarchy.lean) |

#### 4. Adaptive two-head gamblers

| Proposition and module | Proof in this snapshot |
|---|---|
| `OneHeadDimensionStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `oneHeadDimension` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) |
| `AdaptiveGamblingStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `adaptiveGambling` in [AdaptiveGambling](../Agafonov/Algthermo/AdaptiveGambling.lean) |
| `TrailerSpeedStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `trailerSpeed` in [AdaptiveTrailerSpeed](../Agafonov/Algthermo/AdaptiveTrailerSpeed.lean) |
| `StateRecurrenceStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `stateRecurrence` in [AdaptiveStateDensity](../Agafonov/Algthermo/AdaptiveStateDensity.lean) |

#### 5. Adaptive three-head gamblers

| Proposition and module | Proof in this snapshot |
|---|---|
| `StateBalanceStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `stateBalance` in [AdaptiveStateBalance](../Agafonov/Algthermo/AdaptiveStateBalance.lean) |
| `MonotoneTrackingStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | `monotoneTracking` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) |
| `ThreeHeadSeparationStatement` in [AdaptiveRecurrence](../Agafonov/Algthermo/AdaptiveRecurrence.lean) | Statement only |

#### 6. Infinite-order affine selection

| Proposition and module | Proof in this snapshot |
|---|---|
| `AffineEntropyStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `TruncatedEntropyStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `PastRefinementStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | `pastRefinement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) |
| `EntropicBiasStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `NormalOutputStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `InfiniteOrderSelectionStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `DeterministicPastStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | `deterministicPast` in [DeterministicPast](../Agafonov/Algthermo/DeterministicPast.lean) |
| `InfiniteOrderSqueezeStatement` in [SelectionOrder](../Agafonov/Algthermo/SelectionOrder.lean) | Statement only |

#### 7. Finite-order affine selection

| Proposition and module | Proof in this snapshot |
|---|---|
| `FiniteOrderSelectionStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | Statement only |
| `FiniteOrthogonalityStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | `finiteOrthogonality` in [FiniteOrthogonality](../Agafonov/Algthermo/FiniteOrthogonality.lean) |
| `ProgressionRanksStatement` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) | `progressionRanks` in [AffineSelection](../Agafonov/Algthermo/AffineSelection.lean) |
| `NullKernelSelectionStatement` in [SelectionOrder](../Agafonov/Algthermo/SelectionOrder.lean) | Statement only |
| `OrderSeparationStatement` in [SelectionOrder](../Agafonov/Algthermo/SelectionOrder.lean) | Statement only |
| `MixedSelectionStatement` in [SelectionOrder](../Agafonov/Algthermo/SelectionOrder.lean) | Statement only |
| `MultiplicativeSelectionStatement` in [SelectionOrder](../Agafonov/Algthermo/SelectionOrder.lean) | Statement only |

#### 8. Selection by observed prefixes

| Proposition and module | Proof in this snapshot |
|---|---|
| `FiniteContinuationStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `finiteContinuation` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) |
| `LanguageSelectionStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `languageSelection` in [LanguageSelectionDimension](../Agafonov/Algthermo/LanguageSelectionDimension.lean) |
| `ClockedLanguageSelectionStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `clockedLanguageSelection` in [ClockedLanguageNormality](../Agafonov/Algthermo/ClockedLanguageNormality.lean) |
| `OperationalBehaviorStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `operationalBehavior` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) |
| `ObservationRepresentationStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `observationRepresentation` in [ObservationRepresentation](../Agafonov/Algthermo/ObservationRepresentation.lean) |
| `QuotaSelectionStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `quotaSelection` in [QuotaSelectionPreservation](../Agafonov/Algthermo/QuotaSelectionPreservation.lean) |
| `DiscrepancyDensityStatement` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) | `discrepancyDensity` in [ObservationSelection](../Agafonov/Algthermo/ObservationSelection.lean) |
| `FlaggedSelectionStatement` in [SelectedHeadCount](../Agafonov/Algthermo/SelectedHeadCount.lean) | Statement only |
| `DiscrepancySelectionStatement` in [SelectedHeadCount](../Agafonov/Algthermo/SelectedHeadCount.lean) | `discrepancySelection` in [DiscrepancySelection](../Agafonov/Algthermo/DiscrepancySelection.lean) |
| `HeadProductSharpnessStatement` in [SelectedHeadCount](../Agafonov/Algthermo/SelectedHeadCount.lean) | Statement only |
| `SelectorCycleStatement` in [SelectorCycles](../Agafonov/Algthermo/SelectorCycles.lean) | Statement only |
| `SemanticSelectionStatement` in [SelectorCycles](../Agafonov/Algthermo/SelectorCycles.lean) | Statement only |
| `SelectionWitnessStatement` in [SelectorCycles](../Agafonov/Algthermo/SelectorCycles.lean) | Statement only |

#### 9. Blind movement and feedback

| Proposition and module | Proof in this snapshot |
|---|---|
| `FeedbackPositionStatement` in [BlindFeedback](../Agafonov/Algthermo/BlindFeedback.lean) | `feedbackPosition` in [BlindFeedback](../Agafonov/Algthermo/BlindFeedback.lean) |
| `ToggleGuardStatement` in [BlindFeedback](../Agafonov/Algthermo/BlindFeedback.lean) | `toggleGuardHoldsPosition` in [BlindFeedback](../Agafonov/Algthermo/BlindFeedback.lean) |
| `BlindSeparatorStatement` in [BlindFeedback](../Agafonov/Algthermo/BlindFeedback.lean) | Statement only |

#### 10. Gibbs likelihood convergence

| Proposition and module | Proof in this snapshot |
|---|---|
| `GibbsCylinderProductStatement` in [GibbsCylinderProducts](../Agafonov/Algthermo/GibbsCylinderProducts.lean) | `gibbsCylinderProduct` in [GibbsCylinderProducts](../Agafonov/Algthermo/GibbsCylinderProducts.lean) |
| `GibbsLikelihoodConvergenceStatement` in [GibbsLikelihood](../Agafonov/Algthermo/GibbsLikelihood.lean) | Statement only |
| `GenericSuppressionStatement` in [GibbsLikelihood](../Agafonov/Algthermo/GibbsLikelihood.lean) | Statement only |
| `ParityLikelihoodSharpnessStatement` in [ParityPhase](../Agafonov/Algthermo/ParityPhase.lean) | Statement only |

There are 40 proved statements and 40 statements without a proof of the full proposition in this table.

## Multi-head automata: language hierarchies and data independence

### Yao and Rivest (1978)

Andrew C. Yao and Ronald L. Rivest. “k + 1 Heads Are Better than k.” *Journal of the ACM* 25(2), 337–340, 1978. [DOI](https://doi.org/10.1145/322063.322076)

All four numbered theorems and the hierarchy consequence have proofs. The automata are one-way. Upper bounds use machines without head-coincidence sensing, as in the paper. The lower bounds also exclude machines with sensing. The modules below are in [`Agafonov/YaoRivest/`](../Agafonov/YaoRivest).

| Paper item | Lean theorem and module | Checked result |
|---|---|---|
| Theorem 1 | `headCountStatement_holds`, `Theorem1.lean` | For positive $k$ and $b$, the language of $b$ reversed-order pairs of fields is recognized with $k$ heads exactly when $b \le \binom{k}{2}$. A DFA suffices. |
| Hierarchy consequence of Theorem 1 | `headHierarchyStatement_holds`, `Theorem1.lean` | For each positive $k$, a $(k+1)$-head DFA recognizes a language outside the $k$-head NFA class. |
| Theorem 2 | `yrTheorem2Statement_holds`, `ConsequenceTwo.lean` | For each positive $k$, the paper's $M_k$ is recognized by a two-head NFA and excluded from the $k$-head DFA class. |
| Theorem 3 | `yrTheorem3Statement_holds`, `ConsequenceThree.lean` | A single language is recognized by a three-head NFA and excluded from every positive deterministic head count. |
| Theorem 4 | `yrTheorem4Statement_holds`, `ConsequenceThree.lean` | A four-letter language is recognized by a two-head NFA and excluded from every positive deterministic head count. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

### Ďuriš, Královič and Pardubská (2020)

Pavol Ďuriš, Rastislav Královič, and Dana Pardubská. “Tight hierarchy of data-independent multi-head automata.” *Journal of Computer and System Sciences* 114, 126–136, 2020. [DOI](https://doi.org/10.1016/j.jcss.2020.06.005)

Of 17 numbered theorem, corollary, claim and lemma rows, 15 have a Lean proof for at least the stated scope, including cited results proved elsewhere in the library. The two other cited results are covered through the stronger hierarchy. Defined-time trajectories compare live prefixes and padded trajectories keep each endpoint after stopping. Unqualified modules in the table are in [`Agafonov/MultiheadLanguage/`](../Agafonov/MultiheadLanguage).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Definition 1 | `TwoWayMachine`, `TwoWay.lean`; `Machine`, `Model.lean` | The paper uses two markers and blocked-final acceptance. The one-way model starts at the first data cell and has an explicit accepting halt. The two-marker embedding `oneWayToTwoWay_language` in `TwoWay.lean` shifts positions by one and adds a common initial advance. Right-only machines can represent a virtual left marker by a state bit per head. |
| Definition 2 | `OneWayPrefixIndependent`, `DataIndependent`, `DataIndependent.lean`; `TwoWayPrefixIndependent`, `TwoWayDataIndependent`, `TwoWay.lean`; `definedTimeIndependence_holds`, `DefinedTimeStatements.lean` | **Different object** for the padded predicates. The defined-time predicates compare all real prefixes of equal-length inputs, including rejecting runs and nondeterministic branches. The two-marker schedule characterization is proved at defined times. A machine that halts on a and advances on b distinguishes the conventions. |
| Definition 3 | `SigmaK`, `track`, `DefinitionFive.lean` | **Exact.** The track projection takes the indicated coordinate cell by cell over the tuple alphabet. |
| Definition 4 | `scaleWord`, `DefinitionFive.lean` | **Exact** for positive input length. Differences of successive floors give the prescribed cumulative copy counts. |
| Definition 5 | `langK`, `DefinitionFive.lean` | **Exact.** For $K>2$ the three-letter tracks use the two designated lengths $1+\binom{K-2}{2}$ and $1+\binom{K-1}{2}$, with unconstrained remaining cells. Start positions are shifted to zero-based indexing. |
| Definition 6 | `corollaryElevenStatement`, `Corollary11Statement.lean` | Acceptance and rejection on the two parts of a promise, expressed in the proposition used for Corollary 11. |
| Theorem 1 (cited) | `headHierarchyStatement_holds`, [`YaoRivest/Theorem1.lean`](../Agafonov/YaoRivest/Theorem1.lean); `yrTheorem4Statement_holds`, [`YaoRivest/ConsequenceThree.lean`](../Agafonov/YaoRivest/ConsequenceThree.lean) | **Stronger.** A nonsensing $(k+1)$-head DFA excludes even sensing $k$-head NFAs. A single four-letter witness needs only two nonsensing nondeterministic heads and excludes every positive deterministic head count, including sensing machines. |
| Theorem 2 (cited) | `holzerDeterministicTheoremSeventeen_holds`, [TrajectoryComparisons](../Agafonov/Holzer/TrajectoryComparisons.lean); `Holzer.Alg.unaryHierarchySupplier`, [UnaryAlgFinDone](../Agafonov/Holzer/UnaryAlgFinDone.lean) | **Weaker.** The unary witness proves the deterministic half. The nondeterministic half is **open** in `HolzerTheoremSeventeenStatement` because the diagonal excludes deterministic tables only. |
| Theorem 3 (cited) | `HolzerLemmaThreeStatement_holds`, `HolzerCorollaryFourStatement_holds`, [SubsetSimulation](../Agafonov/Holzer/SubsetSimulation.lean) | **Stronger.** At every positive head count, the one-way and two-way equalities hold separately at defined times, with padding, and with synchronization. The contracts also cover nonuniform machines. |
| Corollary 4 (cited) | `holzerCorollaryEighteen`, [`Holzer/UnaryAlgFinDone.lean`](../Agafonov/Holzer/UnaryAlgFinDone.lean) | **Stronger.** Strict deterministic two-way inclusions hold on every finite nonempty alphabet at defined times and with padding. The witness excludes ordinary deterministic machines with the smaller head count. |
| Theorem 5 (cited) | — | The stronger Theorem 7 subsumes this hierarchy. |
| Theorem 6 (cited) | — | The stronger Theorem 7 subsumes this hierarchy. The cited head-count expression needs the floor in the errata. |
| Theorem 7 | `theorem7`, `Theorem7.lean` | **Stronger.** For each positive $k$ the padded nonsensing $(k+1)$-head DFA witness excludes even sensing $k$-head NFAs. This yields noncontainment in both trajectory readings. The witness is binary $a^n b^n$ for $k=1$, and $L_{k+1}$ otherwise. |
| Theorem 8 | `theorem8`, `Theorem8Done.lean` | **Stronger.** The exact $L_K$ for $K>2$ is recognized by a nonsensing one-way $K$-head DFA with a padded schedule, which also gives a defined-time schedule. |
| Theorem 9 | `theorem9`, `Theorem9.lean` | **Stronger.** The exact tracked language excludes all $(K-1)$-head one-way NFAs, including those with sensing. The exclusion concerns the whole recognized language. |
| Theorem 10 (restated) | `headCountStatement_holds`, [`YaoRivest/Theorem1.lean`](../Agafonov/YaoRivest/Theorem1.lean) | **Stronger.** The threshold is inclusive at $\binom{k}{2}$. The split fields may be empty or unequal in length. A nonsensing DFA suffices, and the lower bound excludes sensing NFAs. |
| Corollary 11 | `corollaryElevenStatement_holds`, `CorollaryEleven.lean` | **Stronger.** The polynomially padded promise lower bound excludes sensing NFAs. Only positive block lengths matter. A common polynomial bounds any fixed tuple of padding functions, and behavior off the promise is unrestricted. |
| Theorem 12 | `theorem12`, `Theorem12MotionCompiler.lean` | **Weaker.** A padded one-way DFA is simulated by a padded two-way DFA with exactly three heads, both without sensing. The simulator also has a common terminal time for each input length. `definedTimeThreeHeadSimulationStatement` in `DefinedTimeStatements.lean` is **open**. A canonical constant-letter run can stop before another run at the same length under defined-time agreement. |
| Claim 13 | `twelveUnitCounter_correct`, `Theorem12Counters.lean` | **Stronger.** One head stores the radix-$(n+2)$ low digit and finite control holds a bounded high digit, sign, operation and zero flag. For fixed nonnegative $a,b$ the bound can cover $0$ through $an+b$ at every length. Increment and decrement require that the requested value be represented. |
| Claim 14 | `twelveCopyMachine_correct`, `Theorem12Counters.lean` | **Exact.** Up to relabeling, preserve the source coordinate, copy it to the second head, and reset the third to the left end. Lean position zero corresponds to position one in print. |
| Lemma 15 | `twelveCertificateStatement_holds`, `Theorem12Certificates.lean` | **Different object.** The theorem gives finitely many guarded affine descriptions, covering short transient and periodic phases. `positivePhaseSlopeStatement` in `DefinedTimeStatements.lean` records the false printed condition. A constant final phase can have zero complete factorial blocks for arbitrarily large lengths. |
| Lemma 16 | `twelveAffineEmitterStatement_holds`, `Theorem12EmitterCounter.lean`; `twelve_phase_probe_call`, `Theorem12SimulatorPhases.lean`; `phaseCoordinateAdvance_holds`, `DefinedTimeStatements.lean` | **Different object.** The probe executes a supplied affine displacement. The certified-coordinate version advances by the one-based starting coordinate using a valid descriptor and enough tape. `rawPhaseCoordinateAdvanceStatement` in `DefinedTimeStatements.lean` is **open** for reconstruction from previous residual and period moves alone, even with the tape-room condition explicit. |
| Theorem 17 | `theorem17`, `Theorem17.lean`; `definedTimeOneWaySeparation_holds`, `DefinedTimeStatements.lean` | **Weaker** for the original padded theorem alone. The companion proves the lower bound at defined times by extending the position schedule at unrealized times. A two-head nonsensing DFA recognizes the corrected witness of nonempty equal binary runs with a positive blank separator. Both lower bounds permit sensing. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

### Holzer (2002)

Markus Holzer. “Multi-head finite automata: data-independent versus data-dependent computations.” *Theoretical Computer Science* 286(1), 97–116, 2002. [DOI](https://doi.org/10.1016/S0304-3975(01)00237-7)

All 27 result rows have a proof for the scope shown, counting the two clauses of Theorem 5 separately. Definition 1 also has a proved schedule characterization. Uniform machines reuse a transition table until blocking in a final state to accept. Nonuniform machines have a polynomial-length instruction list on each input length and must finish the list in a final state. Advice is a raw polynomial-length binary prefix depending on the unadvised length. The formalization distinguishes three conventions for data independence. Defined-time agreement compares actual positions at times reached by both runs. Padded agreement holds their positions fixed after stopping. Synchronized trajectories also require a common finite termination time at each input length. The uniform circuit class is logspace-uniform NC¹. The modules listed below are in [`Agafonov/Holzer/`](../Agafonov/Holzer).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Definition 1 | `holzerDefinitionOne_holds`, `DefinitionOne.lean` | **Stronger.** `HolzerP` gives the paper's position function on live prefixes. A separate characterization handles padded runs. |
| Lemma 2 | `HolzerLemmaTwoStatement_holds`, `LemmaTwo.lean` | **Stronger.** Positions and moves agree at jointly defined times across every branch and same-length input. Padding also gives a unique tuple at every length and time. |
| Lemma 3 | `HolzerLemmaThreeStatement_holds`, `SubsetSimulation.lean` | **Stronger.** Same-head determinization preserves the language, the selected trajectory convention and any one-way restriction, for uniform and nonuniform machines. |
| Corollary 4 | `HolzerCorollaryFourStatement_holds`, `SubsetSimulation.lean` | **Stronger.** The equalities apply separately in all three conventions and preserve a one-way restriction. The two-way defined-time instances are the printed ones. |
| Theorem 5(1) | `HolzerTheoremFiveRegularStatement_holds`, `OneHead.lean` | **Stronger.** The uniform one-head classes equal the regular languages, including ordinary NFAs and the data-independent classes in all three modes. |
| Theorem 5(2) | `HolzerTheoremFiveTwoStatement_holds`, `ComplexityTheorems.lean` | **Stronger.** The nonuniform class equals NC¹ at each positive head count, for both determinism choices and all three trajectory conventions. |
| Theorem 6 | `holzerTheoremSix_holds`, `HeadReverseHalf.lean` | **Exact.** Both directions identify L and NL with the respective ordinary two-way classes, with some positive head count and fixed finite control for each language. |
| Lemma 7 | `holzerLemmaSeven_holds`, `UniformIndexedArithmetic.lean` | **Different object.** Two-head membership and completeness hold for fixed binary layered accessibility encodings under logspace-indexed projections. `HolzerLogtimeLemmaSevenStatement` in `LogtimeAccessibility.lean` is **open** for Buss's deterministic log-time reductions. The symbol indices have a logspace bound. |
| Theorem 8 | `holzerTheoremEight_holds`, `holzerUniformNC_eq_cwStream`, `UniformTheoremEight.lean` | **Weaker.** Logspace-uniform NC¹ equals the padded and the synchronized unions. `HolzerDefinedTimeTheoremEightStatement` in `TrajectoryComparisons.lean` is **open**. A unary reference run can stop before another run with the same input length. |
| Corollary 9 | `holzerCorollaryNine_holds`, `UniformTheoremEight.lean` | **Weaker.** Both iff statements are unconditional for the corresponding one-way two-head source classes and the padded or synchronized target union. Their types impose no reduction class. `HolzerDefinedTimeCorollaryNineStatement` in `TrajectoryComparisons.lean` is **open** pending the uniform defined-time comparison. |
| Theorem 10 | `HolzerTheoremTenStatement_holds`, `CollapseConverse.lean`; `HolzerTheoremFiveTwoStatement_holds`, `ComplexityTheorems.lean` | **Stronger.** Positive nonuniform head counts collapse to one head. The NC¹ equality holds in all three conventions and for both determinism choices. The program depends on the input length. |
| Corollary 11 | `HolzerCorollaryElevenStatement_holds`, `CollapseConverse.lean` | **Weaker.** The bounded-width equivalence holds for adjacent-layer programs, even at each fixed positive head count. `HolzerDagWidthCorollaryElevenStatement` in `ArbitraryDagWidth.lean` is **open**. The general DAG distance levels may have edges that skip or stay within a level, and unrolling can increase width. |
| Lemma 12 | `HolzerLemmaTwelveStatement_holds`, `LemmaTwelveEquality.lean` | **Weaker.** The exact head count, $O(n^k)$ width and polynomial depth agree for adjacent-layer programs, with a nondeterministic analogue. `HolzerDagWidthLemmaTwelveStatement` in `ArbitraryDagWidth.lean` is **open** for arbitrary DAG levels at the same exponent. A width-preserving normalization or another construction is needed. |
| Theorem 13 | `holzerAdviceTheoremThirteen_holds`, `ProgramComparisons.lean`; `HolzerTheoremThirteenStatement_holds`, `ComplexityTheorems.lean` | **Different object** in the earlier theorem, which uses polynomial-size DAG programs. The advice theorem proves both printed nonuniform head unions using actual polynomial prefix advice. |
| Lemma 14 | `HolzerLemmaFourteenStatement_holds`, `ComplexityTheorems.lean` | **Different object.** One-head nonuniform membership is proved for a binary adjacency-matrix encoding. `HolzerSharedAccessibilityLemmaFourteenStatement` in `LogtimeAccessibility.lean` is **open** for the common layered encoding used in Lemma 7. A one-head program for that encoding is missing. |
| Corollary 15 | `holzerAdviceCorollaryFifteen_holds`, `ProgramComparisons.lean`; `HolzerCorollaryFifteenStatement_holds`, `ComplexityTheorems.lean` | **Different object** in the branching-program version, which also uses a nondeterministic data-independent target in the second equivalence. The advice theorem proves both printed equivalences with literal polynomial advice and a deterministic target. |
| Corollary 16 | `holzerAdviceCorollarySixteen_holds`, `ProgramComparisons.lean`; `HolzerCorollarySixteenStatement_holds`, `ComplexityCorollaries.lean`; `holzerCorollarySixteen_iii_implies_i`, `ComplexitySixteenIII.lean` | **Different object** in the branching-program contract, which also assumes matrix-accessibility membership in the last implication. The companion discharges that premise. The advice theorem states the unconditional equivalence of all three conditions with literal L/poly and NL/poly. |
| Theorem 17 | `holzerDeterministicTheoremSeventeen_holds`, `TrajectoryComparisons.lean`; `Holzer.Alg.unaryHierarchySupplier`, `UnaryAlgFinDone.lean` | **Weaker.** The deterministic inclusions are strict over every finite nonempty alphabet via unary diagonalization. The nondeterministic half is **open** in `HolzerTheoremSeventeenStatement` because the diagonal excludes deterministic tables only. |
| Corollary 18 | `holzerCorollaryEighteen`, `UnaryAlgFinDone.lean` | **Stronger.** The deterministic two-way data-independent hierarchy is strict at defined times and with padding over every finite nonempty alphabet. |
| Theorem 19 | `holzerTheoremNineteen_holds`, `TheoremNineteenFinal.lean` | **Weaker.** Equality at some $k\ge2$ implies logspace-uniform NC¹ = L for the padded or synchronized classes. `HolzerDefinedTimeTheoremNineteenStatement` in `TrajectoryComparisons.lean` is **open** because a collapse for the defined-time classes does not supply either premise. |
| Lemma 20 | `HolzerLemmaTwentyStatement_holds`, `PackingTheorems.lean` | **Exact.** The image has $(n+2)^k$ tuple symbols, least-significant coordinate first, and invalid packed words are rejected. The equivalence holds for both determinism choices. |
| Lemma 21 | `HolzerLemmaTwentyOneStatement_holds`, `PackingTheorems.lean` | **Exact.** The same packing gives the printed implication from $k\ell+1$ to $\ell+1$ heads, for both determinism choices. |
| Theorem 22 | `HolzerTheoremTwentyTwoStatement_holds`, `PackingTheorems.lean` | **Weaker.** The level-equality premise applies over every finite nonempty alphabet, including the tuple alphabet. `HolzerBinaryTheoremTwentyTwoStatement` in `ArbitraryDagWidth.lean` is **open** with a binary-only premise. Fixed-head alphabet transfer is missing. |
| Corollary 23 | `HolzerCorollaryTwentyThreeStatement_holds`, `PackingTheorems.lean` | **Weaker.** Propagates the all-alphabet premise at dyadic multiples and uses head monotonicity above the given level. `HolzerBinaryCorollaryTwentyThreeStatement` in `ArbitraryDagWidth.lean` is **open** with a binary-only premise. |
| Theorem 24 | `HolzerTheoremTwentyFourStatement_holds`, `AdviceTheoremTwentyFour.lean` | **Exact.** The two-head advice classes equal L/poly and NL/poly. Theorem 6 and the prefix advice definition identify these with the printed unions. |
| Corollary 25 | `holzerCorollaryTwentyFive_holds`, `AdviceClosure.lean` | **Exact.** L/poly = NL/poly iff the unadvised two-head one-way NFA class is contained in the two-way two-head DFA class with advice. The iff has no reduction-class premise. |
| Theorem 26 | `holzerTheoremTwentySix_holds`, `AdviceTheoremTwentySix.lean`; `holzerDefinedTimeTheoremTwentySix_holds`, `DefinedTimeAdvice.lean` | **Weaker** for the padded and synchronized theorem alone. The companion proves both equalities for defined-time advice as well. In all three conventions, the union equals its five-head level and nonuniform NC¹. |
| Corollary 27 | `holzerCorollaryTwentySeven_holds`, `UniformFinal.lean`; `holzerDefinedTimeCorollaryTwentySeven_holds`, `DefinedTimeAdvice.lean` | **Weaker** for the padded and synchronized theorem alone. The companion proves both iff statements with the defined-time five-head advice target. The one-way two-head source classes are unadvised. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

### Petersen (1998)

Holger Petersen. “The head hierarchy for oblivious finite automata with polynomial advice collapses.” In *Mathematical Foundations of Computer Science 1998*, Lecture Notes in Computer Science 1450, 296–304, Springer, 1998. [DOI](https://doi.org/10.1007/BFb0055779)

Theorem 1 and Corollary 1 have dedicated proofs. Proposition 1 follows from the two Holzer results listed below. Petersen's definition of obliviousness requires all runs at a given length to terminate together. The collapse and its corollary are checked for this synchronized convention and also for padded trajectories. The modules below are in [`Agafonov/Holzer/`](../Agafonov/Holzer).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Lemma 1 | — | The paper's computation of a power in a position counter is outside the route used for Theorem 1. |
| Theorem 1 | `petersenTheoremOne_holds`, `PetersenCorollaryOne.lean` | The union of oblivious head classes with polynomial advice collapses to five heads, via Holzer's Theorem 26. |
| Corollary 1 | `petersenCorollaryOne_holds`, `PetersenCorollaryOne.lean` | L/poly equals the oblivious advice union iff the ordinary two-head DFA advice class equals the oblivious five-head advice class. |
| Theorem 2 and Corollary 2 | — | The nondeterministic bounded-counter characterization and its associated advised class equivalence are outside the formalization. |
| Proposition 1 | `holzerCorollaryTwentyFive_holds`, `AdviceClosure.lean`; `HolzerTheoremTwentyFourStatement_holds`, `AdviceTheoremTwentyFour.lean` | Holzer's checked equivalent uses an unadvised one-way source. Petersen gives that source polynomial advice. The printed implication from the advised inclusion follows using empty advice and Holzer's Corollary 25. The reverse follows from Theorem 24 and the containment of the advised one-way NFA class in the advised two-way NFA class. The advised-source iff has no separate declaration. |
| Theorem 3 | — | The one-head advised pushdown characterization of P/poly is outside the formalization. |
| Lemma 2 and Theorems 4–6 | — | The oblivious counter and stack simulations for machines without advice are outside the formalization. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

## Finite-state independence and normality by transducers

### Becher, Carton and Heiber (2018)

Verónica Becher, Olivier Carton, and Pablo Ariel Heiber. “Finite-State Independence.” *Theory of Computing Systems* 62(7), 1555–1572, 2018. The table uses the numbering of the arXiv preprint. [DOI](https://doi.org/10.1007/s00224-017-9821-6), [arXiv v2](https://arxiv.org/abs/1611.03921v2)

Ten of 16 numbered results have proofs. Unless otherwise linked, the modules are in [`Agafonov/Becher/`](../Agafonov/Becher). The compression and measure results use a common alphabet of size at least two. Some existential witnesses are explicitly binary.

| Preprint item | Lean declaration and module | Coverage |
|---|---|---|
| Definition 2.1 | `blockCount`, `IsNormal`, [`Agafonov/Target.lean`](../Agafonov/Target.lean) | Sliding occurrence counts and normality. Windows that cross the right edge of a prefix give a bounded difference from the paper’s contained count. |
| Definition 3.1 | `Transducer`, `Compressor`, `rho`, `rhoCond`, `Transducer.lean` | One-to-one compression and conditional compression ratios. |
| Proposition 3.2 | `conditional_zero`, `Bch32OracleCode.lean` | A stream produced by a transducer from its oracle has conditional ratio zero given that oracle. |
| Proposition 3.3 | `frequency_defect`, `Bch33ConditionalCode.lean` | Distinct limiting frequencies of two paired symbols with the same oracle symbol imply conditional ratio strictly below one. |
| Definition 3.4 | `FSIndependent`, `Transducer.lean` | Both conditional ratios equal their positive plain ratios. |
| Theorem 4.1 | `join_normal`, `Bch41JoinNormal.lean` | Interleaving two independent normal streams gives a normal stream. |
| Proposition 4.2 | `proposition_four_two`, `Bch42Proposition.lean` | A normal oracle and conditional ratio one imply a normal join. |
| Theorem 4.3 | `normal_join_not_independent`, `Bch43JoinWitness.lean` | Two explicitly binary normal streams can have a normal join and fail independence. |
| Theorem 4.4 | `exists_normal_even_self_similar`, `EvenSelfSimilarNormal.lean` | Existence of a normal binary stream that equals its even subsequence. The proof assigns independent fair bits to odd indices and uses their values at all indices with the same odd part. |
| Lemma 4.5 and Corollaries 4.6–4.7 | — | The perfect-word construction is outside the formalization. |
| Lemma 4.8 | — | The literal sum over occurrence counts requires a correction. The formalized existence proof dispenses with this estimate. |
| Lemmas 4.9–4.10 | — | The ordinary and aligned bounded-domination criteria used in the perfect-word proof are outside the formalization. |
| Theorem 5.1 | `independentPairs`, `Bch5Theorems.lean` | Finite-state independent pairs have full product Bernoulli measure. |
| Lemma 5.2 | `oracle_block_bound_of_maximal`, `Bch53OracleRate.lean` | Block form: each aligned occurrence of a nonempty word of maximal forward cardinality in an accepted oracle prefix is charged to a distinct primary read. |
| Lemma 5.3 | `oracle_use_rate`, `Bch53OracleRate.lean` | For a fixed transducer and normal oracle, the bound on oracle reads relative to primary reads is uniform in the primary stream and all sufficiently long accepting prefixes. The theorem chooses its constants after fixing the oracle. |
| Theorem 5.4 | `oracleDoesNotHelp`, `Bch5Theorems.lean` | For each fixed normal oracle, the primary streams for which the oracle strictly improves compression form a null set. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

### Becher and Heiber (2013)

Verónica Becher and Pablo Ariel Heiber. “Normal numbers and finite automata.” *Theoretical Computer Science* 477, 109–116, 2013. [DOI](https://doi.org/10.1016/j.tcs.2013.01.019)

All five named or numbered results have proofs. The development works with infinite streams over a finite alphabet of size at least two. This is the digit-stream form of the characterization. Modules are in [`Agafonov/Becher/`](../Agafonov/Becher).

| Paper item | Lean declaration and module | Checked result |
|---|---|---|
| Characterization Theorem | `normalIncompressibleStatement_holds`, `nonnormalCompressibleStatement_holds`, `A2Plain.lean`; `normal_iff_incompressible`, `Bch41JoinNormal.lean` | Normality is equivalent to incompressibility by finite-state compressors. The lossless finite-record and productive stream compression ratios agree by `plainRatioCompatibilityStatement_holds` in `A2Plain.lean`. |
| Lemma 1 | `alphabetPowerStatement_holds`, `A2Compilers.lean` | Grouping letters into blocks of fixed positive length preserves the compression ratio with the appropriate alphabet units. |
| Lemma 2 | `restrictedSelectorDensityStatement_holds`, `A2SelectionProof.lean` | A selector with $k$ states and no cycle consisting entirely of nonselecting states selects at least a $1/k$ lower density on every input. |
| Lemma 3 | `twoOutputRatioStatement_holds`, `A2Compilers.lean` | Allowing two output tapes leaves the infimal compression ratio unchanged. |
| Agafonov's Theorem | `agafonovViaCompressionStatement_holds`, `selectorNormalCharacterizationStatement_holds`, `A2SelectionProof.lean` | A finite-state selector of a normal input has normal output when the output is infinite. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).

### Álvarez, Becher and Carton (2019)

Nicolás Álvarez, Verónica Becher, and Olivier Carton. “Finite-state independence and normal sequences.” *Journal of Computer and System Sciences* 103, 1–17, 2019. [DOI](https://doi.org/10.1016/j.jcss.2019.02.001)

All 16 result rows, including the algorithm, have a proof for the scope shown. The main equivalence uses normal streams over one common alphabet of size at least two. A complete copying driver has a next transition for every symbol on its selected tape. It can emit indefinitely without reading both tapes indefinitely, whereas an accepted shuffler output requires infinite reads on both tapes. The probability estimates listed below are for total copying emissions. Modules are in [`Agafonov/Becher/`](../Agafonov/Becher).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `theoremOneStatement_holds`, `A3TheoremOneHolds.lean` | **Weaker.** The common-alphabet theorem for two normal streams characterizes independence by accepted oblivious selection in both directions, fairness of every complete driver, and normality of shuffles. It also characterizes independence by normality of total copying outputs. `mixedAlphabetCharacterizationStatement` in `A3AlphabetStatements.lean` is **open** pending heterogeneous compressor and path-law proofs. |
| Theorem 2 | `theoremTwoStatement_holds`, `A3TheoremTwoHolds.lean`; `computableIndependentPair_holds`, `A3AlphabetStatements.lean` | **Weaker.** Computes a specific independent normal pair for each alphabet of size at least two, and gives the corresponding existential computability theorem. The literal `nonemptyAlphabetIndependentPairStatement` is false at one letter because the only stream has plain ratio zero. |
| Definition 3 | `containedCount`, `alignedCount`, `A3Serial.lean`; `alignedNormalStatement_holds`, `A3Weights.lean` | Contained and aligned occurrence counts and a checked equivalence of aligned and sliding normality. |
| Definitions 4–5 | `rho`, `rhoCond`, `FSIndependent`, `Transducer.lean`; `commonSerialRatioStatement_holds`, `A3SerialRecode.lean`; `serialRhoCond`, `TypedIndependent`, `A3Serial.lean` | The serial and mask ratios agree on a common alphabet. The distinct-alphabet formulation measures compression in the primary alphabet's logarithmic units. |
| Lemma 6 | `lineWeightStatement_holds`, `positiveAlphabetLineWeight_holds`, `A3Line.lean` | **Weaker** for the original contract alone, which assumes alphabet sizes at least two. The companion proves the componentwise formula, with weight zero at the fresh initial state, for all nonempty alphabets. |
| Lemma 7 | `balancedClosedClassStatement_holds`, `A3Balance.lean` | **Weaker.** Edge-fair runs of complete drivers over alphabets of size at least two enter a closed strongly connected component and are state-fair. `partialEdgeFairRecurrenceStatement` in `A3AlphabetStatements.lean` is **open**. The partial-table argument needs frequency sums over enabled edges along an infinite defined run. |
| Proposition 8 | `stateEdgeFairStatement_holds`, `positiveAlphabetStateEdgeFair_holds`, `A3LineFair.lean` | **Weaker** for the original alphabet restriction alone. The companion proves the universal equivalence of state and edge fairness for complete drivers over all nonempty alphabets, without a normality premise. |
| Lemma 9 | `lookaheadConnectivityStatement_holds`, `A3Lookahead.lean`; `not_unrestrictedLookaheadConnectivity`, `A3AlphabetStatements.lean` | **Weaker.** With complete strongly connected drivers, positive buffer lengths and alphabets of size at least two, both tapes being active gives strong connectivity. Otherwise the inactive buffer indexes closed components. The Lean counterexample refutes the unrestricted printed claim. |
| Lemma 10 | `lookaheadWeightStatement_holds`, `A3LookaheadWeight.lean` | **Different object** in the one-active case. The printed product denominator holds when both tapes are active. For componentwise weights with one inactive tape, only the active buffer factor appears. The printed reading recorded by `unrestrictedLookaheadWeightStatement` in `A3AlphabetStatements.lean` fails because the product weights give a mixture across components. |
| Definitions 11–12 | `IsSelector`, `IsObliviousSelector`, `IsShuffler`, `A3Serial.lean` | Selector, oblivious selector, and shuffler predicates. |
| Lemma 13 | `finiteInverseTraceStatement_holds`, `A3Weights.lean`; `inverseTrace_unique`, `A3Statements.lean`; `not_partialShufflerInverseTrace`, `A3AlphabetStatements.lean` | **Weaker.** Complete tables give exactly one trace from each starting state for every finite output word. Partial tables give at most one. The Lean counterexample refutes existence on partial shufflers. |
| Proposition 14 | `propositionFourteenStatement_holds`, `A3PropositionFourteen.lean` | **Weaker.** Infinite oblivious selection from the second normal stream preserves independence from the first on a common alphabet of size at least two. `mixedAlphabetSelectionStatement` in `A3AlphabetStatements.lean` is **open** pending the typed independence transport. |
| Definition 15 | `goodEvent`, `goodSet`, `A3Construction.lean` | Finite-prefix frequency tests for emissions of complete copying drivers. |
| Lemma 16 | `fixedPatternConcentrationStatement_holds`, `A3Concentration.lean` | **Stronger.** For each fixed nonempty pattern the additive tails include the endpoints of the strict good test. The proof gives the printed bound and a sharper one without the factor $a^{2r-2}$, with the printed floor and tolerance range. |
| Proposition 17 | `singleMachineGoodMassStatement_holds`, `A3Emission.lean` | **Different object.** The constants and strict inequality apply to total copying emissions. The reading `acceptedShufflerGoodMassStatement` in `A3AnalyticConstruction.lean` is false because the accepted-output event can be empty. |
| Proposition 18 | `finiteGoodMassStatement_holds`, `A3Thresholds.lean` | **Different object.** The strict joint mass bound holds for the first $t$ total drivers in the enumeration, using the sharper fixed-pattern bound to remove the factor left by the printed multiplication. `acceptedShufflerFiniteGoodMassStatement` in `A3AnalyticConstruction.lean` fails for a list containing a shuffler with empty accepting domain. |
| Proposition 19 | `analyticThresholdStatement_holds`, `A3Thresholds.lean` | **Weaker.** With floored pattern lengths and $n\ge a^{96}$, both concentration inequalities hold and give the printed mass bound. `leastAnalyticThresholdStatement` in `A3AnalyticConstruction.lean` is **open**. At binary $n=8$ the lower threshold holds and the upper tolerance requirement of the proof fails. |
| Definition 20 | `analyticIntersection`, `allRationalGood`, `A3Construction.lean` | The analytic intersection starts at stage one, with all pairs allowed at stage zero. The implemented sequence uses rational tests. |
| Lemma 21 | `goodHorizonNormal_holds`, `A3PropositionFourteen.lean` | **Stronger.** Good total emissions along increasing horizons with bounded consecutive ratio, diverging driver and pattern cutoffs, and vanishing tolerance give both normal marginals, independence and normality of every total emission. The geometric horizons fit these hypotheses without a mass estimate at the initial horizon. |
| Algorithm 5.22 | `greedyConstructionStatement_holds`, `A3TheoremTwoHolds.lean`; `ComputedDigitsStatement_holds`, `A3Computable.lean` | **Different object.** The executable construction uses exact rational tests, an explicit large initial horizon and the least maximizing child. `analyticGreedyConstructionStatement` in `A3AnalyticConstruction.lean` is **open**. The printed mass induction and exact real comparison need validation. |
| Proposition 23 | `propositionTwentyThreeStatement_holds`, `A3TheoremTwo.lean` | **Different object.** The double-exponential estimate bounds `exhaustiveChargedWork` for $n$ total output letters with any fixed polynomial inspection charge. `analyticGreedyCostStatement` in `A3AnalyticConstruction.lean` is **open** for the printed recurrence and actual tape-step cost. |

See [Errata](ERRATA.md) and [Proof Deviations](DEVIATIONS.md).
