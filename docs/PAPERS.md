# Papers and numbered results

The tables give the Lean declarations and modules for numbered results. Each scope note states the hypotheses or conventions used in Lean. See [Errata](ERRATA.md) for source corrections and [Proof deviations](DEVIATIONS.md) for alternative arguments.

## Normal numbers, selection and finite automata

### Agafonov (1968)

V. N. Agafonov, *Normal Sequences and Finite Automata*, Soviet Mathematics Doklady 9(2), 324–325 (1968). Translated from Doklady Akademii Nauk SSSR 179(2), 255–256. [English translation](https://xianghuang.org/mypages/notes/files/agafonov.pdf).

| Result | Lean declaration and module |
|---|---|
| Finite-state selection preserves normality when the output is infinite | `agafonov` and `existsUnique_normal_output` in [AgafonovTheorem](../Agafonov/AgafonovTheorem.lean) |
| Full-support Bernoulli extension | `weighted_agafonov` and `existsUnique_weightedNormal_output` in [WeightedAgafonov](../Agafonov/WeightedAgafonov.lean) |

The weighted theorem uses a full-support Bernoulli law on a finite alphabet. [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Schnorr and Stimm (1972)

Claus-Peter Schnorr and H. Stimm, *Endliche Automaten und Zufallsfolgen*, Acta Informatica 1, 345–359 (1972). [DOI](https://doi.org/10.1007/BF00289514).

| Result | Lean declaration and module |
|---|---|
| Fair finite-state betting on normal input gives eventual constant capital or exponential loss | `schnorr_stimm_dichotomy` in [SchnorrStimm](../Agafonov/SchnorrStimm.lean), `uniform_schnorr_stimm_dichotomy` in [PresentationSchnorrStimm](../Agafonov/PresentationSchnorrStimm.lean) |
| Weighted characterization and a fixed rational positive-wager winner on nonnormal input | `weighted_schnorr_stimm_iff` and `exists_rational_weighted_exponential_gain` in [WeightedSchnorrStimm](../Agafonov/WeightedSchnorrStimm.lean) |
| Lemma 4.5, equation (4.7), normality through window and suffix frequencies | `weighted_niven_suffix_equivalence` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean) |
| Limiting state and letter occupation frequencies | `exists_normal_stateLetter_frequencies_inclusive` in [WeightedStateFrequencies](../Agafonov/WeightedStateFrequencies.lean) |

The fair betting model allows zero wagers. The presentation theorem uses the paper's uniform betting model. [Errata](ERRATA.md#schnorr-and-stimm-1972) · [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Kamae and Weiss (1975)

Teturo Kamae and Benjamin Weiss, *Normal Numbers and Selection Rules*, Israel Journal of Mathematics 21(2–3), 101–110 (1975). [DOI](https://doi.org/10.1007/BF02760789).

| Result | Lean declaration and module |
|---|---|
| Main theorem, pp. 101–102, proper selection by a rule with finitely many accepting residual classes | `kamae_weiss`, `kamae_weiss_source`, `kamae_weiss_uniform` in [KamaeWeissTheorem](../Agafonov/KamaeWeissTheorem.lean) |

The properness bound allows unbounded gaps between selected positions. [Errata](ERRATA.md#kamae-and-weiss-1975) · [Proof deviations](DEVIATIONS.md#normality-and-selection)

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

The compact metric theorem uses continuous finite-window tests for a non-point-mass Borel letter law and strictly increasing selections with linear growth. The induced entropy is expressed as a supremum over finite partitions. [Proof deviations](DEVIATIONS.md#normality-and-selection)

### Huang, Lutz, Mayordomo and Stull (2019 manuscript)

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Selection and Agafonov's Theorem*, explanatory manuscript (2019). [Author manuscript](https://xianghuang.org/mypages/notes/files/afgonov.pdf).

- §2.1, Theorem 2.1 (Doob selection). `partialLaw_eq_of_ae_infinite` and `measurePreserving_totalOutput` in [DoobSelection.Theorem](../doob-selection/DoobSelection/Theorem.lean) give equality of the selected Bernoulli law under almost-everywhere infinitude.
- §2.2, Theorem 2.3 (Postnikova's criterion). `postnikova_iff` and `postnikova_suffix_iff` in [PostnikovaCriterion](../Agafonov/PostnikovaCriterion.lean) and [PostnikovaSuffix](../Agafonov/PostnikovaSuffix.lean).
- §7, normality conventions and almost-sure normality. `weighted_niven_suffix_equivalence` in [NivenSourceConventions](../Agafonov/NivenSourceConventions.lean) and `ae_normality_all_conventions` in [WeightedNormalAlmostSure](../Agafonov/WeightedNormalAlmostSure.lean). [Proof deviations](DEVIATIONS.md#normality-and-selection)

Supporting sources include Joseph L. Doob, *Note on Probability*, Annals of Mathematics 37(2), 363–367 (1936), for selection. [DOI](https://doi.org/10.2307/1968449). Kai Lai Chung, *Markov Chains with Stationary Transition Probabilities*, 2nd ed., Springer (1967), supplies the finite Markov-chain context for `exists_stationary_cesaro` in [WeightedStationary](../Agafonov/WeightedStationary.lean). Ivan Niven, *Irrational Numbers*, Mathematical Association of America (1956), Theorem 8.13, and Ivan Niven and H. S. Zuckerman, *On the Definition of Normal Numbers*, Pacific Journal of Mathematics 1(1), 103–109 (1951), supply the normality-convention comparison. L. P. Postnikova, *On the Connection between the Concepts of Collectives of Mises–Church and Normal Bernoulli Sequences of Symbols*, Theory of Probability and Its Applications 6(2), 211–213 (1961), supplies the context criterion as reconstructed from the 2019 manuscript. [Niven–Zuckerman](https://msp.org/pjm/1951/1-1/pjm-v1-n1-p10-p.pdf) · [Postnikova](https://doi.org/10.1137/1106028).

## Finite-state dimension, divergence and strong dichotomy

### Dai, Lathrop, Lutz and Mayordomo, *Finite-state dimension*

Jack J. Dai, James I. Lathrop, Jack H. Lutz, and Elvira Mayordomo. “Finite-state dimension.” *Theoretical Computer Science* 310(1–3), 1–33 (2004). [Journal article](https://doi.org/10.1016/S0304-3975(03)00244-5)

The declarations are in `Agafonov.FSD`.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 3.1 | `prefixKraft_holds` | [GaleCounting](../Agafonov/FSD/GaleCounting.lean) | On a finite prefix-free family, the sum of discounted capitals is bounded by capital at the root. |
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
| 4.2 | `finiteRatios_holds` | [AccountCapital](../Agafonov/FSD/AccountCapital.lean) | The right-child-to-parent ratios of a one-account martingale at positive-capital parents form a finite set. |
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
| 7.1 | `zeroRunExample_holds` | [CompressionRecords](../Agafonov/FSD/CompressionRecords.lean) | Verify the four-state zero-run compressor and its sample output record. |
| 7.2 | `compressionCharacterization_holds` | [CompressionCharacterization](../Agafonov/FSD/CompressionCharacterization.lean) | Singleton finite-state dimension equals the finite-state compression ratio. |
| 7.3 | `compressorGamblerConstruction_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Construct the single-account block gambler from a compressor. |
| 7.4 | `compressorGamblerPartialBlock_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital on a prefix ending inside a block. |
| 7.5 | `compressorGamblerBlocks_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Compute its capital at complete block boundaries. |
| 7.6 | `compressorGamblerAligned_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Prove the aligned capital lower bound with the journal penalty, using a count of output records. |
| 7.7 | `compressorGamblerBound_holds` | [CompressorGambler](../Agafonov/FSD/CompressorGambler.lean) | Extend the capital lower bound to all input words with the journal's penalty. |
| 7.8 | `gamblerCompressorConstruction_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Construct an information-lossless block compressor from a nonvanishing, unit-capital one-account gambler. |
| 7.9 | `gamblerCompressorAligned_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Bound its output length on complete blocks. |
| 7.10 | `gamblerCompressorBound_holds` | [GamblerCompressor](../Agafonov/FSD/GamblerCompressor.lean) | Extend the output-length bound to every input word. |

For 6.2–6.3, logspace uniformity means that the direct-connection language is decidable in deterministic logspace. The capital bounds in 7.6–7.7 use the journal's logarithmic penalty.

[Errata](ERRATA.md#dai-lathrop-lutz-and-mayordomo-2004) · [Proof deviations](DEVIATIONS.md#dai-lathrop-lutz-and-mayordomo)

### Bourke, Hitchcock and Vinodchandran, *Entropy rates and finite-state dimension*

Chris Bourke, John M. Hitchcock, and N. V. Vinodchandran. “Entropy rates and finite-state dimension.” *Theoretical Computer Science* 349(3), 392–406 (2005). [Journal article](https://doi.org/10.1016/j.tcs.2005.09.040)

The declarations in `Agafonov.FSD.BHV` give the compression and block-entropy characterizations of §5, prefix invariance, upper box dimension by language covers, finite-state genericity, and the applications to normal sequences and the ultimately periodic class.

| Result | Lean declaration | Module | Scope |
|---|---|---|---|
| 2.1 | `prefixInvariance_holds` | [BHVPrefixInvariance](../Agafonov/FSD/BHVPrefixInvariance.lean) | Ordinary and strong singleton dimensions are invariant under adding or removing finite prefixes. |
| 3.1 | `boxDimensionCover_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Upper box dimension equals the entropy obtained from all-prefix covers by arbitrary languages. |
| 4.1 | `genericAvoidsNowhereDense_holds` | [BHVLanguageEntropy](../Agafonov/FSD/BHVLanguageEntropy.lean) | Finite-state genericity is equivalent to avoiding every finite-state nowhere-dense set. |
| 5.1 | `dimensionCompression_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the infimum of lower compression ratios. |
| 5.2 | `strongDimensionZivLempel_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the Ziv–Lempel ratio with pointwise compressor optimization at each prefix. |
| 5.3 | `zivLempelBlockEntropy_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | The Ziv–Lempel ratio equals the aligned upper block-entropy rate. |
| 5.4 | `strongDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Strong singleton dimension equals the aligned upper block-entropy rate. |
| 5.5 | `classDimensionCompression_holds` | [BHVClassCompression](../Agafonov/FSD/BHVClassCompression.lean) | Ordinary and strong class dimensions equal the infima of worst-case lower and upper compression ratios, respectively. Each compressor serves the whole class. |
| 5.6 | `uniformBlockCompressor_holds` | [BHVUniformBlockCode](../Agafonov/FSD/BHVUniformBlockCode.lean) | For each positive block length, one lossless compressor attains both entropy-rate bounds on every sequence, with overhead at most two divided by the block length. |
| 5.7 | `compressorBlockEntropyBound_holds` | [BHVCompressorEntropy](../Agafonov/FSD/BHVCompressorEntropy.lean) | Lower and upper compression ratios bound the corresponding aligned block-entropy rates up to a vanishing term for each fixed compressor. |
| 5.8 | `blockEntropyMultiples_holds` | [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean) | Replacing a positive block length by a positive integer multiple can leave each entropy rate unchanged or reduce it. The finite proof groups aligned blocks on the same prefix. |
| 5.9 | `classDimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary and strong class dimensions equal the infima over block lengths of the corresponding worst-case aligned block-entropy rates. |
| 5.10 | `dimensionBlockEntropy_holds` | [BHVEntropyDimension](../Agafonov/FSD/BHVEntropyDimension.lean) | Ordinary singleton dimension equals the aligned lower block-entropy rate. |
| 6.1 | `normalDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | A binary sequence is normal exactly when its ordinary finite-state dimension is one. |
| 6.2 | `periodicClassDimension_holds` | [BHVApplications](../Agafonov/FSD/BHVApplications.lean) | The class of all ultimately periodic binary sequences has ordinary finite-state dimension one. |

The log-loss comparison `logLossDimension_holds` identifies ordinary dimension with Dai, Lathrop, Lutz and Mayordomo's gale dimension for arbitrary binary sequence classes. For singleton sequences, `uniformStrongDimension_holds` identifies strong log-loss dimension with rational-wager strong gale dimension under the uniform binary law. Both are in [BHVLogLossTransport](../Agafonov/FSD/BHVLogLossTransport.lean). The finite aligned grouping lemma behind 5.8 is `blockEntropyGrouping_holds` in [BHVBlockEntropy](../Agafonov/FSD/BHVBlockEntropy.lean).

[Errata](ERRATA.md#bourke-hitchcock-and-vinodchandran-2005) · [Proof deviations](DEVIATIONS.md#bourke-hitchcock-and-vinodchandran)

### Huang, Lutz, Mayordomo and Stull (2021)

Xiang Huang, Jack H. Lutz, Elvira Mayordomo, and Donald M. Stull, *Asymptotic Divergences and Strong Dichotomy*, IEEE Transactions on Information Theory 67(10), 6296–6305 (2021). [DOI](https://doi.org/10.1109/TIT.2021.3085425).

| Result | Lean declaration and module |
|---|---|
| II.1(1)–(2) and II.2(1)–(2), zero upper divergence and normality on supported inputs | `ADSD_normalAt_iff_upperBlockDivergence_eq_zero_of_supported` in [ADSDDivergenceAtLength](../Agafonov/ADSDDivergenceAtLength.lean), `ADSD_isWeightedNormal_iff_upperDivergence_eq_zero_of_supported` in [ADSDSupportedDivergenceZero](../Agafonov/ADSDSupportedDivergenceZero.lean) |
| II.1(3)–(4) and II.2(3)–(4), comparison with other normal streams | `ADSD_relativeComparator_iff_normalAt` and `ADSD_relativeComparator_iff_weightedNormal` in [ADSDRelativeComparatorIff](../Agafonov/ADSDRelativeComparatorIff.lean), `ADSD_relative_universal_zero_iff_supported_normal_at` and `ADSD_relative_universal_zero_iff_supported_normal` in [ADSDSupportedComparator](../Agafonov/ADSDSupportedComparator.lean) |
| III.1(1), exponential wins from upper divergence | `ADSDSourceGamma_upperWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| III.1(2), corrected risk dichotomies | `positive_risk_dichotomy` in [PositiveRiskDichotomy](../Agafonov/PositiveRiskDichotomy.lean), `reset_risk_dichotomy` in [ResetRiskDichotomy](../Agafonov/ResetRiskDichotomy.lean) |
| IV.1, dimension baseline with support and alternative infimum conventions | `ADSD_finiteState_dimension_chain_supported` in [ADSDSupportedDimensionBaseline](../Agafonov/ADSDSupportedDimensionBaseline.lean), `finiteStateCappedDimension_chain` in [ADSDCappedDimension](../Agafonov/ADSDCappedDimension.lean), `extendedFiniteStateDimension_chain` in [ADSDExtendedDimensionChain](../Agafonov/ADSDExtendedDimensionChain.lean) |
| Lemma V.1, lower divergence and infinitely-often exponential gain | `ADSDSourceGamma_lowerWinner` in [ADSDSourceGamma](../Agafonov/ADSDSourceGamma.lean) |
| V.2, dimension bound for a positive denominator | `ADSD_entropyDimension_of_positive_denominator` in [ADSDPositiveGammaDimension](../Agafonov/ADSDPositiveGammaDimension.lean) |
| Equations (19), (25), (32), (34), (35) | `blockLawGambler_capital_lower_bound` in [BlockLawGamblerPrefactor](../Agafonov/BlockLawGamblerPrefactor.lean), `ADSD_lowerDivergence_selection_eventually` in [ADSDLowerDivergenceSelection](../Agafonov/ADSDLowerDivergenceSelection.lean), `ADSD_sameIndex_blockLaw_gale_exponential` in [ADSDSameIndexGaleCriterion](../Agafonov/ADSDSameIndexGaleCriterion.lean), `ADSD_eqThirtyFive_fraction_le` in [ADSDEq35Fraction](../Agafonov/ADSDEq35Fraction.lean) |

[Errata](ERRATA.md#huang-lutz-mayordomo-and-stull-2021) · [Proof deviations](DEVIATIONS.md#huang-lutz-mayordomo-and-stull)

## Normal numbers in the sense of Wall

### Wall (1949)

Donald Dines Wall, *Normal Numbers*, Ph.D. thesis, University of California, Berkeley (1949). [Berkeley thesis catalogue](https://math.berkeley.edu/publications?order=field_openberkeley_pubs_type&page=17&pubtype=All).

| Result | Lean declaration and module |
|---|---|
| §1, uniform distribution and canonical radix digits | `wallUD_iff_intervalUD`, `wallDigit_eq_floor_difference`, and `wallWord_iff_cylinder` in [WallDistributionAndDigits](../Agafonov/Wall1949/WallDistributionAndDigits.lean) |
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

[Errata](ERRATA.md#wall-1949) · [Proof deviations](DEVIATIONS.md#wall)

## Normality by automata and random matrix products

### Bienvenu, Cifuentes and Gimbert (2026)

Laurent Bienvenu, Santiago Cifuentes, and Hugo Gimbert, *Characterizing Normality via Automata and Random Matrix Products*, arXiv:2604.12457v1 (2026). [Preprint](https://arxiv.org/abs/2604.12457v1).

Theorems 7 and 8 give exponential convergence of matrix mass and expected capital along normal inputs. Corollary 9 characterizes normality by bounded expected capital for every probabilistic betting automaton. Theorem 36 classifies strongly connected superfair matrix families from exact algebraic input by a deterministic exponential-space machine. [Errata](ERRATA.md#bienvenu-cifuentes-and-gimbert-2026) · [Proof deviations](DEVIATIONS.md#random-matrix-products)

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
| Theorem 36, exact classification for algebraic inputs | `t36ExactFlags_correct` in [T36StationaryExact](../Agafonov/MatrixNormality/T36StationaryExact.lean) |
| Theorem 36, bounded reduction | `t36BoundedReduction` in [BoundedReduction.lean](../Agafonov/Closing/Bcg/BoundedReduction.lean); `t36EncodedReduction` in [StationaryEncoding.lean](../Agafonov/Closing/Bcg2/StationaryEncoding.lean); `classifierQuerySize` in [ClassifierQuerySize.lean](../Agafonov/Closing/Bcg2/ClassifierQuerySize.lean). A binary existential-real query and a Boolean support scan determine all case flags. The query payload has polynomial length in the certified input length, and the two support layers have exponential total length. |
| Theorem 36, deterministic exponential-space machine | `Agafonov.Closing.Bcg2.T36MachineEXPSPACE_holds` in [MachineClassifier](../Agafonov/Closing/Migrate/MachineClassifier.lean). One fixed deterministic bit machine halts on every bit string of length $n$ and uses at most $2^{p(n)}$ work cells for a fixed polynomial $p$. Its terminal state gives all three flags on certified algebraic-input encodings. |
| Figure 2 examples | `t36CaseZeroExample_caseZero` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean), `t36Example_simultaneousCases` in [T36Examples](../Agafonov/MatrixNormality/T36Examples.lean) |

## Multi-head finite-state dimension

### Huang, Li, Lutz and Lutz (2026)

Xiang Huang, Xiaoyuan Li, Jack H. Lutz, and Neil Lutz, *Multi-Head Finite-State Dimension*, arXiv:2509.22912v2 (2026). [Preprint](https://arxiv.org/abs/2509.22912v2).

| Result | Lean declaration and module | Lean statement |
|---|---|---|
| Definition 3.1 and Observation 3.2 | `MultiheadGambler` in [MultiheadGambler](../Agafonov/MultiheadGambler.lean), `trailingHeadSpeed` in [MultiheadPositionalSpeed](../Agafonov/MultiheadPositionalSpeed.lean) | Gambler model and rational limiting speeds for trailing heads. |
| Definitions 4.1–4.7 | `finiteCapital` in [MultiheadFiniteWord](../Agafonov/MultiheadFiniteWord.lean), `gale`, `Success`, and `StrongSuccess` in [MultiheadGales](../Agafonov/MultiheadGales.lean), `dimH`, `DimH`, `dimMH`, and `DimMH` in [MultiheadPredimension](../Agafonov/MultiheadPredimension.lean) | Finite-word capital, gales, ordinary and strong success, fixed-head dimensions, and the infimum over positive head counts. |
| Definitions 5.2–5.3 | `Schedule` in [MultiheadRepairedMachine](../Agafonov/MultiheadRepairedMachine.lean), `transformSubset` and `transformSubset_zero` in [MultiheadSequenceMap](../Agafonov/MultiheadSequenceMap.lean) | Prime schedule and parity transformation with the source bit at index zero. |
| Lemma 5.4 | `repairedStream_upper` and `hierarchyStream_upper` in [MultiheadHierarchyUpper](../Agafonov/MultiheadHierarchyUpper.lean) | Dimension upper bounds using the corrected phase and parity machine. |
| Lemmas 5.5 and 5.8 | `boundedMissingDirection` in [MultiheadHierarchyDirectionAssembly](../Agafonov/MultiheadHierarchyDirectionAssembly.lean), `backwardPartitionBound` in [MultiheadHierarchyChaining](../Agafonov/MultiheadHierarchyChaining.lean) | A direction missed by a gambler's heads beyond a fixed scale, and a backward partition bound for capital. |
| Theorem 5.1 | `multihead_hierarchy_theorem` in [MultiheadHierarchyTheorem](../Agafonov/MultiheadHierarchyTheorem.lean) | For every positive head count, some binary sequence has both dimensions strictly smaller when one head is added. |
| Theorem 6.1 | `multihead_instability_theorem` and `multihead_union_instability` in [MultiheadInstability](../Agafonov/MultiheadInstability.lean) | For each $h\ge2$, two binary sequences from a common source each have ordinary and strong $h$-head dimension at most $1-1/p_{h+1}$, with $p_{h+1}$ the $(h+1)$st prime. Their two-element union has both $h$-head dimensions one. |
| Theorem 7.1 | `union_success_shift` in [MultiheadUnionSuccess](../Agafonov/MultiheadUnionSuccess.lean) | One combined machine preserves ordinary and strong success with an arbitrarily small positive exponent shift. |
| Corollary 7.2 | `dimMH_union` and `DimMH_union` in [MultiheadUnionPredimension](../Agafonov/MultiheadUnionPredimension.lean) | For alphabets of size at least two, both dimensions are stable under finite unions after taking the infimum over head counts. |

At one head, the dimensions agree with ordinary and strong finite-state dimension for alphabets of size at least two. See `dimH_one_eq_finiteStateDimension` and `DimH_one_eq_finiteStateStrongDimension` in [MultiheadPredimension](../Agafonov/MultiheadPredimension.lean).

[Errata](ERRATA.md#huang-li-lutz-and-lutz-2026) · [Proof deviations](DEVIATIONS.md#multi-head-dimension)

## Multi-head automata: language hierarchies and data independence

### Yao and Rivest (1978)

Andrew C. Yao and Ronald L. Rivest. “k + 1 Heads Are Better than k.” *Journal of the ACM* 25(2), 337–340, 1978. [DOI](https://doi.org/10.1145/322063.322076)

The automata are one-way. The recognizing machines operate without head-coincidence sensing. The lower bounds also apply to machines with sensing. Modules are in [Agafonov/YaoRivest](../Agafonov/YaoRivest).

| Paper item | Lean theorem and module | Checked result |
|---|---|---|
| Theorem 1 | `headCountStatement_holds`, `Theorem1.lean` | For positive $k$ and $b$, the language of $b$ reversed-order pairs of fields is recognized with $k$ heads exactly when $b \le \binom{k}{2}$. A DFA suffices. |
| Hierarchy consequence of Theorem 1 | `headHierarchyStatement_holds`, `Theorem1.lean` | For each positive $k$, a $(k+1)$-head DFA recognizes a language outside the $k$-head NFA class. |
| Theorem 2 | `yrTheorem2Statement_holds`, `ConsequenceTwo.lean` | For each positive $k$, the paper's $M_k$ is recognized by a two-head NFA and excluded from the $k$-head DFA class. |
| Theorem 3 | `yrTheorem3Statement_holds`, `ConsequenceThree.lean` | A single language is recognized by a three-head NFA and excluded from every positive deterministic head count. |
| Theorem 4 | `yrTheorem4Statement_holds`, `ConsequenceThree.lean` | A four-letter language is recognized by a two-head NFA and excluded from every positive deterministic head count. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Ďuriš, Královič and Pardubská (2020)

Pavol Ďuriš, Rastislav Královič, and Dana Pardubská. “Tight hierarchy of data-independent multi-head automata.” *Journal of Computer and System Sciences* 114, 126–136, 2020. [DOI](https://doi.org/10.1016/j.jcss.2020.06.005)

Defined-time agreement compares positions at times reached by both runs. Padded trajectories hold positions fixed after stopping. Unless linked otherwise, modules are in [Agafonov/MultiheadLanguage](../Agafonov/MultiheadLanguage).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Definition 1 | `TwoWayMachine`, `TwoWay.lean`; `Machine`, `Model.lean` | The paper uses two markers and blocked-final acceptance. The one-way model starts at the first data cell and has an explicit accepting halt. The two-marker embedding `oneWayToTwoWay_language` in `TwoWay.lean` shifts positions by one and adds a common initial advance. Right-only machines can represent a virtual left marker by a state bit per head. |
| Definition 2 | `OneWayPrefixIndependent`, `DataIndependent`, `DataIndependent.lean`; `TwoWayPrefixIndependent`, `TwoWayDataIndependent`, `TwoWay.lean`; `definedTimeIndependence_holds`, `DefinedTimeStatements.lean` | The defined-time predicates compare all live prefixes of equal-length inputs, including rejecting runs and nondeterministic branches. The two-marker schedule characterization holds at defined times. The padded predicates extend each run by holding the last positions fixed. |
| Definition 3 | `SigmaK`, `track`, `DefinitionFive.lean` | The track projection takes the indicated coordinate cell by cell over the tuple alphabet. |
| Definition 4 | `scaleWord`, `DefinitionFive.lean` | For positive input length, differences of successive floors give the prescribed cumulative copy counts. |
| Definition 5 | `langK`, `DefinitionFive.lean` | For $K>2$ the three-letter tracks use the two designated lengths $1+\binom{K-2}{2}$ and $1+\binom{K-1}{2}$, with unconstrained remaining cells. Start positions are shifted to zero-based indexing. |
| Definition 6 | `corollaryElevenStatement`, `Corollary11Statement.lean` | Acceptance and rejection on the two parts of a promise, expressed in the proposition used for Corollary 11. |
| Theorem 1 (cited) | `headHierarchyStatement_holds`, [`YaoRivest/Theorem1.lean`](../Agafonov/YaoRivest/Theorem1.lean); `yrTheorem4Statement_holds`, [`YaoRivest/ConsequenceThree.lean`](../Agafonov/YaoRivest/ConsequenceThree.lean) | A nonsensing $(k+1)$-head DFA excludes even sensing $k$-head NFAs. A single four-letter witness uses two nonsensing nondeterministic heads and excludes every positive deterministic head count, including sensing machines. |
| Theorem 2 (cited) | `holzerDeterministicTheoremSeventeen_holds`, [TrajectoryComparisons](../Agafonov/Holzer/TrajectoryComparisons.lean); `holzerNondeterministicHierarchy`, [MonienHierarchy.lean](../Agafonov/Closing/Holzer2/MonienHierarchy.lean) | Both ordinary two-way head hierarchies are strict at every positive head count over every finite nonempty alphabet. |
| Theorem 3 (cited) | `HolzerLemmaThreeStatement_holds`, `HolzerCorollaryFourStatement_holds`, [SubsetSimulation](../Agafonov/Holzer/SubsetSimulation.lean) | At every positive head count, the one-way and two-way equalities hold separately at defined times, with padding, and with synchronization. The contracts also cover nonuniform machines. |
| Corollary 4 (cited) | `holzerCorollaryEighteen`, [`Holzer/UnaryAlgFinDone.lean`](../Agafonov/Holzer/UnaryAlgFinDone.lean) | Strict deterministic two-way inclusions hold on every finite nonempty alphabet at defined times and with padding. The witness excludes ordinary deterministic machines with the smaller head count. |
| Theorem 7 | `theorem7`, `Theorem7.lean` | For each positive $k$ the padded nonsensing $(k+1)$-head DFA witness excludes even sensing $k$-head NFAs. This yields noncontainment in both trajectory readings. The witness is binary $a^n b^n$ for $k=1$, and $L_{k+1}$ otherwise. |
| Theorem 8 | `theorem8`, `Theorem8Done.lean` | The exact $L_K$ for $K>2$ is recognized by a nonsensing one-way $K$-head DFA with a padded schedule, which also gives a defined-time schedule. |
| Theorem 9 | `theorem9`, `Theorem9.lean` | The exact tracked language excludes all $(K-1)$-head one-way NFAs, including those with sensing. The exclusion concerns the whole recognized language. |
| Theorem 10 (restated) | `headCountStatement_holds`, [`YaoRivest/Theorem1.lean`](../Agafonov/YaoRivest/Theorem1.lean) | The threshold includes $\binom{k}{2}$. The split fields may be empty or unequal in length. A nonsensing DFA suffices, and the lower bound excludes sensing NFAs. |
| Corollary 11 | `corollaryElevenStatement_holds`, `CorollaryEleven.lean` | The polynomially padded promise lower bound excludes sensing NFAs. Block lengths are positive, each fixed tuple of padding functions has a common polynomial bound, and behavior off the promise is unrestricted. |
| Theorem 12 | `theorem12`, `Theorem12MotionCompiler.lean` | A padded data-independent one-way DFA is simulated by a padded data-independent two-way DFA with exactly three heads. Both machines operate without sensing. The simulator has a common terminal time for each input length. |
| Theorem 12, defined-time runs | `oneWayDataIndependent_of_terminal_at_right`, `theorem12_of_terminal_at_right`, `DefinedTimeCanonical.lean` | For a one-marker one-way source whose finite maximal runs halt with every head at the right marker, defined-time agreement implies padded agreement. With a deterministic source and at least one head this gives a padded data-independent two-way simulator with three heads. |
| Theorem 12, canonical reference | `exists_definedTime_canonical_shortfall`, `DefinedTimeCanonical.lean` | A deterministic two-marker one-way machine with one head and one state agrees at jointly defined times. Its run on 0 stops before the run on 1, and the padded positions differ. |
| Claim 13 | `twelveUnitCounter_correct`, `Theorem12Counters.lean` | One head stores the radix-$(n+2)$ low digit and finite control holds a bounded high digit, sign, operation and zero flag. For fixed nonnegative $a,b$ the bound can cover $0$ through $an+b$ at every length. Increment and decrement require that the requested value be represented. |
| Claim 14 | `twelveCopyMachine_correct`, `Theorem12Counters.lean` | Up to relabeling, preserve the source coordinate, copy it to the second head, and reset the third to the left end. Lean position zero corresponds to position one in print. |
| Lemma 15 | `twelveCertificateStatement_holds`, `Theorem12Certificates.lean` | Finitely many guarded affine descriptions cover the short transient and periodic phases, including constant phases. |
| Lemma 16 | `twelveAffineEmitterStatement_holds`, `Theorem12EmitterCounter.lean`; `twelve_phase_probe_call`, `Theorem12SimulatorPhases.lean`; `phaseCoordinateAdvance_holds`, `DefinedTimeStatements.lean` | The probe executes a supplied affine displacement. The certified-coordinate version advances by the one-based starting coordinate using a valid descriptor and sufficient tape room. |
| Theorem 17 | `theorem17`, `Theorem17.lean`; `definedTimeOneWaySeparation_holds`, `DefinedTimeStatements.lean` | A two-head nonsensing one-way DFA recognizes the language of nonempty equal binary runs with a positive blank separator. The lower bound excludes one-way data-independent DFAs at every positive head count, even with sensing, under both padded and defined-time agreement. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Holzer (2002)

Markus Holzer. “Multi-head finite automata: data-independent versus data-dependent computations.” *Theoretical Computer Science* 286(1), 97–116, 2002. [DOI](https://doi.org/10.1016/S0304-3975(01)00237-7)

Uniform machines reuse a transition table and accept upon blocking in a final state. Nonuniform machines execute a polynomial-length instruction list for each input length and accept if they finish the list in a final state. Polynomial advice is a binary prefix determined by the unadvised input length. Defined-time agreement compares positions at jointly reached times. Padded trajectories hold positions fixed after stopping. Synchronized trajectories also have a common finite termination time for each input length. Modules are in [Agafonov/Holzer](../Agafonov/Holzer).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Definition 1 | `holzerDefinitionOne_holds`, `DefinitionOne.lean` | `HolzerP` gives the paper's position function on live prefixes. A separate characterization handles padded runs. |
| Lemma 2 | `HolzerLemmaTwoStatement_holds`, `LemmaTwo.lean` | Positions and moves agree at jointly defined times across every branch and same-length input. Padding also gives a unique tuple at every length and time. |
| Lemma 3 | `HolzerLemmaThreeStatement_holds`, `SubsetSimulation.lean` | Same-head determinization preserves the language, the selected trajectory convention and any one-way restriction, for uniform and nonuniform machines. |
| Corollary 4 | `HolzerCorollaryFourStatement_holds`, `SubsetSimulation.lean` | The equalities apply separately in all three conventions and preserve a one-way restriction. The two-way defined-time instances are the printed ones. |
| Theorem 5(1) | `HolzerTheoremFiveRegularStatement_holds`, `OneHead.lean` | The uniform one-head classes equal the regular languages, including ordinary NFAs and the data-independent classes in all three modes. |
| Theorem 5(2) | `HolzerTheoremFiveTwoStatement_holds`, `ComplexityTheorems.lean` | The nonuniform class equals NC¹ at each positive head count, for both determinism choices and all three trajectory conventions. |
| Theorem 6 | `holzerTheoremSix_holds`, `HeadReverseHalf.lean` | Both directions identify L and NL with the respective ordinary two-way classes, with some positive head count and fixed finite control for each language. |
| Lemma 7 | `holzerLemmaSeven_holds`, `UniformIndexedArithmetic.lean` | Fixed binary layered accessibility encodings have two-head membership and are complete under projections with logspace-computable symbol indices. |
| Lemma 7, canonical addresses | `HolzerCanonicalLogtimeLemmaSeven_holds`, [BussDyadicMachine.lean](../Agafonov/Closing/Holzer2/BussDyadicMachine.lean); `dyadicReductionWord_canonical`, [BussDyadicMachine.lean](../Agafonov/Closing/Holzer2/BussDyadicMachine.lean); `bussDyadicLiteral_canonical`, [BussDyadicMachine.lean](../Agafonov/Closing/Holzer2/BussDyadicMachine.lean) | The binary layered witnesses belong to the corresponding two-head one-way classes and are complete for L and NL under deterministic logarithmic-time canonical-address reductions. The finite-control symbol evaluator handles the indexed literal and the out-of-range blank. |
| Lemma 7, supporting machine routines | `bussDyadicSuffix_run`, [BussDyadicSuffix.lean](../Agafonov/Closing/Holzer2/BussDyadicSuffix.lean); `registerPredicateCall_returns`, [RegisterPredicateCall.lean](../Agafonov/Closing/Holzer2/RegisterPredicateCall.lean); `registerValueCall_returns`, [RegisterPredicateCall.lean](../Agafonov/Closing/Holzer2/RegisterPredicateCall.lean) | The Buss machine suffix has a logarithmic running-time bound for the dyadic graph encoding on prepared configurations with the prescribed quotient-length bound. The bounded register calls return the predicate or value with their specified framing. |
| Theorem 8 | `holzerTheoremEight_holds`, `holzerUniformNC_eq_cwStream`, `UniformTheoremEight.lean` | Logspace-uniform NC¹ equals the padded and synchronized unions. |
| Theorem 8, defined-time comparisons | `holzerUniformNC_subset_definedTime`, `holzerDefinedTime_subset_logspace`, `UniformDefinedTime.lean`; `holzerDefinedTime_subset_logspace_inter_nc`, [DefinedTimeComparisons.lean](../Agafonov/Closing/Holzer2/DefinedTimeComparisons.lean); `holzerDefinedTime_theoremEight_iff_upper`, [DefinedTimeComparisons.lean](../Agafonov/Closing/Holzer2/DefinedTimeComparisons.lean) | Write U for logspace-uniform NC¹ and D for the defined-time deterministic two-way data-independent head union. U ⊆ D ⊆ L ∩ nonuniform NC¹. The defined-time equality U = D is equivalent to D ⊆ U. |
| Theorem 8, actual-input observations | `actualObservations_uniformNC`, `uniformNC_iff_actualObservation`. [ActualObservationsCorrectness.lean](../Agafonov/Closing/Holzer3/ActualObservationsCorrectness.lean) | U consists precisely of languages with a deterministic defined-time recognizer whose live observations come from jointly logspace-indexed fixed-width instruction blocks on the actual input. |
| Theorem 8, one word per length | `thinRestriction_mem_definedTime`, `thinRestriction_refutes_theoremEight_of_separation`. [ThinRestrictionCorrectness.lean](../Agafonov/Closing/Holzer3/ThinRestrictionCorrectness.lean) | For S in U with at most one word of each length and A in L, S ∩ A belongs to D. The defined-time equality would put every such intersection in U. |
| Theorem 8, midpoint depth | `configurationMidpoint_correct`, `configurationMidpoint_depth`, `configurationMidpoint_exceeds_logDepth`. [MidpointConfigurations.lean](../Agafonov/Closing/Holzer3/MidpointConfigurations.lean) | The balanced actual-input configuration formula computes the recognized language. Its depth includes one binary disjunction level per slot-address bit at every doubling of time. |
| Theorems 8, 19 and Corollary 9, live reference | `referenceCovered_theoremEight`, `referenceCovered_corollaryNine`, `referenceCovered_theoremNineteen`. [ReferenceCoverage.lean](../Agafonov/Closing/Holzer3/ReferenceCoverage.lean) | If the all-zero word reaches every realized time below the configuration bound, the defined-time deterministic union with that coverage equals U. Both one-way two-head comparisons and the fixed-head implication use the corresponding covered classes. |
| Corollary 9 | `holzerCorollaryNine_holds`, `UniformTheoremEight.lean` | Both equivalences hold for the respective one-way two-head classes and the padded or synchronized target union. |
| Corollary 9, forward implications at defined times | `holzerDefinedTime_corollaryNine_forward`, `UniformDefinedTime.lean` | If logspace-uniform NC¹ equals L, the defined-time union contains the one-way two-head DFA class. If it equals NL, the union contains the one-way two-head NFA class. |
| Corollary 9, nondeterministic head inclusion | `completeLogspace_projectionClosed`, `completeDefinedTime_ndet_implies_L_eq_NL`. [CompleteProjectionSimulation.lean](../Agafonov/Closing/Holzer3/CompleteProjectionSimulation.lean) | Ordinary deterministic logspace is closed under indexed literal projections. If D contains the one-way two-head NFA class, then L = NL. |
| Corollary 9 and Theorem 19, indexed projections | `completeDefinedTime_projectionClosed`, `completeDefinedTime_corollaryNine_iff`, `completeDefinedTime_exactHead_implies_union`. [CompleteProjectionClosure.lean](../Agafonov/Closing/Holzer3/CompleteProjectionClosure.lean) | D is closed under indexed literal projections. The two head inclusions in Corollary 9 are equivalent to D = L and D = NL, respectively. The pair of uniform comparisons is equivalent to the implication from D = L to U = L. The exact-head premise in Theorem 19 also gives D = L. |
| Corollary 9, defined-time equivalences | `holzerDefinedTime_corollaryNine_iff_det_converse`, [DefinedTimeCompleteTests.lean](../Agafonov/Closing/Holzer2/DefinedTimeCompleteTests.lean); `holzerDefinedTime_corollaryNine_iff_layerGap`, [DefinedTimeCompleteTests.lean](../Agafonov/Closing/Holzer2/DefinedTimeCompleteTests.lean); `holzerDefinedTime_corollaryNine_advice`, [DefinedTimeComparisons.lean](../Agafonov/Closing/Holzer2/DefinedTimeComparisons.lean) | The pair of defined-time equivalences is itself equivalent to the deterministic converse: if the one-way two-head DFA class lies in D, then U = L. Equivalently, each of the two head-inclusion premises implies U-membership of its corresponding complete layered-accessibility language. The respective premises imply equality of nonuniform NC¹ with L/poly and NL/poly. |
| Theorem 10 | `HolzerTheoremTenStatement_holds`, `CollapseConverse.lean`; `HolzerTheoremFiveTwoStatement_holds`, `ComplexityTheorems.lean` | Each positive head count of nonuniform two-way data-independent machines over binary inputs equals the one-head class and nonuniform NC¹. This holds for deterministic and nondeterministic machines at defined times, with padding, and with synchronization. |
| Corollary 11 | `HolzerCorollaryElevenStatement_holds`, `CollapseConverse.lean` | The bounded-width equivalence at each fixed positive head count uses adjacent-layer branching programs. |
| Lemma 12 | `HolzerLemmaTwelveStatement_holds`, `LemmaTwelveEquality.lean` | The exact head count, $O(n^k)$ width, and polynomial depth agree for adjacent-layer branching programs, with a nondeterministic analogue. |
| Corollary 11 and Lemma 12, shortest-distance width | `holzerPolySize_subset_dagWidth`, `DagDistanceWidth.lean` | Every polynomial-size acyclic branching-program family has an equivalent polynomial-depth family of width at most three when levels are measured by shortest graph distance from the start. The construction preserves determinism. |
| Corollary 11 and Lemma 12, leveled graphs and exact path lengths | `leveled_corollaryEleven`, `leveled_lemmaTwelve`, `frontier_corollaryEleven`, `frontier_lemmaTwelve`. [DistanceComparisons.lean](../Agafonov/Closing/Holzer3/DistanceComparisons.lean) | Both equivalences hold for shortest-distance width on leveled DAGs. They also hold on any DAG when layer t counts every vertex reached by a path of exactly t edges. Width W and depth d give a layered program of width W+2 and depth d+1. |
| Lemma 12, shortest-distance equivalence | `dagWidthLemmaTwelve_iff_linearLayeredAdvice`, [DistanceWidthComparisons.lean](../Agafonov/Closing/Holzer2/DistanceWidthComparisons.lean) | The shortest-distance version of Lemma 12 is equivalent to equality of the linear-width adjacent-layer polynomial-depth class and the corresponding polynomial-advice space class, for both determinism choices (L/poly and NL/poly). |
| Lemma 12, first two head counts | `dagWidthLemmaTwelve_iff_firstTwoHeads`. [DistanceHierarchy.lean](../Agafonov/Closing/Holzer3/DistanceHierarchy.lean) | The unrestricted shortest-distance assertion is equivalent to equality of the binary one- and two-head nonuniform classes for both determinism flags. |
| Corollary 11, shortest-distance equivalence | `dagWidthCorollaryEleven_iff_nc_eq_nlAdvice`, [DistanceWidthComparisons.lean](../Agafonov/Closing/Holzer2/DistanceWidthComparisons.lean) | The shortest-distance version of Corollary 11 is equivalent to nonuniform NC¹ = NL/poly. |
| Theorem 13 | `holzerAdviceTheoremThirteen_holds`, `ProgramComparisons.lean`; `HolzerTheoremThirteenStatement_holds`, `ComplexityTheorems.lean` | The nonuniform head unions equal the corresponding classes with polynomial prefix advice. The companion gives the polynomial-size DAG branching-program formulation. |
| Lemma 14 | `HolzerLemmaFourteenStatement_holds`, `ComplexityTheorems.lean`; `HolzerSharedAccessibilityLemmaFourteen_holds`, [SharedAccessibility.lean](../Agafonov/Closing/Holzer/SharedAccessibility.lean) | One-head nonuniform membership for graph accessibility uses both the binary adjacency-matrix encoding and the shared layered encoding. |
| Corollary 15 | `holzerAdviceCorollaryFifteen_holds`, `ProgramComparisons.lean`; `HolzerCorollaryFifteenStatement_holds`, `ComplexityTheorems.lean` | Both equivalences use polynomial prefix advice and a deterministic data-independent target. The companion uses polynomial-size branching programs and a nondeterministic data-independent target in the second equivalence. |
| Corollary 16 | `holzerAdviceCorollarySixteen_holds`, `ProgramComparisons.lean`; `HolzerCorollarySixteenStatement_holds`, `ComplexityCorollaries.lean`; `holzerCorollarySixteen_iii_implies_i`, `ComplexitySixteenIII.lean` | The three conditions are equivalent with polynomial prefix advice for L/poly and NL/poly. The branching-program proof of the last implication has a version with matrix-accessibility membership as a premise and a companion that derives the implication directly. |
| Theorem 17(1) | `holzerDeterministicTheoremSeventeen_holds`, `TrajectoryComparisons.lean`; `Holzer.Alg.unaryHierarchySupplier`, `UnaryAlgFinDone.lean` | Strict inclusions for ordinary two-way deterministic machines over every finite nonempty alphabet, via a unary diagonal language. |
| Theorem 17(2) | `holzerNondeterministicHierarchy`, [MonienHierarchy.lean](../Agafonov/Closing/Holzer2/MonienHierarchy.lean); `HolzerTheoremSeventeen_holds`, [MonienHierarchy.lean](../Agafonov/Closing/Holzer2/MonienHierarchy.lean) | Strict ordinary two-way nondeterministic inclusions at every positive head count over every finite nonempty alphabet. The second theorem packages both hierarchies over binary inputs. |
| Theorem 17, supporting packed simulation | `packedSimulationMacros`, [PackedSimulation.lean](../Agafonov/Closing/Holzer2/PackedSimulation.lean) | Interleaved high coordinates in one extra head and low coordinates in the original heads realize exact nondeterministic source rounds under the power-of-two padding lengths. |
| Corollary 18 | `holzerCorollaryEighteen`, `UnaryAlgFinDone.lean` | The deterministic two-way data-independent hierarchy is strict at defined times and with padding over every finite nonempty alphabet. |
| Theorem 19 | `holzerTheoremNineteen_holds`, `NCLogspaceCollapse.lean` | Equality of the padded or synchronized classes at some $k\ge2$ implies logspace-uniform NC¹ = L. |
| Theorem 19, defined-time equivalence | `holzerDefinedTime_theoremNineteen_iff_layerGap`, [DefinedTimeCompleteTests.lean](../Agafonov/Closing/Holzer2/DefinedTimeCompleteTests.lean); `holzerDefinedTime_theoremNineteen_advice`, [DefinedTimeComparisons.lean](../Agafonov/Closing/Holzer2/DefinedTimeComparisons.lean) | The defined-time implication is equivalent to the following implication: equality of the ordinary and data-independent deterministic classes at some fixed head count k ≥ 2 implies U-membership of deterministic layered accessibility. The same premise implies nonuniform NC¹ = L/poly. |
| Lemma 20 | `HolzerLemmaTwentyStatement_holds`, `PackingTheorems.lean` | The image has $(n+2)^k$ tuple symbols, least-significant coordinate first, and invalid packed words are rejected. The equivalence holds for both determinism choices. |
| Lemma 21 | `HolzerLemmaTwentyOneStatement_holds`, `PackingTheorems.lean` | The same packing gives the printed implication from $k\ell+1$ to $\ell+1$ heads, for both determinism choices. |
| Theorem 22 | `HolzerTheoremTwentyTwoStatement_holds`, `PackingTheorems.lean` | The level-equality premise ranges over every finite nonempty alphabet, including the tuple alphabet. |
| Corollary 23 | `HolzerCorollaryTwentyThreeStatement_holds`, `PackingTheorems.lean` | With the all-alphabet premise, level equality propagates at dyadic multiples and by head monotonicity above the given level. |
| Theorem 24 | `HolzerTheoremTwentyFourStatement_holds`, `AdviceTheoremTwentyFour.lean` | The two-head advice classes equal L/poly and NL/poly. Theorem 6 and the prefix advice definition identify these with the printed unions. |
| Corollary 25 | `holzerCorollaryTwentyFive_holds`, `AdviceClosure.lean` | L/poly = NL/poly iff the unadvised two-head one-way NFA class is contained in the two-way two-head DFA class with advice. The iff has no reduction-class premise. |
| Theorem 26 | `holzerTheoremTwentySix_holds`, `AdviceTheoremTwentySix.lean`; `holzerDefinedTimeTheoremTwentySix_holds`, `DefinedTimeAdvice.lean` | For defined-time, padded, and synchronized trajectories, the union with polynomial advice equals its five-head level and nonuniform NC¹. |
| Corollary 27 | `holzerCorollaryTwentySeven_holds`, `AdviceHeadCharacterization.lean`; `holzerDefinedTimeCorollaryTwentySeven_holds`, `DefinedTimeAdvice.lean` | Both equivalences use an unadvised one-way two-head source and a five-head advice target. The target can use defined-time, padded, or synchronized trajectories. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Petersen (1998)

Holger Petersen. “The head hierarchy for oblivious finite automata with polynomial advice collapses.” In *Mathematical Foundations of Computer Science 1998*, Lecture Notes in Computer Science 1450, 296–304, Springer, 1998. [DOI](https://doi.org/10.1007/BFb0055779)

Petersen's oblivious machines have a common termination time at each input length. The collapse and its corollary hold for synchronized and padded trajectories. Modules are in [Agafonov/Holzer](../Agafonov/Holzer).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `petersenTheoremOne_holds`, `PetersenCorollaryOne.lean` | The union of oblivious head classes with polynomial advice collapses to five heads, via Holzer's Theorem 26. |
| Corollary 1 | `petersenCorollaryOne_holds`, `PetersenCorollaryOne.lean` | L/poly equals the oblivious advice union iff the ordinary two-head DFA advice class equals the oblivious five-head advice class. |
| Proposition 1 | `holzerCorollaryTwentyFive_holds`, `AdviceClosure.lean`; `HolzerTheoremTwentyFourStatement_holds`, `AdviceTheoremTwentyFour.lean` | Combining the linked results gives the equivalence with an advised one-way source. Empty advice gives the forward reduction to Holzer's Corollary 25, and Theorem 24 gives the reverse via containment in the advised two-way NFA class. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

## Finite-state independence and normality by transducers

### Becher, Carton and Heiber (2018)

Verónica Becher, Olivier Carton, and Pablo Ariel Heiber. “Finite-State Independence.” *Theory of Computing Systems* 62(7), 1555–1572, 2018. The table uses the numbering of the arXiv preprint. [DOI](https://doi.org/10.1007/s00224-017-9821-6), [arXiv v2](https://arxiv.org/abs/1611.03921v2)

The compression and measure results use a common alphabet of size at least two. Unless linked otherwise, modules are in [Agafonov/Becher](../Agafonov/Becher).

| Preprint item | Lean declaration and module | Scope |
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
| Theorem 5.1 | `independentPairs`, `Bch5Theorems.lean` | Finite-state independent pairs have full product Bernoulli measure. |
| Lemma 5.2 | `oracle_block_bound_of_maximal`, `Bch53OracleRate.lean` | Block form: each aligned occurrence of a nonempty word of maximal forward cardinality in an accepted oracle prefix is charged to a distinct primary read. |
| Lemma 5.3 | `oracle_use_rate`, `Bch53OracleRate.lean` | For a fixed transducer and normal oracle, the bound on oracle reads relative to primary reads is uniform in the primary stream and all sufficiently long accepting prefixes. The theorem chooses its constants after fixing the oracle. |
| Theorem 5.4 | `oracleDoesNotHelp`, `Bch5Theorems.lean` | For each fixed normal oracle, the primary streams for which the oracle strictly improves compression form a null set. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Becher and Heiber (2013)

Verónica Becher and Pablo Ariel Heiber. “Normal numbers and finite automata.” *Theoretical Computer Science* 477, 109–116, 2013. [DOI](https://doi.org/10.1016/j.tcs.2013.01.019)

The characterization is stated for streams over a finite alphabet of size at least two. Modules are in [Agafonov/Becher](../Agafonov/Becher).

| Paper item | Lean declaration and module | Checked result |
|---|---|---|
| Characterization Theorem | `normalIncompressibleStatement_holds`, `nonnormalCompressibleStatement_holds`, `A2Plain.lean`; `normal_iff_incompressible`, `Bch41JoinNormal.lean` | Normality is equivalent to incompressibility by finite-state compressors. The lossless finite-record and productive stream compression ratios agree by `plainRatioCompatibilityStatement_holds` in `A2Plain.lean`. |
| Lemma 1 | `alphabetPowerStatement_holds`, `A2Compilers.lean` | Grouping letters into blocks of fixed positive length preserves the compression ratio with the appropriate alphabet units. |
| Lemma 2 | `restrictedSelectorDensityStatement_holds`, `A2SelectionProof.lean` | A selector with $k$ states and no cycle consisting entirely of nonselecting states selects at least a $1/k$ lower density on every input. |
| Lemma 3 | `twoOutputRatioStatement_holds`, `A2Compilers.lean` | Allowing two output tapes leaves the infimal compression ratio unchanged. |
| Agafonov's Theorem | `agafonovViaCompressionStatement_holds`, `selectorNormalCharacterizationStatement_holds`, `A2SelectionProof.lean` | A finite-state selector of a normal input has normal output when the output is infinite. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

### Álvarez, Becher and Carton (2019)

Nicolás Álvarez, Verónica Becher, and Olivier Carton. “Finite-state independence and normal sequences.” *Journal of Computer and System Sciences* 103, 1–17, 2019. [DOI](https://doi.org/10.1016/j.jcss.2019.02.001)

The independence characterization uses normal streams over alphabets each of size at least two. A complete copying driver has a transition for every symbol on its selected tape. The probability estimates concern its total copying emissions. Accepted shuffles require infinite reads on both tapes. Modules are in [Agafonov/Becher](../Agafonov/Becher).

| Paper item | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `mixedAlphabetCharacterizationStatement_holds`, `A3MixedCharacterization.lean`; `theoremOneStatement_holds`, `A3TheoremOneHolds.lean` | For two normal streams whose alphabet sizes may differ and are both at least two, independence is equivalent to state fairness of every complete driver and to normality of every accepted oblivious selection in both orientations. Compression uses the logarithm of the output alphabet size divided by the logarithm of the primary alphabet size as its normalization factor. On a common alphabet the equivalence also covers normality of accepted shuffles and of total copying outputs. |
| Theorem 2 | `theoremTwoStatement_holds`, `A3TheoremTwoHolds.lean`; `computableIndependentPair_holds`, `A3AlphabetStatements.lean` | Computes an independent normal pair for each alphabet of size at least two and gives the corresponding existential computability theorem. |
| Theorem 2, one-letter case | `not_nonemptyAlphabetIndependentPair`, `A3UnaryException.lean` | The printed claim fails for one letter because the sole stream has plain ratio zero. |
| Definition 3 | `containedCount`, `alignedCount`, `A3Serial.lean`; `alignedNormalStatement_holds`, `A3Weights.lean` | Contained and aligned occurrence counts and a checked equivalence of aligned and sliding normality. |
| Definitions 4–5 | `rho`, `rhoCond`, `FSIndependent`, `Transducer.lean`; `commonSerialRatioStatement_holds`, `A3SerialRecode.lean`; `serialRhoCond`, `TypedIndependent`, `A3Serial.lean` | The serial and mask ratios agree on a common alphabet. The distinct-alphabet formulation measures compression in the primary alphabet's logarithmic units. |
| Lemma 6 | `lineWeightStatement_holds`, `positiveAlphabetLineWeight_holds`, `A3Line.lean` | The componentwise weight formula uses weight zero at the fresh initial state. The first theorem assumes alphabet sizes at least two. The companion works for all nonempty alphabets. |
| Lemma 7 | `partialEdgeFairRecurrenceStatement_holds`, `A3PartialRecurrence.lean`; `balancedClosedClassStatement_holds`, `A3Balance.lean` | Every infinite defined run of a deterministic table eventually stays in a closed strongly connected component if the enabled edges from each state have equal limiting frequencies. For complete drivers over alphabets of size at least two, edge fairness also gives state fairness. |
| Proposition 8 | `stateEdgeFairStatement_holds`, `positiveAlphabetStateEdgeFair_holds`, `A3LineFair.lean` | State fairness and edge fairness are equivalent for complete drivers over nonempty alphabets, independently of normality. The companion includes one-letter alphabets. |
| Lemma 9 | `lookaheadConnectivityStatement_holds`, `A3Lookahead.lean` | For complete strongly connected drivers with positive buffer lengths and alphabet sizes at least two, the full-buffer graph is strongly connected when both tapes are active. An inactive buffer indexes the closed components otherwise. |
| Lemma 10 | `lookaheadWeightStatement_holds`, `A3LookaheadWeight.lean` | The componentwise weight denominator uses the product of the buffer factors for the active tapes. |
| Definitions 11–12 | `IsSelector`, `IsObliviousSelector`, `IsShuffler`, `A3Serial.lean` | Selector, oblivious selector, and shuffler predicates. |
| Lemma 13 | `finiteInverseTraceStatement_holds`, `A3Weights.lean`; `inverseTrace_unique`, `A3Statements.lean` | A complete driver over a common alphabet of size at least two gives exactly one trace from each start state for every finite output word. Determinism gives at most one trace for any transition table in the model. |
| Proposition 14 | `propositionFourteenStatement_holds`, `A3PropositionFourteen.lean` | Given independent normal streams on a common alphabet of size at least two, an infinite oblivious selection from the second stream is normal and independent of the first. |
| Definition 15 | `goodEvent`, `goodSet`, `A3Construction.lean` | Finite-prefix frequency tests for emissions of complete copying drivers. |
| Lemma 16 | `fixedPatternConcentrationStatement_holds`, `A3Concentration.lean` | For each fixed nonempty pattern the additive tails include the endpoints of the strict good test. The proof gives the printed bound and a sharper one without the factor $a^{2r-2}$, with the printed floor and tolerance range. |
| Proposition 17 | `singleMachineGoodMassStatement_holds`, `A3Emission.lean` | The stated constants and strict good-event probability bound apply to total copying emissions. |
| Proposition 18 | `finiteGoodMassStatement_holds`, `A3Thresholds.lean` | The strict joint good-event probability bound holds for the first $t$ complete drivers in the enumeration, with events defined on total copying emissions. |
| Proposition 19 | `analyticThresholdStatement_holds`, `A3Thresholds.lean` | With floored pattern lengths and $n\ge a^{96}$, both concentration inequalities give the mass bound $1-1/n^2$. |
| Definition 20 | `analyticIntersection`, `allRationalGood`, `A3Construction.lean` | The analytic intersection starts at stage one, with all pairs allowed at stage zero. The implemented sequence uses rational tests. |
| Lemma 21 | `goodHorizonNormal_holds`, `A3PropositionFourteen.lean` | Good total emissions along increasing horizons with bounded consecutive ratio, diverging driver and pattern cutoffs, and vanishing tolerance give both normal marginals, independence and normality of every total emission. The geometric horizons fit these hypotheses without a mass estimate at the initial horizon. |
| Algorithm 5.22 | `greedyConstructionStatement_holds`, `A3TheoremTwoHolds.lean`; `ComputedDigitsStatement_holds`, `A3Computable.lean` | The executable construction uses exact rational tests, an explicit initial horizon, and the least maximizing child. |
| Proposition 23 | `propositionTwentyThreeStatement_holds`, `A3TheoremTwo.lean` | Double-exponential bounds on `exhaustiveChargedWork` for $n$ total output letters under any fixed polynomial inspection charge. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)

## Algorithmic thermodynamics of gamblers and selection

### Pushdown dimension is at least half of finite-state dimension

Binary tapes, rational betting masses, and early and late pushdown snapshot conventions. The dimension comparisons distinguish bounded and unbounded storage and ordinary and strong success.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 3.1 | `finiteWordEntropy_holds`, [FiniteWordEntropyAssembly.lean](../Agafonov/Algthermo/FiniteWordEntropyAssembly.lean) | Aligned block entropy is bounded by twice the read cost per block plus logarithmic block-width overhead, for positive word mass. |
| Lemma 3.3 | `linearTime`, [PushdownSilentClock.lean](../Agafonov/Algthermo/PushdownSilentClock.lean) | For each gambler, the snapshot clock is at most a constant times (input length plus one) on defined words. |
| Theorem 4.1 | `halfBarrier_holds`, [PushdownHalfBarrier.lean](../Agafonov/Algthermo/PushdownHalfBarrier.lean) | Finite-state dimension is at most twice pushdown dimension, for both timing conventions, both storage classes and ordinary and strong success. The extended-dimension version covers arbitrary classes of pushdown masses. |
| Corollary 4.2 | `wordwiseComparison_holds`, [WordwiseComparison.lean](../Agafonov/Closing/Pushdown/WordwiseComparison.lean) | For each pushdown gambler and positive η, one finite-state mass bounds the squared pushdown mass times the factor $2^{-c-η\lvert w\rvert}$ for some nonnegative c, uniformly over words. |
| Proposition 4.3 | `boundedInclusion`, [PushdownBoundedInclusion.lean](../Agafonov/Algthermo/PushdownBoundedInclusion.lean) | Unbounded-class dimension is no greater than bounded-class dimension, for both timings and success notions. |
| Corollary 4.4 | `rationalOptimality_holds`, [RationalPaddingDimension.lean](../Agafonov/Closing/Pushdown/RationalPaddingDimension.lean) | Every rational d strictly between zero and one is realized by a tape with ordinary finite-state dimension d and ordinary pushdown dimension d/2 for both timing and boundedness choices. |
| Theorem 5.2 | `compressorEntropy_holds`, [CompressorEntropyLimits.lean](../Agafonov/Algthermo/CompressorEntropyLimits.lean) | Lossless pushdown compressors return the output and final control state; twice the lower and upper compression rates bound ordinary and strong finite-state dimension respectively. |
| Theorem 6.1, Lemmas 6.2–6.3 | `normalMirror_holds`, [MirrorUpperAssembly.lean](../Agafonov/Algthermo/MirrorUpperAssembly.lean) | Normal inputs have ordinary pushdown dimension at least one half; the explicit normal mirror tape attains one half with either timing and boundedness choice. |
| Theorem 6.4 | `strongNormalMirror_holds`, [MirrorUpperAssembly.lean](../Agafonov/Algthermo/MirrorUpperAssembly.lean) | The cut-mirror tape is normal and attains one half for ordinary and strong pushdown dimension in both storage and timing choices. |
| Proposition 7.4 | `twoCounterPrediction_holds`, [CounterPredictor.lean](../Agafonov/Closing/StorGibbs/CounterPredictor.lean) | Every computable binary tape has a total unbounded two-counter predictor assigning mass one to every prefix; the best universal lower-bound coefficient is zero. |
| Theorem 7.6 | `queueTwoStack_holds`, [QueueTwoStack.lean](../Agafonov/Closing/StorGibbs/QueueTwoStack.lean) | Explicit normal queue and two-stack tapes admit sublinear-cost gamblers, with dimension and strong dimension zero and sharp universal coefficient zero. |
| Theorem 7.9 | `visibleOptimality_holds`, [VisibleOptimalityAssembly.lean](../Agafonov/AlgthermoLeaves/VisibleOptimalityAssembly.lean) | A tape of finite-state dimension 1/3 has visible pushdown dimension 1/6. The best coefficient is 1/2 for the binary action and for the union over visible actions. |
| Theorem 8.2 | `pushdownSelection_holds`, [SelectionPushdown.lean](../Agafonov/Closing/Pushdown/SelectionPushdown.lean) | For a defined pushdown selection of positive lower density δ, the ordinary finite-state dimension of the output is bounded below by (pushdown dimension of input − (1−δ))/δ; normal input gives the bound 1−1/(2δ). |
| Theorem 8.3 | `contextFreeSelection_holds`, [ContextFreeSelection.lean](../Agafonov/Closing/Pushdown/ContextFreeSelection.lean) | A real-time deterministic pushdown selector specified by a context-free accepted-prefix language selects a positive-density output from a normal binary tape with lower zero-frequency at least 9/16. |
| Proposition 9.2 | `equalityCost_holds`, [EqualityCost.lean](../Agafonov/Closing/Pushdown/EqualityCost.lean) | At positive equality d/2 in the half-barrier inequality, a single gambler has arbitrarily long aligned positive-mass prefixes at every sufficiently large block width, with near-optimal read cost, small excess over push cost, and segment entropy near dk/2. |

### Partition functions of finite-state energies and the loss of normality

Complete real-weighted automata with every state initial and final, and the free-start pinning energy.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Positive and negative side theorems (§§3–4) | `MatrixPressureTransitions_holds`, [PressureTransitions.lean](../Agafonov/Closing/Energy/PressureTransitions.lean) | Classifies positive normal-temperature intervals, uniqueness below their endpoint, coexistence at a finite positive endpoint and the negative-temperature wordwise criterion for sum-product energies. |
| Tropical energies (§5) | `TropicalPressureTransitions_holds`, [PressureTransitions.lean](../Agafonov/Closing/Energy/PressureTransitions.lean) | The same classification for max-plus run energies. |
| Channel variance criterion (§4) | `ChannelVarianceCriterion_holds`, [ChannelVariance.lean](../Agafonov/Closing/Energy/ChannelVariance.lean) | There is a return marker; for every such marker and either aggregation, sublinear active-channel variance is equivalent to the uniform-mean wordwise lower bound on energy. |
| Equilibrium sequences of the pinning energy (§6) | `PinningEquilibrium_holds`, [PinningEquilibrium.lean](../Agafonov/Closing/Energy/PinningEquilibrium.lean) | For positive pinning weight ε, at inverse temperatures β ≤ 1/ε the uniform equilibrium is unique and equilibrium sequences are exactly normal. Above the threshold the equilibrium sequences exist with ordinary and strong dimension P(β)−βP′(β)<1, tending to one at the threshold from above. |

### Adaptive three-head gamblers: predimension one does not imply randomness

Adaptive head motion depends on the observed letters; head counts include the leading head.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 2.1 | `ThreeHeadSeparation_holds`, [ThreeHeadSeparation.lean](../Agafonov/Closing/Heads/ThreeHeadSeparation.lean) | There is a binary tape of dimension one at every positive head count on which an adaptive three-head gambler strongly succeeds with monotone normalized capital and logarithmic growth exponent 1/2 relative to log n. |

### Kamae–Weiss for infinite-order affine normality

Point selection by a strictly increasing enumeration; its linear-growth condition expresses positive lower density. Affine normality measures the number of distinct slopes, allowing multiple offsets per slope.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem I | `AffineEntropy_holds`, [EntropyTheorems.lean](../Agafonov/Closing/Affine/EntropyTheorems.lean) | For finite-alphabet tapes, affine orthogonality is equivalent to vanishing affine-past conditional entropy. |
| Theorem A, Proposition B0 and Corollaries B1–B2 | `TruncatedEntropy_holds`, [EntropyTheorems.lean](../Agafonov/Closing/Affine/EntropyTheorems.lean) | The identity-window entropy equals affine-past entropy; any finite affine family has truncated entropy bounded by the sum of its slopes times that entropy. Vanishing for every family is equivalent to affine orthogonality. |
| Theorem II | `EntropicBias_holds`, [EntropicBias.lean](../Agafonov/Closing/Affine/EntropicBias.lean) | If the mask has positive past entropy η, for every alphabet size b ≥ 2 there is a jointly affine-normal input of every order with a selected letter upper frequency at least 1/b+η²/(16b). |
| Theorem IV | `NormalOutput_holds`, [NormalSelection.lean](../Agafonov/Closing/Affine/NormalSelection.lean) | For positive-lower-density selectors, ordinary normal output for every infinite-order affine-normal input over every alphabet of size at least two is equivalent to zero mask past entropy. |
| Theorem III | `InfiniteOrderSelection_holds`, [SelectionTheorems.lean](../Agafonov/Closing/Affine/SelectionTheorems.lean) | Preservation of infinite-order affine normality is equivalent to comparable selection ranks and zero mask past entropy, for positive-lower-density enumerations. |
| Corollary V(b) | `InfiniteOrderSqueeze_holds`, [SelectionTheorems.lean](../Agafonov/Closing/Affine/SelectionTheorems.lean) | For such enumerations and infinite-order input, preservation of any fixed output order h ≥ 2 is equivalent to infinite-order preservation. |

### Kamae–Weiss for finite affine orders

Point selectors on every finite alphabet of size at least two; positive lower density except where positive natural density is specified.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem 1 | `FiniteOrderSelection_holds`, [FiniteAndMixedSelection.lean](../Agafonov/Closing/Order/FiniteAndMixedSelection.lean) | At every finite order h ≥ 2, preservation is equivalent to complete determinism of the mask and comparable ranks. |
| Theorem 2 | `OrderSeparation_holds`, [OrderSeparation.lean](../Agafonov/Closing/Order/OrderSeparation.lean) | There are completely deterministic masks with noncomparable ranks, and infinite-order preserving masks that fail to preserve ordinary normality from every positive finite input order. |
| Theorem 3 | `NullKernelSelection_holds`, [NullKernelCharacterization.lean](../Agafonov/Closing/Order/NullKernelCharacterization.lean) | At every positive finite or infinite input order, ordinary normal-output preservation is equivalent to absence of a bounded affine null kernel correlated with a finite mask window. |
| Theorem 4 | `MultiplicativeSelection_holds`, [MultiplicativeSelection.lean](../Agafonov/Closing/Order/MultiplicativeSelection.lean) | For a normal completely multiplicative binary sign (encoded additively modulo two), the paired enumeration preserves infinite-order normality and admits a nonnormal selected output from every positive finite input order on every alphabet of size at least two. |
| Theorem 5(b) | `MixedSelection_holds`, [FiniteAndMixedSelection.lean](../Agafonov/Closing/Order/FiniteAndMixedSelection.lean) | For positive natural density and 3 ≤ h ≤ j ≤ 2h−2, preservation from input order j to output order h is equivalent to complete determinism and comparable ranks. |

### Selection-based multi-head Kamae–Weiss

Binary finite-state selectors acting on observed streams, with dimension and success for adaptive multi-head gamblers.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Theorem E and Corollary E1 (§§2.3–2.4, 3.7) | `FlaggedSelection_holds`, [FlaggedSelection.lean](../Agafonov/Closing/Heads/FlaggedSelection.lean) | A tape normal in dimension at every head count has flagged output of density 1/4, ordinary normality and adaptive dimension 1/2 at every head count at least two. |
| Theorem K (§2.7) | `HeadProductSharpness_holds`, [HeadProductSharpness.lean](../Agafonov/Closing/Heads/HeadProductSharpness.lean) | For positive g,r with gr ≥ 2, a clocked g-head selector retains one symbol in every block of length 2^(g−1), on every input, yet sends some tape of (gr−1)-head dimension one to output of r-head dimension below one. |
| Cycle criterion (§2.5) | `SelectorCycle_holds`, [SelectorCycle.lean](../Agafonov/Closing/Heads/SelectorCycle.lean) | For a one-head selector, cycle balance is equivalent to same-order dimension-normality preservation at every positive head count, all-head to two-head preservation, and bounded discrepancy on positive-density normal inputs; balance also preserves adaptive randomness. |
| Witness theorem (§2.11) | `SelectionWitness_holds`, [SelectionWitness.lean](../Agafonov/Closing/Heads/SelectionWitness.lean) | A positive-density, unbounded-discrepancy selection on a two-head dimension-normal tape admits a witness with any prescribed finite input prefix, all-head dimension normality, the same movement case, and positive-density output of two-head dimension below one. |
| Semantic characterization (§2.11) | `SemanticSelection_holds`, [SemanticSelection.lean](../Agafonov/Closing/Heads/SemanticSelection.lean) | For adaptive two-head selectors, all-head to two-head dimension-normality preservation is equivalent to bounded discrepancy on positive-density inputs from either all-head or two-head dimension-normal classes, to preservation from order 2r to r at every positive r, and to all-head preservation. |

### Restricted blind-feedback separator

Blind movement is determined by a fixed finite record window with source-letter coordinates erased from the movement record.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Separation theorem | `BlindSeparator_holds`, [BlindSeparator.lean](../Agafonov/Closing/Heads/BlindSeparator.lean) | For each rational 0<η≤1/4, a normal binary tape is blind-locally normal yet has adaptive two-head dimension below one; a toggle gambler has exponential gain and positive asymptotic correlation along an increasing subsequence. |

### Finite-state likelihood ratios along Gibbs-generic sequences: convergence and a sharpness example

Hölder Gibbs probability laws and cylinder-generic sequences over finite alphabets of size at least two.

| Result | Lean declaration and module | Scope |
|---|---|---|
| Generic suppression | `genericSuppression_holds`, [GibbsSuppression.lean](../Agafonov/Closing/StorGibbs/GibbsSuppression.lean) | For nonnegative substochastic emission matrices, concentration on sets of asymptotically full Gibbs mass with exponentially small emission mass implies eventual exponential suppression of the prefix likelihood ratio on every cylinder-generic sequence. |
| Likelihood convergence | `gibbsLikelihoodConvergence_holds`, [GibbsConvergence.lean](../Agafonov/Closing/StorGibbs/GibbsConvergence.lean) | For each finite hidden Markov presentation the ratio of its prefix mass to the Gibbs cylinder probability converges to a finite nonnegative limit and is bounded. |
| Parity-phase sharpness | `parityLikelihoodSharpness_holds`, [ParityLikelihoodSharpness.lean](../Agafonov/Algthermo/ParityLikelihoodSharpness.lean) | A stationary, mixing, fully supported binary parity source with unequal positive phase probabilities has no continuous reverse conditional. On a cylinder-generic tape the likelihood ratio from phase A has liminf zero and limsup equal to the reciprocal of the stationary mass of phase A. |

[Errata](ERRATA.md) · [Proof deviations](DEVIATIONS.md)
